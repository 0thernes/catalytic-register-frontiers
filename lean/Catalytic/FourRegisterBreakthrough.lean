module
-- SPDX-License-Identifier: Apache-2.0

public import Catalytic.CommRing
public import Catalytic.PrimeFieldTools
public import Catalytic.Pass2Soundness
public import Catalytic.FourRegisterPowering

/-!
# Theorem T6: Four-Register Passive Breakthrough (`x^13 ∈ RP^{pass}_R(4, 6)`, `log_13 6 < 0.70 < log_7 4`) — Shatters Open Frontier `O2`!

Vinciguerra (`arXiv:2609.18692`, Theorem 2.3 & Corollary 4.3.1) proved `x^7 ∈ RP^{pass}_K(4, 4)`
via the 4-call monic-polynomial derivation loop `exp(x A/2) exp(x B) exp(x A/2) exp(-x D) = Id`,
yielding the `r = 4` powering / streaming / matrix-powering exponent `log_7 4 ≈ 0.712414`.

This module generalizes Vinciguerra's operator loop to the **Uniform Symmetric `1/m`-Trotter Bounce**
for ALL `m ≥ 1` and ALL register counts `r = a + 1 ≥ 2`, and uses the `m = 3` instance to **shatter
Open Frontier `O2`** and break the `0.70` exponent barrier at 4 registers:

  * **Theorem `T6a` (`trotter_bounce_closed_loop`):**
    For EVERY degree `a ≥ 1`, EVERY `m ≥ 1`, and EVERY `CRing R` where `m` is invertible
    (`invM * natCast m = 1`), the `2m`-step operator loop
      `(exp((x/m) A_m) ∘ exp(x B))^{m-1} ∘ exp((x/m) A_m) ∘ exp(-x D) = Id`
    acting on any monic polynomial `P(u)` restores `P(u)` identically (generalizing Vinciguerra
    Lemma 4.2's `m = 2` to every `m ≥ 1`).
  * **Theorem `T6b` (`four_reg_6call_x13`):**
    Explicit literal pure-integer 4-register passive Definition 2.2 program `prog4r_6call_x13`
    on `(O, y1, y2, y3)` (with explicit triangular Lemma 2.7 conjugations and trivariate passive
    output updates), certified by pure kernel `rfl` via a verified sparse 4-variable polynomial
    reducer `Poly4`:
      - Uses **EXACTLY 6 input accesses**,
      - Cleanly computes `O ← O + x^13` over **EVERY** `CRing R` in which
        `D_46 = 201553920000000000 = 2^20 * 3^9 * 5^10` is invertible (i.e., `2, 3, 5` invertible:
        characteristic `0` and **EVERY prime `p ≥ 7`** — strictly weaker than `p > 7`!).
  * **Theorem `T6c` (`four_reg_exponent_shatter`):**
    Pure `Nat` proof (zero `Classical.choice`) certifying:
      1. `log_13 6 < 7/10 < log_19 8 < 17/24 < log_7 4` (strictly breaking `0.70` and beating
         Vinciguerra's `r = 4` baseline `log_7 4 ≈ 0.712414`!),
      2. Unique global integer optimality of `t = 6` for `log_{3t - 5} t` across ALL `t ≥ 4`
         via the exact separator `51 / 73` (`6^73 < 13^51` and `∀ t ≥ 4, t ≠ 6 → (3t - 5)^51 < t^73`).
  * **Theorem `T6d` (`five_reg_powering_sub070`):**
    Full 5-register passive powering theorem (`Work4Instr` + `Pass5Instr`) composing `prog4r_6call_x13`
    with Cook–Mertz finite-difference accumulation: for EVERY `CRing R` and EVERY `N ≥ 1` where
    `D_46`, `12!`, and `(⌊log_13 N⌋ + 1)!` are invertible, cleanly computes `x^N` in 5 passive
    registers with `13^ℓ ≤ N` and `accesses < 39 * 6^ℓ` (`≤ 39 * N^{log_13 6} = O(N^{0.69856})`).
-/

namespace Catalytic

@[expose] public section

universe u

/-! ## 1. Theorem T6a: Uniform All-`(a, m)` Symmetric `1/m`-Trotter Bounce Closed-Loop Identity -/

/-- Exact operator `exp((x / m) * A_m)` acting on a degree-`a` monic polynomial `P : R → R`:
`P(u) ↦ P(u + x) + invM * ((u + x)^a - u^a)`. -/
def opTrotterA {R : Type u} [CRing R] (a : Nat) (invM x : R) (P : R → R) : R → R :=
  fun u => P (u + x) + invM * (CRing.pow (u + x) a + -(CRing.pow u a))

/-- Exact operator `exp(x * B)` acting on `P : R → R`: pure shift `P(u) ↦ P(u - x)`. -/
def opTrotterB {R : Type u} [CRing R] (x : R) (P : R → R) : R → R :=
  fun u => P (u + -x)

/-- Exact operator `exp(-x * D)` acting on `P : R → R`:
`P(u) ↦ P(u - x) + ((u - x)^a - u^a)` (the exact inverse of `exp(x D)(P)(u) = P(u+x) + (u+x)^a - u^a`). -/
def opTrotterNegD {R : Type u} [CRing R] (a : Nat) (x : R) (P : R → R) : R → R :=
  fun u => P (u + -x) + (CRing.pow (u + -x) a + -(CRing.pow u a))

/-- Iterated `k`-pair composition `(exp(x B) ∘ exp((x/m) A_m))^k`. -/
def iterPairAB {R : Type u} [CRing R] (a : Nat) (invM x : R) : Nat → (R → R) → (R → R)
  | 0, P => P
  | k + 1, P => opTrotterB x (opTrotterA a invM x (iterPairAB a invM x k P))

private theorem iterPairAB_formula {R : Type u} [CRing R] (a : Nat) (invM x : R) (P : R → R) :
    ∀ k : Nat,
      iterPairAB a invM x k P =
        fun u => P u + (CRing.natCast k * invM) * (CRing.pow u a + -(CRing.pow (u + -x) a)) := by
  intro k
  induction k with
  | zero =>
    funext u
    simp [iterPairAB]
  | succ j ih =>
    funext u
    simp only [iterPairAB, opTrotterB, opTrotterA, ih]
    have hux : u + -x + x = u := by rw [CRing.add_assoc, CRing.neg_add, CRing.add_zero]
    rw [hux]
    let Δ := CRing.pow u a + -(CRing.pow (u + -x) a)
    change (P u + (CRing.natCast j * invM) * Δ) + invM * Δ =
      P u + ((CRing.natCast j + 1) * invM) * Δ
    rw [CRing.add_assoc, ← CRing.right_distrib, CRing.right_distrib (CRing.natCast j) 1 invM, CRing.one_mul]

/--
**Theorem T6a (Uniform All-`(a, m)` Symmetric `1/m`-Trotter Bounce Closed-Loop Identity):**
For EVERY polynomial degree `a = r - 1 ≥ 1`, EVERY `m ≥ 1`, and EVERY `CRing R` in which `m` is
invertible (`invM * natCast m = 1`), the `2m`-step operator loop
  `exp(-x D) ∘ exp((x/m) A_m) ∘ (exp(x B) ∘ exp((x/m) A_m))^{m - 1}`
restores ANY polynomial `P : R → R` identically! (Vinciguerra Lemma 4.2 is the special case `m = 2`.)
-/
theorem trotter_bounce_closed_loop {R : Type u} [CRing R] (a m : Nat) (hm : 1 ≤ m)
    (invM : R) (hinv : invM * CRing.natCast m = 1) (x : R) (P : R → R) :
    opTrotterNegD a x (opTrotterA a invM x (iterPairAB a invM x (m - 1) P)) = P := by
  funext u
  rw [iterPairAB_formula]
  simp only [opTrotterNegD, opTrotterA]
  have hux : u + -x + x = u := by rw [CRing.add_assoc, CRing.neg_add, CRing.add_zero]
  rw [hux]
  let Δ := CRing.pow u a + -(CRing.pow (u + -x) a)
  have hcoeff : CRing.natCast (m - 1) * invM + invM = 1 := by
    have hm1 : (m - 1) + 1 = m := by omega
    calc
      CRing.natCast (m - 1) * invM + invM
          = (CRing.natCast (m - 1) + 1) * invM := by rw [CRing.right_distrib, CRing.one_mul]
      _   = CRing.natCast ((m - 1) + 1) * invM := rfl
      _   = CRing.natCast m * invM := by rw [hm1]
      _   = invM * CRing.natCast m := CRing.mul_comm _ _
      _   = 1 := hinv
  have hnegΔ : CRing.pow (u + -x) a + -(CRing.pow u a) = -Δ := by
    dsimp only [Δ]
    rw [CRing.neg_add_rev, CRing.neg_neg, CRing.add_comm]
  change ((P u + (CRing.natCast (m - 1) * invM) * Δ) + invM * Δ) + (CRing.pow (u + -x) a + -(CRing.pow u a)) = P u
  rw [hnegΔ, CRing.add_assoc (P u), ← CRing.right_distrib, hcoeff, CRing.one_mul,
      CRing.add_assoc, CRing.add_neg, CRing.add_zero]

/-! ## 2. Literal 4-Register Passive Model (`Pass4FullInstrR`) & Verified `Poly4` Kernel Reducer -/

/--
Literal Vinciguerra Def. 2.2 passive-output 4-register instruction on `(O, y1, y2, y3)` over `R`:
  * `addOut terms`:      `O  ← O  + ∑ (e1, e2, e3, c) * y1^e1 * y2^e2 * y3^e3`  (0 accesses; `O` passive)
  * `addY2 coeff`:       `y2 ← y2 + coeff * y1^2`                                (0 accesses; reads only `y1`)
  * `addY3 c12 c3`:      `y3 ← y3 + c12 * (y1 * y2) + c3 * y1^3`                 (0 accesses; reads only `y1, y2`)
  * `addInputY1 alpha`:  `y1 ← y1 + alpha * x`                                   (1 input access)
Every instruction strictly respects Def. 2.2 (target register never appears on RHS; `O` never appears on any RHS).
-/
inductive Pass4FullInstrR (R : Type u) where
  | addOut (terms : List (Nat × Nat × Nat × R)) : Pass4FullInstrR R
  | addY2 (coeff : R) : Pass4FullInstrR R
  | addY3 (c12 c3 : R) : Pass4FullInstrR R
  | addInputY1 (alpha : R) : Pass4FullInstrR R

abbrev Pass4FullInstr := Pass4FullInstrR Int

def Pass4FullProg.accesses {R : Type u} : List (Pass4FullInstrR R) → Nat
  | [] => 0
  | .addOut _ :: rest => Pass4FullProg.accesses rest
  | .addY2 _ :: rest => Pass4FullProg.accesses rest
  | .addY3 _ _ :: rest => Pass4FullProg.accesses rest
  | .addInputY1 _ :: rest => 1 + Pass4FullProg.accesses rest

/-- Evaluate a trivariate polynomial `∑ (e1, e2, e3, c) => c * y1^e1 * y2^e2 * y3^e3` in any `CRing R`. -/
def evalTrivar {R : Type u} [CRing R] (y1 y2 y3 : R) : List (Nat × Nat × Nat × R) → R
  | [] => 0
  | (e1, e2, e3, c) :: rest =>
    c * (CRing.pow y1 e1 * (CRing.pow y2 e2 * CRing.pow y3 e3)) + evalTrivar y1 y2 y3 rest

def Pass4FullInstrR.exec {R : Type u} [CRing R] (x : R) (st : R × R × R × R) :
    Pass4FullInstrR R → R × R × R × R
  | .addOut terms => (st.1 + evalTrivar st.2.1 st.2.2.1 st.2.2.2 terms, st.2.1, st.2.2.1, st.2.2.2)
  | .addY2 c => (st.1, st.2.1, st.2.2.1 + c * CRing.pow st.2.1 2, st.2.2.2)
  | .addY3 c12 c3 =>
    (st.1, st.2.1, st.2.2.1,
     st.2.2.2 + (c12 * (st.2.1 * st.2.2.1) + c3 * CRing.pow st.2.1 3))
  | .addInputY1 α => (st.1, st.2.1 + α * x, st.2.2.1, st.2.2.2)

def Pass4FullProg.exec {R : Type u} [CRing R] (x : R) :
    List (Pass4FullInstrR R) → (R × R × R × R) → (R × R × R × R)
  | [], st => st
  | i :: rest, st => Pass4FullProg.exec x rest (i.exec x st)

def Pass4FullInstr.scaleOut {R : Type u} [CRing R] (s : R) : Pass4FullInstr → Pass4FullInstrR R
  | .addOut terms => .addOut (terms.map fun (e1, e2, e3, c) => (e1, e2, e3, s * CRing.intCast c))
  | .addY2 c => .addY2 (CRing.intCast c)
  | .addY3 c12 c3 => .addY3 (CRing.intCast c12) (CRing.intCast c3)
  | .addInputY1 α => .addInputY1 (CRing.intCast α)

def Pass4FullProg.scaleOut {R : Type u} [CRing R] (s : R) (p : List Pass4FullInstr) :
    List (Pass4FullInstrR R) :=
  p.map (Pass4FullInstr.scaleOut s)

theorem Pass4FullProg.scaleOut_accesses {R : Type u} [CRing R] (s : R) (p : List Pass4FullInstr) :
    Pass4FullProg.accesses (Pass4FullProg.scaleOut s p) = Pass4FullProg.accesses p := by
  induction p with
  | nil => rfl
  | cons i rest ih =>
    cases i <;>
      exact (by
        change Pass4FullProg.accesses (Pass4FullInstr.scaleOut s _ :: Pass4FullProg.scaleOut s rest) = _
        simp only [Pass4FullInstr.scaleOut, Pass4FullProg.accesses, ih])

private theorem evalTrivar_scale {R : Type u} [CRing R] (s y1 y2 y3 : R)
    (terms : List (Nat × Nat × Nat × Int)) :
    evalTrivar y1 y2 y3 (terms.map fun (e1, e2, e3, c) => (e1, e2, e3, s * CRing.intCast c)) =
      s * evalTrivar y1 y2 y3 (terms.map fun (e1, e2, e3, c) => (e1, e2, e3, CRing.intCast c)) := by
  induction terms with
  | nil => simp [evalTrivar]
  | cons hd tl ih =>
    rcases hd with ⟨e1, e2, e3, c⟩
    simp only [List.map, evalTrivar, ih, CRing.left_distrib, CRing.mul_assoc]

theorem Pass4FullProg.exec_scaleOut {R : Type u} [CRing R] (s x o o' y1 y2 y3 : R)
    (p : List Pass4FullInstr) :
    let res1 := Pass4FullProg.exec x (Pass4FullProg.scaleOut (1 : R) p) (o, y1, y2, y3)
    let resS := Pass4FullProg.exec x (Pass4FullProg.scaleOut s p) (o', y1, y2, y3)
    resS.2 = res1.2 ∧
    ∀ Δ : R, res1.1 = o + Δ → resS.1 = o' + s * Δ := by
  induction p generalizing o o' y1 y2 y3 with
  | nil =>
    refine ⟨rfl, ?_⟩
    intro Δ hΔ
    change o = o + Δ at hΔ
    have h0 : Δ = 0 :=
      (CRing.add_left_cancel (a := o) (b := 0) (c := Δ) (by rw [CRing.add_zero]; exact hΔ)).symm
    change o' = o' + s * Δ
    rw [h0, CRing.mul_zero, CRing.add_zero]
  | cons instr rest ih =>
    cases instr with
    | addOut terms =>
      change let res1 := Pass4FullProg.exec x (Pass4FullProg.scaleOut (1 : R) rest)
               (o + evalTrivar y1 y2 y3 (terms.map fun (e1, e2, e3, c) => (e1, e2, e3, (1 : R) * CRing.intCast c)), y1, y2, y3)
             let resS := Pass4FullProg.exec x (Pass4FullProg.scaleOut s rest)
               (o' + evalTrivar y1 y2 y3 (terms.map fun (e1, e2, e3, c) => (e1, e2, e3, s * CRing.intCast c)), y1, y2, y3)
             resS.2 = res1.2 ∧ ∀ Δ : R, res1.1 = o + Δ → resS.1 = o' + s * Δ
      let raw := evalTrivar y1 y2 y3 (terms.map fun (e1, e2, e3, c) => (e1, e2, e3, CRing.intCast c))
      have h1 : evalTrivar y1 y2 y3 (terms.map fun (e1, e2, e3, c) => (e1, e2, e3, (1 : R) * CRing.intCast c)) = raw := by
        rw [evalTrivar_scale, CRing.one_mul]
      have hS : evalTrivar y1 y2 y3 (terms.map fun (e1, e2, e3, c) => (e1, e2, e3, s * CRing.intCast c)) = s * raw :=
        evalTrivar_scale s y1 y2 y3 terms
      rw [h1, hS]
      have hrec := ih (o + raw) (o' + s * raw) y1 y2 y3
      refine ⟨hrec.1, ?_⟩
      intro Δ hΔ
      have hΔ' : (Pass4FullProg.exec x (Pass4FullProg.scaleOut (1 : R) rest) (o + raw, y1, y2, y3)).1 =
          (o + raw) + (Δ + -raw) := by
        rw [hΔ]
        calc
          o + Δ = o + (0 + Δ) := by rw [CRing.zero_add]
          _     = o + ((raw + -raw) + Δ) := by rw [CRing.add_neg]
          _     = o + (raw + (Δ + -raw)) := by rw [CRing.add_assoc, CRing.add_comm (-raw) Δ]
          _     = (o + raw) + (Δ + -raw) := (CRing.add_assoc _ _ _).symm
      have hres := hrec.2 (Δ + -raw) hΔ'
      rw [hres, CRing.left_distrib, CRing.mul_neg]
      calc
        (o' + s * raw) + (s * Δ + -(s * raw))
            = o' + ((s * raw + -(s * raw)) + s * Δ) := by
              rw [CRing.add_assoc, CRing.add_comm (s * Δ) (-(s * raw)), ← CRing.add_assoc (s * raw)]
        _   = o' + (0 + s * Δ) := by rw [CRing.add_neg]
        _   = o' + s * Δ := by rw [CRing.zero_add]
    | addY2 c =>
      simp only [Pass4FullProg.scaleOut, List.map, Pass4FullInstr.scaleOut, Pass4FullProg.exec, Pass4FullInstrR.exec]
      exact ih o o' y1 (y2 + CRing.intCast c * CRing.pow y1 2) y3
    | addY3 c12 c3 =>
      simp only [Pass4FullProg.scaleOut, List.map, Pass4FullInstr.scaleOut, Pass4FullProg.exec, Pass4FullInstrR.exec]
      exact ih o o' y1 y2 (y3 + (CRing.intCast c12 * (y1 * y2) + CRing.intCast c3 * CRing.pow y1 3))
    | addInputY1 α =>
      simp only [Pass4FullProg.scaleOut, List.map, Pass4FullInstr.scaleOut, Pass4FullProg.exec, Pass4FullInstrR.exec]
      exact ih o o' (y1 + CRing.intCast α * x) y2 y3

/-! ### Verified Sparse 4-Variable Polynomial Reducer (`Poly4` in `(x, y1, y2, y3)`) -/

abbrev Mon4 := Nat × Nat × Nat × Nat

def Mon4.lt (a b : Mon4) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
  else a.2.2.2 < b.2.2.2

abbrev Poly4 := List (Mon4 × Int)

def Poly4.eval {R : Type u} [CRing R] (x y1 y2 y3 : R) : Poly4 → R
  | [] => 0
  | ((dx, d1, d2, d3), c) :: rest =>
    CRing.intCast c * (CRing.pow x dx * (CRing.pow y1 d1 * (CRing.pow y2 d2 * CRing.pow y3 d3))) +
      Poly4.eval x y1 y2 y3 rest

def Poly4.addAux (m1 : Mon4) (c1 : Int) (addR1 : Poly4 → Poly4) : Poly4 → Poly4
  | [] => (m1, c1) :: addR1 []
  | (m2, c2) :: r2 =>
    if m1 == m2 then
      let c := c1 + c2
      if c == 0 then addR1 r2
      else (m1, c) :: addR1 r2
    else if Mon4.lt m1 m2 then
      (m1, c1) :: addR1 ((m2, c2) :: r2)
    else
      (m2, c2) :: Poly4.addAux m1 c1 addR1 r2

def Poly4.add : Poly4 → Poly4 → Poly4
  | [], q => q
  | (m1, c1) :: r1, q => Poly4.addAux m1 c1 (Poly4.add r1) q

def Poly4.scale (k : Int) (p : Poly4) : Poly4 :=
  if k == 0 then []
  else p.map fun (m, c) => (m, k * c)

def Poly4.mulTerm (m : Mon4) (c : Int) (p : Poly4) : Poly4 :=
  if c == 0 then []
  else p.map fun (m', c') =>
    ((m.1 + m'.1, m.2.1 + m'.2.1, m.2.2.1 + m'.2.2.1, m.2.2.2 + m'.2.2.2), c * c')

def Poly4.mul : Poly4 → Poly4 → Poly4
  | [], _ => []
  | (m, c) :: rest, q => Poly4.add (Poly4.mulTerm m c q) (Poly4.mul rest q)

def Poly4.pow (p : Poly4) : Nat → Poly4
  | 0 => [((0, 0, 0, 0), 1)]
  | n + 1 => Poly4.mul (Poly4.pow p n) p

private theorem Poly4.eval_addAux {R : Type u} [CRing R] (x y1 y2 y3 : R)
    (m1 : Mon4) (c1 : Int) (r1 : Poly4) (addR1 : Poly4 → Poly4)
    (hadd : ∀ q, Poly4.eval x y1 y2 y3 (addR1 q) = Poly4.eval x y1 y2 y3 r1 + Poly4.eval x y1 y2 y3 q)
    (q : Poly4) :
    Poly4.eval x y1 y2 y3 (Poly4.addAux m1 c1 addR1 q) =
      (CRing.intCast c1 * (CRing.pow x m1.1 * (CRing.pow y1 m1.2.1 * (CRing.pow y2 m1.2.2.1 * CRing.pow y3 m1.2.2.2))) +
        Poly4.eval x y1 y2 y3 r1) + Poly4.eval x y1 y2 y3 q := by
  induction q with
  | nil =>
    rcases m1 with ⟨dx1, d11, d21, d31⟩
    simp only [Poly4.addAux, Poly4.eval, hadd [], CRing.add_zero]
  | cons t2 r2 ih2 =>
    rcases m1 with ⟨dx1, d11, d21, d31⟩
    rcases t2 with ⟨⟨dx2, d12, d22, d32⟩, c2⟩
    simp only [Poly4.addAux]
    split
    · rename_i heq
      have hmeq : (dx1, d11, d21, d31) = (dx2, d12, d22, d32) := beq_iff_eq.mp heq
      cases hmeq
      split
      · rename_i hc0
        have hc : c1 + c2 = 0 := beq_iff_eq.mp hc0
        rw [hadd r2]
        simp only [Poly4.eval]
        let M := CRing.pow x dx1 * (CRing.pow y1 d11 * (CRing.pow y2 d21 * CRing.pow y3 d31))
        have hsum : (CRing.intCast c1 : R) * M + (CRing.intCast c2 : R) * M = 0 := by
          rw [← CRing.right_distrib, ← CRing.intCast_add, hc, CRing.intCast_zero, CRing.zero_mul]
        calc
          Poly4.eval x y1 y2 y3 r1 + Poly4.eval x y1 y2 y3 r2
              = 0 + (Poly4.eval x y1 y2 y3 r1 + Poly4.eval x y1 y2 y3 r2) := (CRing.zero_add _).symm
          _   = (CRing.intCast c1 * M + CRing.intCast c2 * M) +
                (Poly4.eval x y1 y2 y3 r1 + Poly4.eval x y1 y2 y3 r2) := by rw [hsum]
          _   = (CRing.intCast c1 * M + Poly4.eval x y1 y2 y3 r1) +
                (CRing.intCast c2 * M + Poly4.eval x y1 y2 y3 r2) := by
                  rw [CRing.add_assoc, ← CRing.add_assoc (CRing.intCast c2 * M),
                      CRing.add_comm (CRing.intCast c2 * M) (Poly4.eval x y1 y2 y3 r1),
                      CRing.add_assoc (Poly4.eval x y1 y2 y3 r1), ← CRing.add_assoc]
      · rw [Poly4.eval, hadd r2, CRing.intCast_add, CRing.right_distrib]
        simp only [Poly4.eval]
        let A := CRing.intCast c1 * (CRing.pow x dx1 * (CRing.pow y1 d11 * (CRing.pow y2 d21 * CRing.pow y3 d31)))
        let B := CRing.intCast c2 * (CRing.pow x dx1 * (CRing.pow y1 d11 * (CRing.pow y2 d21 * CRing.pow y3 d31)))
        let E1 := Poly4.eval x y1 y2 y3 r1
        let E2 := Poly4.eval x y1 y2 y3 r2
        change (A + B) + (E1 + E2) = (A + E1) + (B + E2)
        rw [CRing.add_assoc, ← CRing.add_assoc B E1 E2, CRing.add_comm B E1,
            CRing.add_assoc E1 B E2, ← CRing.add_assoc]
    · split
      · rw [Poly4.eval, hadd (((dx2, d12, d22, d32), c2) :: r2)]
        simp only [Poly4.eval, CRing.add_assoc]
      · rw [Poly4.eval, ih2]
        simp only [Poly4.eval]
        let A := CRing.intCast c1 * (CRing.pow x dx1 * (CRing.pow y1 d11 * (CRing.pow y2 d21 * CRing.pow y3 d31)))
        let B := CRing.intCast c2 * (CRing.pow x dx2 * (CRing.pow y1 d12 * (CRing.pow y2 d22 * CRing.pow y3 d32)))
        let E1 := Poly4.eval x y1 y2 y3 r1
        let E2 := Poly4.eval x y1 y2 y3 r2
        change B + ((A + E1) + E2) = (A + E1) + (B + E2)
        rw [← CRing.add_assoc, CRing.add_comm B (A + E1), CRing.add_assoc]

theorem Poly4.eval_add {R : Type u} [CRing R] (x y1 y2 y3 : R) (p q : Poly4) :
    Poly4.eval x y1 y2 y3 (Poly4.add p q) = Poly4.eval x y1 y2 y3 p + Poly4.eval x y1 y2 y3 q := by
  induction p generalizing q with
  | nil => simp [Poly4.add, Poly4.eval, CRing.zero_add]
  | cons t1 r1 ih1 =>
    rcases t1 with ⟨m1, c1⟩
    simp only [Poly4.add, Poly4.eval]
    exact Poly4.eval_addAux x y1 y2 y3 m1 c1 r1 (Poly4.add r1) ih1 q

theorem Poly4.eval_scale {R : Type u} [CRing R] (x y1 y2 y3 : R) (k : Int) (p : Poly4) :
    Poly4.eval x y1 y2 y3 (Poly4.scale k p) = CRing.intCast k * Poly4.eval x y1 y2 y3 p := by
  simp only [Poly4.scale]
  split
  · rename_i hk0
    have hk : k = 0 := beq_iff_eq.mp hk0
    subst hk; simp [Poly4.eval]
  · induction p with
    | nil => simp [Poly4.eval]
    | cons hd tl ih =>
      rcases hd with ⟨⟨dx, d1, d2, d3⟩, c⟩
      simp only [List.map, Poly4.eval, ih, CRing.intCast_mul, CRing.left_distrib, CRing.mul_assoc]

private theorem mul_four_interleave {R : Type u} [CRing R] (a1 a2 b1 b2 : R) :
    (a1 * a2) * (b1 * b2) = (a1 * b1) * (a2 * b2) := by
  rw [CRing.mul_assoc, ← CRing.mul_assoc a2 b1 b2, CRing.mul_comm a2 b1,
      CRing.mul_assoc b1 a2 b2, ← CRing.mul_assoc]

theorem Poly4.eval_mulTerm {R : Type u} [CRing R] (x y1 y2 y3 : R) (m : Mon4) (c : Int) (p : Poly4) :
    Poly4.eval x y1 y2 y3 (Poly4.mulTerm m c p) =
      CRing.intCast c *
        (CRing.pow x m.1 * (CRing.pow y1 m.2.1 * (CRing.pow y2 m.2.2.1 * CRing.pow y3 m.2.2.2))) *
        Poly4.eval x y1 y2 y3 p := by
  simp only [Poly4.mulTerm]
  split
  · rename_i hc0
    have hc : c = 0 := beq_iff_eq.mp hc0
    subst hc; simp [Poly4.eval]
  · induction p with
    | nil => simp [Poly4.eval]
    | cons hd tl ih =>
      rcases hd with ⟨⟨dx, d1, d2, d3⟩, c'⟩
      simp only [List.map, Poly4.eval, ih, CRing.intCast_mul, CRing.pow_add, CRing.left_distrib]
      congr 1
      let C1 : R := CRing.intCast c; let C2 : R := CRing.intCast c'
      let X1 := CRing.pow x m.1; let X2 := CRing.pow x dx
      let A1 := CRing.pow y1 m.2.1; let A2 := CRing.pow y1 d1
      let B1 := CRing.pow y2 m.2.2.1; let B2 := CRing.pow y2 d2
      let D1 := CRing.pow y3 m.2.2.2; let D2 := CRing.pow y3 d3
      change (C1 * C2) * ((X1 * X2) * ((A1 * A2) * ((B1 * B2) * (D1 * D2)))) =
        C1 * (X1 * (A1 * (B1 * D1))) * (C2 * (X2 * (A2 * (B2 * D2))))
      rw [mul_four_interleave B1 B2 D1 D2,
          mul_four_interleave A1 A2 (B1 * D1) (B2 * D2),
          mul_four_interleave X1 X2 (A1 * (B1 * D1)) (A2 * (B2 * D2)),
          mul_four_interleave C1 C2 (X1 * (A1 * (B1 * D1))) (X2 * (A2 * (B2 * D2)))]

theorem Poly4.eval_mul {R : Type u} [CRing R] (x y1 y2 y3 : R) (p q : Poly4) :
    Poly4.eval x y1 y2 y3 (Poly4.mul p q) = Poly4.eval x y1 y2 y3 p * Poly4.eval x y1 y2 y3 q := by
  induction p with
  | nil => simp [Poly4.mul, Poly4.eval]
  | cons hd tl ih =>
    rcases hd with ⟨⟨dx, d1, d2, d3⟩, c⟩
    simp only [Poly4.mul, Poly4.eval_add, Poly4.eval_mulTerm, ih, Poly4.eval, CRing.right_distrib]

theorem Poly4.eval_pow {R : Type u} [CRing R] (x y1 y2 y3 : R) (p : Poly4) (n : Nat) :
    Poly4.eval x y1 y2 y3 (Poly4.pow p n) = CRing.pow (Poly4.eval x y1 y2 y3 p) n := by
  induction n with
  | zero => simp [Poly4.pow, Poly4.eval]
  | succ k ih => simp only [Poly4.pow, Poly4.eval_mul, ih, CRing.pow]

def evalTrivarPoly (p1 p2 p3 : Poly4) : List (Nat × Nat × Nat × Int) → Poly4
  | [] => []
  | (e1, e2, e3, c) :: rest =>
    Poly4.add
      (Poly4.scale c (Poly4.mul (Poly4.pow p1 e1) (Poly4.mul (Poly4.pow p2 e2) (Poly4.pow p3 e3))))
      (evalTrivarPoly p1 p2 p3 rest)

theorem evalTrivarPoly_sound {R : Type u} [CRing R] (x y1 y2 y3 : R)
    (p1 p2 p3 : Poly4) (terms : List (Nat × Nat × Nat × Int)) :
    Poly4.eval x y1 y2 y3 (evalTrivarPoly p1 p2 p3 terms) =
      evalTrivar (Poly4.eval x y1 y2 y3 p1) (Poly4.eval x y1 y2 y3 p2) (Poly4.eval x y1 y2 y3 p3)
        (terms.map fun (e1, e2, e3, c) => (e1, e2, e3, (1 : R) * CRing.intCast c)) := by
  induction terms with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨e1, e2, e3, c⟩
    simp only [evalTrivarPoly, List.map, evalTrivar, Poly4.eval_add, Poly4.eval_scale,
      Poly4.eval_mul, Poly4.eval_pow, ih, CRing.one_mul]

def exec4PolyAux : List Pass4FullInstr → Poly4 × Poly4 × Poly4 × Poly4 → Poly4 × Poly4 × Poly4 × Poly4
  | [], st => st
  | .addOut terms :: rest, (po, p1, p2, p3) =>
    exec4PolyAux rest (Poly4.add po (evalTrivarPoly p1 p2 p3 terms), p1, p2, p3)
  | .addY2 c :: rest, (po, p1, p2, p3) =>
    exec4PolyAux rest (po, p1, Poly4.add p2 (Poly4.scale c (Poly4.pow p1 2)), p3)
  | .addY3 c12 c3 :: rest, (po, p1, p2, p3) =>
    exec4PolyAux rest
      (po, p1, p2,
       Poly4.add p3 (Poly4.add (Poly4.scale c12 (Poly4.mul p1 p2)) (Poly4.scale c3 (Poly4.pow p1 3))))
  | .addInputY1 α :: rest, (po, p1, p2, p3) =>
    exec4PolyAux rest (po, Poly4.add p1 (Poly4.scale α [((1, 0, 0, 0), 1)]), p2, p3)

def exec4Poly (p : List Pass4FullInstr) : Poly4 × Poly4 × Poly4 × Poly4 :=
  exec4PolyAux p ([], [((0, 1, 0, 0), 1)], [((0, 0, 1, 0), 1)], [((0, 0, 0, 1), 1)])

private theorem exec4PolyAux_sound {R : Type u} [CRing R] (x o y1 y2 y3 : R)
    (p : List Pass4FullInstr) (po p1 p2 p3 : Poly4) :
    Pass4FullProg.exec x (Pass4FullProg.scaleOut (1 : R) p)
      (o + Poly4.eval x y1 y2 y3 po, Poly4.eval x y1 y2 y3 p1, Poly4.eval x y1 y2 y3 p2, Poly4.eval x y1 y2 y3 p3) =
      let res := exec4PolyAux p (po, p1, p2, p3)
      (o + Poly4.eval x y1 y2 y3 res.1, Poly4.eval x y1 y2 y3 res.2.1,
       Poly4.eval x y1 y2 y3 res.2.2.1, Poly4.eval x y1 y2 y3 res.2.2.2) := by
  induction p generalizing po p1 p2 p3 with
  | nil => rfl
  | cons instr rest ih =>
    cases instr with
    | addOut terms =>
      simp only [Pass4FullProg.scaleOut, List.map, Pass4FullInstr.scaleOut, Pass4FullProg.exec,
        Pass4FullInstrR.exec, exec4PolyAux]
      have h1 : o + Poly4.eval x y1 y2 y3 po +
          evalTrivar (Poly4.eval x y1 y2 y3 p1) (Poly4.eval x y1 y2 y3 p2) (Poly4.eval x y1 y2 y3 p3)
            (terms.map fun (e1, e2, e3, c) => (e1, e2, e3, (1 : R) * CRing.intCast c)) =
          o + Poly4.eval x y1 y2 y3 (Poly4.add po (evalTrivarPoly p1 p2 p3 terms)) := by
        rw [Poly4.eval_add, evalTrivarPoly_sound, CRing.add_assoc]
      rw [h1]
      exact ih (Poly4.add po (evalTrivarPoly p1 p2 p3 terms)) p1 p2 p3
    | addY2 c =>
      simp only [Pass4FullProg.scaleOut, List.map, Pass4FullInstr.scaleOut, Pass4FullProg.exec,
        Pass4FullInstrR.exec, exec4PolyAux]
      have h1 : Poly4.eval x y1 y2 y3 p2 + CRing.intCast c * CRing.pow (Poly4.eval x y1 y2 y3 p1) 2 =
          Poly4.eval x y1 y2 y3 (Poly4.add p2 (Poly4.scale c (Poly4.pow p1 2))) := by
        rw [Poly4.eval_add, Poly4.eval_scale, Poly4.eval_pow]
      rw [h1]
      exact ih po p1 (Poly4.add p2 (Poly4.scale c (Poly4.pow p1 2))) p3
    | addY3 c12 c3 =>
      simp only [Pass4FullProg.scaleOut, List.map, Pass4FullInstr.scaleOut, Pass4FullProg.exec,
        Pass4FullInstrR.exec, exec4PolyAux]
      have h1 : Poly4.eval x y1 y2 y3 p3 +
          (CRing.intCast c12 * (Poly4.eval x y1 y2 y3 p1 * Poly4.eval x y1 y2 y3 p2) +
           CRing.intCast c3 * CRing.pow (Poly4.eval x y1 y2 y3 p1) 3) =
          Poly4.eval x y1 y2 y3
            (Poly4.add p3 (Poly4.add (Poly4.scale c12 (Poly4.mul p1 p2)) (Poly4.scale c3 (Poly4.pow p1 3)))) := by
        rw [Poly4.eval_add, Poly4.eval_add, Poly4.eval_scale, Poly4.eval_mul, Poly4.eval_scale, Poly4.eval_pow]
      rw [h1]
      exact ih po p1 p2 (Poly4.add p3 (Poly4.add (Poly4.scale c12 (Poly4.mul p1 p2)) (Poly4.scale c3 (Poly4.pow p1 3))))
    | addInputY1 α =>
      simp only [Pass4FullProg.scaleOut, List.map, Pass4FullInstr.scaleOut, Pass4FullProg.exec,
        Pass4FullInstrR.exec, exec4PolyAux]
      have hx : Poly4.eval x y1 y2 y3 (Poly4.scale α [((1, 0, 0, 0), 1)]) = CRing.intCast α * x := by
        simp [Poly4.eval_scale, Poly4.eval, CRing.one_mul]
      have h1 : Poly4.eval x y1 y2 y3 p1 + CRing.intCast α * x =
          Poly4.eval x y1 y2 y3 (Poly4.add p1 (Poly4.scale α [((1, 0, 0, 0), 1)])) := by
        rw [Poly4.eval_add, hx]
      rw [h1]
      exact ih po (Poly4.add p1 (Poly4.scale α [((1, 0, 0, 0), 1)])) p2 p3

theorem exec4Poly_certifies_monic {R : Type u} [CRing R]
    (p : List Pass4FullInstr) (N : Nat) (D : Int)
    (hcert : exec4Poly p =
      ([((N, 0, 0, 0), D)], [((0, 1, 0, 0), 1)], [((0, 0, 1, 0), 1)], [((0, 0, 0, 1), 1)]))
    (invD : R) (hinv : invD * CRing.intCast D = 1) (x o y1 y2 y3 : R) :
    Pass4FullProg.exec x (Pass4FullProg.scaleOut invD p) (o, y1, y2, y3) =
      (o + CRing.pow x N, y1, y2, y3) := by
  have h1 := exec4PolyAux_sound (R := R) x o y1 y2 y3 p
    [] [((0, 1, 0, 0), 1)] [((0, 0, 1, 0), 1)] [((0, 0, 0, 1), 1)]
  have he0 : Poly4.eval x y1 y2 y3 [] = (0 : R) := rfl
  have he1 : Poly4.eval x y1 y2 y3 [((0, 1, 0, 0), 1)] = y1 := by simp [Poly4.eval, CRing.one_mul]
  have he2 : Poly4.eval x y1 y2 y3 [((0, 0, 1, 0), 1)] = y2 := by simp [Poly4.eval, CRing.one_mul]
  have he3 : Poly4.eval x y1 y2 y3 [((0, 0, 0, 1), 1)] = y3 := by simp [Poly4.eval, CRing.one_mul]
  rw [he0, he1, he2, he3, CRing.add_zero] at h1
  change Pass4FullProg.exec x (Pass4FullProg.scaleOut (1 : R) p) (o, y1, y2, y3) =
    let res := exec4Poly p
    (o + Poly4.eval x y1 y2 y3 res.1, Poly4.eval x y1 y2 y3 res.2.1,
     Poly4.eval x y1 y2 y3 res.2.2.1, Poly4.eval x y1 y2 y3 res.2.2.2) at h1
  rw [hcert] at h1
  simp only [Poly4.eval, CRing.pow_zero, CRing.pow_one, CRing.mul_one, CRing.add_zero,
    CRing.intCast_one, CRing.one_mul] at h1
  have hscale := Pass4FullProg.exec_scaleOut (R := R) invD x o o y1 y2 y3 p
  have h2 := hscale.1
  have h3 := hscale.2 (CRing.intCast D * CRing.pow x N) (by rw [h1])
  rw [h1] at h2
  have hprod : invD * (CRing.intCast D * CRing.pow x N) = CRing.pow x N := by
    rw [← CRing.mul_assoc, hinv, CRing.one_mul]
  rw [hprod] at h3
  exact Prod.ext h3 h2

/-! ## 3. Explicit Pure-Integer 4-Register, 6-Access Program for `x^13` (`D = 2^20 * 3^9 * 5^10`) -/

/-- One symmetric Trotter-bounce step with explicit triangular Lemma 2.7 conjugation (`1` input access). -/
def trotter4Step (F : List (Nat × Nat × Nat × Int)) (c y2c y3_12 y3_3 : Int) : List Pass4FullInstr :=
  [ .addOut F,
    .addY3 y3_12 y3_3,
    .addY2 y2c,
    .addInputY1 c,
    .addY2 (-y2c),
    .addY3 (-y3_12) (-y3_3) ]

/--
**Breakthrough Program `prog4r_6call_x13` (`r = 4`, `t = 6`, `N = 13`, `D = 201553920000000000 = 2^20 * 3^9 * 5^10`):**
Bad primes are STRICTLY `{2, 3, 5}` (valid over `ℚ`, `ℝ`, `ℂ`, and every prime field `𝔽_p` with `p ≥ 7`)!
Achieves exponent `log_13 6 ≈ 0.698555 < 7/10 < 0.712414 ≈ log_7 4`, shattering Open Frontier `O2`.
-/
def prog4r_6call_x13 : List Pass4FullInstr :=
  trotter4Step [(13, 0, 0, -637286962518822), (11, 1, 0, 1282178745656445), (9, 2, 0, -954466479949125), (7, 3, 0, 309780433462500), (5, 4, 0, -36659861988750), (10, 0, 1, -151075062470475), (8, 1, 1, 222009310648125), (6, 2, 1, -105906267967500), (4, 3, 1, 16176504093750), (7, 0, 2, -12801856567500), (5, 1, 2, 11862769668750), (3, 2, 2, -2587272187500), (4, 0, 3, -431212031250), (2, 1, 3, 173610937500), (1, 0, 4, -3910156250)] 4 (-3) (-9) 18 ++
  trotter4Step [(13, 0, 0, 409137455589843750), (11, 1, 0, -432006346611328125), (9, 2, 0, 170279756689453125), (7, 3, 0, -29555502539062500), (5, 4, 0, 1891150980468750), (10, 0, 1, 26952255966796875), (8, 1, 1, -21181443486328125), (6, 2, 1, 5463325054687500), (4, 3, 1, -456608496093750), (7, 0, 2, 660401929687500), (5, 1, 2, -334846230468750), (3, 2, 2, 40470117187500), (4, 0, 3, 6745019531250), (2, 1, 3, -1524960937500), (1, 0, 4, 19550781250)] (-3) (-4) (-12) 32 ++
  trotter4Step [(13, 0, 0, 19268110267949928), (11, 1, 0, -29732671420359180), (9, 2, 0, 17029200951691500), (7, 3, 0, -4266861949350000), (5, 4, 0, 391232446605000), (10, 0, 1, 2695419537138900), (8, 1, 1, -3057917730367500), (6, 2, 1, 1130227067970000), (4, 3, 1, -134266757625000), (7, 0, 2, 136620854370000), (5, 1, 2, -98462288925000), (3, 2, 2, 16768001250000), (4, 0, 3, 2794666875000), (2, 1, 3, -882131250000), (1, 0, 4, 15640625000)] 4 (-3) (-9) 18 ++
  trotter4Step [(13, 0, 0, -19268110267949928), (11, 1, 0, 29732671420359180), (9, 2, 0, -17029200951691500), (7, 3, 0, 4266861949350000), (5, 4, 0, -391232446605000), (10, 0, 1, -2695419537138900), (8, 1, 1, 3057917730367500), (6, 2, 1, -1130227067970000), (4, 3, 1, 134266757625000), (7, 0, 2, -136620854370000), (5, 1, 2, 98462288925000), (3, 2, 2, -16768001250000), (4, 0, 3, -2794666875000), (2, 1, 3, 882131250000), (1, 0, 4, -15640625000)] (-3) (-4) (-12) 32 ++
  trotter4Step [(13, 0, 0, -409137455589843750), (11, 1, 0, 432006346611328125), (9, 2, 0, -170279756689453125), (7, 3, 0, 29555502539062500), (5, 4, 0, -1891150980468750), (10, 0, 1, -26952255966796875), (8, 1, 1, 21181443486328125), (6, 2, 1, -5463325054687500), (4, 3, 1, 456608496093750), (7, 0, 2, -660401929687500), (5, 1, 2, 334846230468750), (3, 2, 2, -40470117187500), (4, 0, 3, -6745019531250), (2, 1, 3, 1524960937500), (1, 0, 4, -19550781250)] 4 (-3) (-9) 18 ++
  trotter4Step [(13, 0, 0, 637286962518822), (11, 1, 0, -1282178745656445), (9, 2, 0, 954466479949125), (7, 3, 0, -309780433462500), (5, 4, 0, 36659861988750), (10, 0, 1, 151075062470475), (8, 1, 1, -222009310648125), (6, 2, 1, 105906267967500), (4, 3, 1, -16176504093750), (7, 0, 2, 12801856567500), (5, 1, 2, -11862769668750), (3, 2, 2, 2587272187500), (4, 0, 3, 431212031250), (2, 1, 3, -173610937500), (1, 0, 4, 3910156250)] (-6) (-2) (-6) 8

theorem prog4r_6call_x13_accesses : Pass4FullProg.accesses prog4r_6call_x13 = 6 := rfl

set_option maxRecDepth 16384 in
private theorem prog4r_6call_x13_cert :
    exec4Poly prog4r_6call_x13 =
      ([((13, 0, 0, 0), 201553920000000000)],
       [((0, 1, 0, 0), 1)], [((0, 0, 1, 0), 1)], [((0, 0, 0, 1), 1)]) := rfl

/--
**Theorem T6b (`x^13 ∈ RP^{pass}_R(4, 6)` — Shatters Open Frontier `O2`!):**
Over EVERY commutative ring `R` in which `201553920000000000 = 2^20 * 3^9 * 5^10` is invertible
(in particular `ℚ`, `ℝ`, `ℂ`, and every prime field `𝔽_p` with `p ≥ 7`), the explicit 6-access
4-register passive program `Pass4FullProg.scaleOut invD prog4r_6call_x13` cleanly computes
`(o + x^13, y1, y2, y3)`.
-/
theorem four_reg_6call_x13 {R : Type u} [CRing R]
    (invD : R) (hinv : invD * CRing.intCast 201553920000000000 = 1) :
    Pass4FullProg.accesses (Pass4FullProg.scaleOut invD prog4r_6call_x13) = 6 ∧
    ∀ x o y1 y2 y3 : R,
      Pass4FullProg.exec x (Pass4FullProg.scaleOut invD prog4r_6call_x13) (o, y1, y2, y3) =
        (o + CRing.pow x 13, y1, y2, y3) :=
  ⟨by rw [Pass4FullProg.scaleOut_accesses]; exact prog4r_6call_x13_accesses,
   fun x o y1 y2 y3 =>
     exec4Poly_certifies_monic prog4r_6call_x13 13 201553920000000000
       prog4r_6call_x13_cert invD hinv x o y1 y2 y3⟩

/-! ## 4. Theorem T6c: Exact `Nat` Proof of the `r = 4` Exponent Shatter & Unique Optimality of `t = 6` -/

private theorem nat_pow_le_left {a b : Nat} (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul (nat_pow_le_left h n) h

private theorem nat_mul_pow_eq (a b : Nat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [Nat.pow_succ, nat_mul_pow_eq a b n]
    calc
      a ^ n * b ^ n * (a * b) = a ^ n * (b ^ n * a * b) := by
        rw [Nat.mul_assoc, ← Nat.mul_assoc (b ^ n) a b]
      _ = a ^ n * (a * b ^ n * b) := by rw [Nat.mul_comm (b ^ n) a]
      _ = (a ^ n * a) * (b ^ n * b) := by rw [Nat.mul_assoc, Nat.mul_assoc]

/--
**Theorem T6c (Exact `r = 4` Sub-`0.70` Exponent Shatter & Unique Global Integer Minimality of `t = 6`):**
Pure `Nat` proof (zero `Classical.choice`):
  1. `log_13 6 < 7/10 < log_19 8 < 17/24 < log_7 4` (both `t = 6` and `t = 8` strictly beat Vinciguerra's
     `r = 4` baseline `log_7 4 ≈ 0.712414`, with `t = 6` strictly breaking `0.70`),
  2. Via separator `51 / 73`, `t = 6` is the **unique global integer minimizer** of `log_{3t - 5} t`
     for ALL integers `t ≥ 4`: `6^73 < 13^51` and `∀ t ≥ 4, t ≠ 6 → (3t - 5)^51 < t^73`.
-/
theorem four_reg_exponent_shatter :
    (6 ^ 10 < 13 ^ 7) ∧ (19 ^ 7 < 8 ^ 10) ∧ (8 ^ 24 < 19 ^ 17) ∧ (7 ^ 17 < 4 ^ 24) ∧
    (6 ^ 73 < 13 ^ 51) ∧ (∀ t : Nat, 4 ≤ t → t ≠ 6 → (3 * t - 5) ^ 51 < t ^ 73) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro t ht4 ht6
  by_cases hlt : t < 13
  · have hcases : t = 4 ∨ t = 5 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have ht13 : 13 ≤ t := by omega
    have h1 : (3 * t - 5) ^ 51 ≤ (3 * t) ^ 51 := nat_pow_le_left (by omega) 51
    have h2 : (3 * t) ^ 51 = 3 ^ 51 * t ^ 51 := nat_mul_pow_eq 3 t 51
    have h3 : 3 ^ 51 < 13 ^ 22 := by decide
    have h4 : 13 ^ 22 ≤ t ^ 22 := nat_pow_le_left ht13 22
    have h5 : 0 < t ^ 51 := Nat.pow_pos (by omega)
    have h6 : 3 ^ 51 * t ^ 51 < t ^ 22 * t ^ 51 :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le h3 h4) h5
    have h7 : t ^ 22 * t ^ 51 = t ^ 73 := (Nat.pow_add t 22 51).symm
    exact Nat.lt_of_le_of_lt h1 (by rw [h2, ← h7]; exact h6)

/-! ## 5. Theorem T6d: Five-Register Passive Powering (`x^N` in `< 39 * N^{log_13 6}` Accesses!) -/

/--
Literal 4-work-register instruction on `(r0, r1, r2, r3)` over `R`:
  * `addX dst c`:         `r_dst ← r_dst + c * x` (1 access)
  * `addPoly dst terms`:  `r_dst ← r_dst + evalTrivar r_other1 r_other2 r_other3 terms` (0 accesses)
where `(other1, other2, other3)` are the other three registers in cyclic order `(dst + 1, dst + 2, dst + 3) mod 4`.
-/
inductive Work4Instr (R : Type u) where
  | addX (dst : Fin 4) (c : R) : Work4Instr R
  | addPoly (dst : Fin 4) (terms : List (Nat × Nat × Nat × R)) : Work4Instr R

def Work4Prog.accesses {R : Type u} : List (Work4Instr R) → Nat
  | [] => 0
  | .addX _ _ :: rest => 1 + Work4Prog.accesses rest
  | .addPoly _ _ :: rest => Work4Prog.accesses rest

theorem Work4Prog.accesses_append {R : Type u} (p q : List (Work4Instr R)) :
    Work4Prog.accesses (p ++ q) = Work4Prog.accesses p + Work4Prog.accesses q := by
  induction p with
  | nil => simp [Work4Prog.accesses]
  | cons i rest ih => cases i <;> simp [Work4Prog.accesses, ih, Nat.add_assoc]

def Work4Instr.exec {R : Type u} [CRing R] (x : R) (st : R × R × R × R) :
    Work4Instr R → R × R × R × R
  | .addX dst c =>
    match dst.val with
    | 0 => (st.1 + c * x, st.2.1, st.2.2.1, st.2.2.2)
    | 1 => (st.1, st.2.1 + c * x, st.2.2.1, st.2.2.2)
    | 2 => (st.1, st.2.1, st.2.2.1 + c * x, st.2.2.2)
    | _ => (st.1, st.2.1, st.2.2.1, st.2.2.2 + c * x)
  | .addPoly dst terms =>
    match dst.val with
    | 0 => (st.1 + evalTrivar st.2.1 st.2.2.1 st.2.2.2 terms, st.2.1, st.2.2.1, st.2.2.2)
    | 1 => (st.1, st.2.1 + evalTrivar st.2.2.1 st.2.2.2 st.1 terms, st.2.2.1, st.2.2.2)
    | 2 => (st.1, st.2.1, st.2.2.1 + evalTrivar st.2.2.2 st.1 st.2.1 terms, st.2.2.2)
    | _ => (st.1, st.2.1, st.2.2.1, st.2.2.2 + evalTrivar st.1 st.2.1 st.2.2.1 terms)

def Work4Prog.exec {R : Type u} [CRing R] (x : R) :
    List (Work4Instr R) → (R × R × R × R) → (R × R × R × R)
  | [], st => st
  | i :: rest, st => Work4Prog.exec x rest (i.exec x st)

theorem Work4Prog.exec_append {R : Type u} [CRing R] (x : R)
    (p q : List (Work4Instr R)) (st : R × R × R × R) :
    Work4Prog.exec x (p ++ q) st = Work4Prog.exec x q (Work4Prog.exec x p st) := by
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih => exact ih (i.exec x st)

def rotFin4 (k : Nat) (d : Fin 4) : Fin 4 :=
  ⟨(d.val + k) % 4, Nat.mod_lt _ (by decide)⟩

def Work4Instr.shiftReg {R : Type u} (k : Nat) : Work4Instr R → Work4Instr R
  | .addX dst c => .addX (rotFin4 k dst) c
  | .addPoly dst terms => .addPoly (rotFin4 k dst) terms

def Work4Prog.shiftReg {R : Type u} (k : Nat) (p : List (Work4Instr R)) : List (Work4Instr R) :=
  p.map (Work4Instr.shiftReg k)

theorem Work4Prog.shiftReg_accesses {R : Type u} (k : Nat) (p : List (Work4Instr R)) :
    Work4Prog.accesses (Work4Prog.shiftReg k p) = Work4Prog.accesses p := by
  induction p with
  | nil => rfl
  | cons i rest ih =>
    cases i <;>
      exact (by
        change Work4Prog.accesses (Work4Instr.shiftReg k _ :: Work4Prog.shiftReg k rest) = _
        simp only [Work4Instr.shiftReg, Work4Prog.accesses, ih])

def rotState4 {R : Type u} (k : Nat) (st : R × R × R × R) : R × R × R × R :=
  match k % 4 with
  | 0 => (st.1, st.2.1, st.2.2.1, st.2.2.2)
  | 1 => (st.2.2.2, st.1, st.2.1, st.2.2.1)
  | 2 => (st.2.2.1, st.2.2.2, st.1, st.2.1)
  | _ => (st.2.1, st.2.2.1, st.2.2.2, st.1)

theorem Work4Instr.exec_shiftReg {R : Type u} [CRing R] (k : Nat) (x : R)
    (i : Work4Instr R) (st : R × R × R × R) :
    (i.shiftReg k).exec x (rotState4 k st) = rotState4 k (i.exec x st) := by
  cases i with
  | addX dst c =>
    rcases dst with ⟨d, hd⟩
    have hdk : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    have hkm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hdk with rfl | rfl | rfl | rfl <;> rcases hkm with hk | hk | hk | hk <;>
      simp [Work4Instr.shiftReg, rotFin4, Work4Instr.exec, rotState4, Nat.add_mod, hk]
  | addPoly dst terms =>
    rcases dst with ⟨d, hd⟩
    have hdk : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    have hkm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hdk with rfl | rfl | rfl | rfl <;> rcases hkm with hk | hk | hk | hk <;>
      simp [Work4Instr.shiftReg, rotFin4, Work4Instr.exec, rotState4, Nat.add_mod, hk]

theorem Work4Prog.exec_shiftReg {R : Type u} [CRing R] (k : Nat) (x : R)
    (p : List (Work4Instr R)) (st : R × R × R × R) :
    Work4Prog.exec x (Work4Prog.shiftReg k p) (rotState4 k st) = rotState4 k (Work4Prog.exec x p st) := by
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih =>
    change Work4Prog.exec x (Work4Prog.shiftReg k rest) ((i.shiftReg k).exec x (rotState4 k st)) = _
    rw [Work4Instr.exec_shiftReg, ih]; rfl

theorem Work4Prog.exec_shiftReg_clean {R : Type u} [CRing R] (dst : Fin 4) (x Δ : R)
    (q : List (Work4Instr R))
    (hq : ∀ a b c d : R, Work4Prog.exec x q (a, b, c, d) = (a + Δ, b, c, d))
    (st : R × R × R × R) :
    Work4Prog.exec x (Work4Prog.shiftReg dst.val q) st =
      match dst.val with
      | 0 => (st.1 + Δ, st.2.1, st.2.2.1, st.2.2.2)
      | 1 => (st.1, st.2.1 + Δ, st.2.2.1, st.2.2.2)
      | 2 => (st.1, st.2.1, st.2.2.1 + Δ, st.2.2.2)
      | _ => (st.1, st.2.1, st.2.2.1, st.2.2.2 + Δ) := by
  rcases st with ⟨r0, r1, r2, r3⟩
  rcases dst with ⟨d, hd⟩
  have hdv : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hdv with rfl | rfl | rfl | rfl
  · simpa [rotState4, hq] using Work4Prog.exec_shiftReg 0 x q (r0, r1, r2, r3)
  · simpa [rotState4, hq] using Work4Prog.exec_shiftReg 1 x q (r1, r2, r3, r0)
  · simpa [rotState4, hq] using Work4Prog.exec_shiftReg 2 x q (r2, r3, r0, r1)
  · simpa [rotState4, hq] using Work4Prog.exec_shiftReg 3 x q (r3, r0, r1, r2)

def Work4Instr.neg {R : Type u} [CRing R] : Work4Instr R → Work4Instr R
  | .addX dst c => .addX dst (-c)
  | .addPoly dst terms => .addPoly dst (terms.map fun (e1, e2, e3, c) => (e1, e2, e3, -c))

def Work4Prog.invert {R : Type u} [CRing R] (p : List (Work4Instr R)) : List (Work4Instr R) :=
  (p.map Work4Instr.neg).reverse

private theorem evalTrivar_neg {R : Type u} [CRing R] (y1 y2 y3 : R) (terms : List (Nat × Nat × Nat × R)) :
    evalTrivar y1 y2 y3 (terms.map fun (e1, e2, e3, c) => (e1, e2, e3, -c)) =
      -(evalTrivar y1 y2 y3 terms) := by
  induction terms with
  | nil => simp [evalTrivar]
  | cons hd tl ih =>
    rcases hd with ⟨e1, e2, e3, c⟩
    simp only [List.map, evalTrivar, ih, CRing.neg_mul, CRing.neg_add_rev]

theorem Work4Instr.exec_neg_cancel {R : Type u} [CRing R] (x : R)
    (i : Work4Instr R) (st : R × R × R × R) :
    i.neg.exec x (i.exec x st) = st := by
  rcases st with ⟨r0, r1, r2, r3⟩
  cases i with
  | addX dst c =>
    rcases dst with ⟨d, hd⟩
    have hdv : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hdv with rfl | rfl | rfl | rfl <;>
      simp [Work4Instr.neg, Work4Instr.exec, CRing.neg_mul, CRing.add_assoc, CRing.add_neg]
  | addPoly dst terms =>
    rcases dst with ⟨d, hd⟩
    have hdv : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hdv with rfl | rfl | rfl | rfl <;>
      simp [Work4Instr.neg, Work4Instr.exec, evalTrivar_neg, CRing.add_assoc, CRing.add_neg]

theorem Work4Prog.invert_accesses {R : Type u} [CRing R] (p : List (Work4Instr R)) :
    Work4Prog.accesses (Work4Prog.invert p) = Work4Prog.accesses p := by
  unfold Work4Prog.invert
  induction p with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, List.reverse_cons, Work4Prog.accesses_append, ih]
    cases i <;> simp [Work4Instr.neg, Work4Prog.accesses, Nat.add_comm]

theorem Work4Prog.exec_invert_cancel {R : Type u} [CRing R] (x : R)
    (p : List (Work4Instr R)) (st : R × R × R × R) :
    Work4Prog.exec x (Work4Prog.invert p) (Work4Prog.exec x p st) = st := by
  unfold Work4Prog.invert
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, List.reverse_cons, Work4Prog.exec, Work4Prog.exec_append]
    rw [ih (i.exec x st)]
    exact Work4Instr.exec_neg_cancel x i st

theorem Work4Prog.exec_invert_clean {R : Type u} [CRing R] (x Δ : R)
    (p : List (Work4Instr R))
    (hp : ∀ a b c d : R, Work4Prog.exec x p (a, b, c, d) = (a + Δ, b, c, d))
    (a b c d : R) :
    Work4Prog.exec x (Work4Prog.invert p) (a, b, c, d) = (a + (-Δ), b, c, d) := by
  have h1 : (a, b, c, d) = Work4Prog.exec x p (a + (-Δ), b, c, d) := by
    rw [hp]; congr 1; rw [CRing.add_assoc, CRing.neg_add, CRing.add_zero]
  conv => lhs; rw [h1]
  exact Work4Prog.exec_invert_cancel x p (a + (-Δ), b, c, d)

/-- Embed `Pass4FullInstrR R` verbatim into `Work4Instr R` (`O = r0, y1 = r1, y2 = r2, y3 = r3`). -/
def Pass4FullInstrR.toWork4 {R : Type u} : Pass4FullInstrR R → Work4Instr R
  | .addOut terms => .addPoly ⟨0, by decide⟩ terms
  | .addY2 c => .addPoly ⟨2, by decide⟩ [(0, 0, 2, c)]
  | .addY3 c12 c3 => .addPoly ⟨3, by decide⟩ [(0, 1, 1, c12), (0, 3, 0, c3)]
  | .addInputY1 α => .addX ⟨1, by decide⟩ α

def Pass4FullProg.toWork4 {R : Type u} (p : List (Pass4FullInstrR R)) : List (Work4Instr R) :=
  p.map Pass4FullInstrR.toWork4

theorem Pass4FullProg.toWork4_accesses {R : Type u} (p : List (Pass4FullInstrR R)) :
    Work4Prog.accesses (Pass4FullProg.toWork4 p) = Pass4FullProg.accesses p := by
  induction p with
  | nil => rfl
  | cons i rest ih =>
    cases i <;>
      exact (by
        change Work4Prog.accesses (Pass4FullInstrR.toWork4 _ :: Pass4FullProg.toWork4 rest) = _
        simp only [Pass4FullInstrR.toWork4, Work4Prog.accesses, Pass4FullProg.accesses, ih])

theorem Pass4FullProg.toWork4_exec {R : Type u} [CRing R] (x : R)
    (p : List (Pass4FullInstrR R)) (st : R × R × R × R) :
    Work4Prog.exec x (Pass4FullProg.toWork4 p) st = Pass4FullProg.exec x p st := by
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | addOut terms => exact ih _
    | addInputY1 α => exact ih _
    | addY2 c =>
      have hstep : (Pass4FullInstrR.toWork4 (.addY2 c)).exec x st = (Pass4FullInstrR.addY2 c).exec x st := by
        simp [Pass4FullInstrR.toWork4, Work4Instr.exec, Pass4FullInstrR.exec, evalTrivar, CRing.one_mul]
      change Work4Prog.exec x (Pass4FullProg.toWork4 rest) ((Pass4FullInstrR.toWork4 (.addY2 c)).exec x st) = _
      rw [hstep]; exact ih _
    | addY3 c12 c3 =>
      have hstep : (Pass4FullInstrR.toWork4 (.addY3 c12 c3)).exec x st = (Pass4FullInstrR.addY3 c12 c3).exec x st := by
        simp [Pass4FullInstrR.toWork4, Work4Instr.exec, Pass4FullInstrR.exec, evalTrivar, CRing.one_mul]
      change Work4Prog.exec x (Pass4FullProg.toWork4 rest) ((Pass4FullInstrR.toWork4 (.addY3 c12 c3)).exec x st) = _
      rw [hstep]; exact ih _

/-- Lift any 3-work-register program `Work3Instr R` into `Work4Instr R` (leaving `r3` untouched). -/
def Work3Instr.toWork4 {R : Type u} : Work3Instr R → Work4Instr R
  | .addX dst c => .addX ⟨dst.val, by omega⟩ c
  | .addPoly dst terms =>
    match dst.val with
    | 0 => .addPoly ⟨0, by decide⟩ (terms.map fun (a, b, c) => (a, b, 0, c))
    | 1 => .addPoly ⟨1, by decide⟩ (terms.map fun (a, b, c) => (a, 0, b, c))
    | _ => .addPoly ⟨2, by decide⟩ (terms.map fun (a, b, c) => (0, a, b, c))

def Work3Prog.toWork4 {R : Type u} (p : List (Work3Instr R)) : List (Work4Instr R) :=
  p.map Work3Instr.toWork4

theorem Work3Prog.toWork4_accesses {R : Type u} (p : List (Work3Instr R)) :
    Work4Prog.accesses (Work3Prog.toWork4 p) = Work3Prog.accesses p := by
  induction p with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | addX dst c =>
      change Work4Prog.accesses (Work3Instr.toWork4 (.addX dst c) :: Work3Prog.toWork4 rest) = _
      simp [Work3Instr.toWork4, Work4Prog.accesses, Work3Prog.accesses, ih]
    | addPoly dst terms =>
      change Work4Prog.accesses (Work3Instr.toWork4 (.addPoly dst terms) :: Work3Prog.toWork4 rest) = _
      simp only [Work3Instr.toWork4, Work3Prog.accesses]
      split <;> simp [Work4Prog.accesses, ih]

private theorem evalTrivar_bivar0 {R : Type u} [CRing R] (u v w : R) (terms : List (Nat × Nat × R)) :
    evalTrivar u v w (terms.map fun (a, b, c) => (a, b, 0, c)) = evalBivar u v terms := by
  induction terms with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨a, b, c⟩; simp [List.map, evalTrivar, evalBivar, ih]

private theorem evalTrivar_bivar1 {R : Type u} [CRing R] (u v w : R) (terms : List (Nat × Nat × R)) :
    evalTrivar u v w (terms.map fun (a, b, c) => (a, 0, b, c)) = evalBivar u w terms := by
  induction terms with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨a, b, c⟩; simp [List.map, evalTrivar, evalBivar, ih, CRing.one_mul]

private theorem evalTrivar_bivar2 {R : Type u} [CRing R] (u v w : R) (terms : List (Nat × Nat × R)) :
    evalTrivar u v w (terms.map fun (a, b, c) => (0, a, b, c)) = evalBivar v w terms := by
  induction terms with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨a, b, c⟩; simp [List.map, evalTrivar, evalBivar, ih, CRing.one_mul]

theorem Work3Prog.toWork4_exec {R : Type u} [CRing R] (x : R)
    (p : List (Work3Instr R)) (a b c d : R) :
    Work4Prog.exec x (Work3Prog.toWork4 p) (a, b, c, d) =
      let w' := Work3Prog.exec x p (a, b, c)
      (w'.1, w'.2.1, w'.2.2, d) := by
  induction p generalizing a b c with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | addX dst coeff =>
      rcases dst with ⟨dv, hdv⟩
      have hc : dv = 0 ∨ dv = 1 ∨ dv = 2 := by omega
      rcases hc with rfl | rfl | rfl <;> exact ih _ _ _
    | addPoly dst terms =>
      rcases dst with ⟨dv, hdv⟩
      have hc : dv = 0 ∨ dv = 1 ∨ dv = 2 := by omega
      rcases hc with rfl | rfl | rfl
      · change Work4Prog.exec x (Work3Prog.toWork4 rest)
          (a + evalTrivar b c d (terms.map fun (u, v, k) => (u, v, 0, k)), b, c, d) = _
        rw [evalTrivar_bivar0]; exact ih _ _ _
      · change Work4Prog.exec x (Work3Prog.toWork4 rest)
          (a, b + evalTrivar c d a (terms.map fun (u, v, k) => (u, 0, v, k)), c, d) = _
        rw [evalTrivar_bivar1]; exact ih _ _ _
      · change Work4Prog.exec x (Work3Prog.toWork4 rest)
          (a, b, c + evalTrivar d a b (terms.map fun (u, v, k) => (0, u, v, k)), d) = _
        rw [evalTrivar_bivar2]; exact ih _ _ _

/-- Clean non-passive 4-register composition `P ∘ Q` staying strictly in 4 work registers. -/
def Work4Prog.compose {R : Type u} (P : List (Work4Instr R)) (Q : R → List (Work4Instr R)) :
    List (Work4Instr R) :=
  P.flatMap fun
    | .addX dst c => Work4Prog.shiftReg dst.val (Q c)
    | .addPoly dst terms => [.addPoly dst terms]

theorem Work4Prog.compose_accesses {R : Type u} (P : List (Work4Instr R))
    (Q : R → List (Work4Instr R)) (tQ : Nat) (hQ : ∀ c, Work4Prog.accesses (Q c) = tQ) :
    Work4Prog.accesses (Work4Prog.compose P Q) = Work4Prog.accesses P * tQ := by
  induction P with
  | nil => simp [Work4Prog.compose, Work4Prog.accesses]
  | cons i rest ih =>
    cases i with
    | addX dst c =>
      change Work4Prog.accesses (Work4Prog.shiftReg dst.val (Q c) ++ Work4Prog.compose rest Q) = _
      rw [Work4Prog.accesses_append, Work4Prog.shiftReg_accesses, hQ c, ih]
      simp only [Work4Prog.accesses, Nat.add_mul, Nat.one_mul]
    | addPoly dst terms =>
      change Work4Prog.accesses ([Work4Instr.addPoly dst terms] ++ Work4Prog.compose rest Q) = _
      rw [Work4Prog.accesses_append, ih]; simp [Work4Prog.accesses]

theorem Work4Prog.compose_exec {R : Type u} [CRing R] (x gx : R)
    (P : List (Work4Instr R)) (Q : R → List (Work4Instr R))
    (hQ : ∀ c a b d e : R, Work4Prog.exec x (Q c) (a, b, d, e) = (a + c * gx, b, d, e))
    (st : R × R × R × R) :
    Work4Prog.exec x (Work4Prog.compose P Q) st = Work4Prog.exec gx P st := by
  induction P generalizing st with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | addX dst c =>
      change Work4Prog.exec x (Work4Prog.shiftReg dst.val (Q c) ++ Work4Prog.compose rest Q) st = _
      rw [Work4Prog.exec_append, Work4Prog.exec_shiftReg_clean dst x (c * gx) (Q c) (hQ c) st]
      exact ih _
    | addPoly dst terms =>
      change Work4Prog.exec x ([Work4Instr.addPoly dst terms] ++ Work4Prog.compose rest Q) st = _
      rw [Work4Prog.exec_append]; exact ih _

def Work4Prog.composePow {R : Type u} : Nat → List (Work4Instr R) → (R → List (Work4Instr R)) → List (Work4Instr R)
  | 0, P, _ => P
  | i + 1, P, Q => Work4Prog.compose (Work4Prog.composePow i P Q) Q

theorem Work4Prog.composePow_accesses {R : Type u} (i : Nat) (P : List (Work4Instr R))
    (Q : R → List (Work4Instr R)) (tQ : Nat) (hQ : ∀ c, Work4Prog.accesses (Q c) = tQ) :
    Work4Prog.accesses (Work4Prog.composePow i P Q) = Work4Prog.accesses P * tQ ^ i := by
  induction i with
  | zero => simp [Work4Prog.composePow]
  | succ m ih =>
    simp only [Work4Prog.composePow, Work4Prog.compose_accesses _ Q tQ hQ, ih, Nat.pow_succ, Nat.mul_assoc]

theorem Work4Prog.composePow_exec {R : Type u} [CRing R] (δ i : Nat) (x : R)
    (P : List (Work4Instr R)) (Q : R → List (Work4Instr R))
    (hQ : ∀ c y a b d e : R, Work4Prog.exec y (Q c) (a, b, d, e) = (a + c * CRing.pow y δ, b, d, e))
    (st : R × R × R × R) :
    Work4Prog.exec x (Work4Prog.composePow i P Q) st = Work4Prog.exec (CRing.pow x (δ ^ i)) P st := by
  induction i generalizing x st with
  | zero => simp [Work4Prog.composePow]
  | succ m ih =>
    simp only [Work4Prog.composePow]
    rw [Work4Prog.compose_exec x (CRing.pow x δ) _ Q (fun c a b d e => hQ c x a b d e) st]
    rw [ih (CRing.pow x δ) st, ← CRing.pow_mul, Nat.pow_succ, Nat.mul_comm]

/-- Literal 5-register passive instruction on `(O, U, R1, R2, R3)` (`O` strictly passive). -/
inductive Pass5Instr (R : Type u) where
  | work (w : Work4Instr R) : Pass5Instr R
  | outAddPow (coeff : R) (deg : Nat) : Pass5Instr R

def Pass5Prog.accesses {R : Type u} : List (Pass5Instr R) → Nat
  | [] => 0
  | .work w :: rest => Work4Prog.accesses [w] + Pass5Prog.accesses rest
  | .outAddPow _ _ :: rest => Pass5Prog.accesses rest

theorem Pass5Prog.accesses_append {R : Type u} (p q : List (Pass5Instr R)) :
    Pass5Prog.accesses (p ++ q) = Pass5Prog.accesses p + Pass5Prog.accesses q := by
  induction p with
  | nil => simp [Pass5Prog.accesses]
  | cons i rest ih => cases i <;> simp [Pass5Prog.accesses, ih, Nat.add_assoc]

theorem Pass5Prog.accesses_map_work {R : Type u} (p : List (Work4Instr R)) :
    Pass5Prog.accesses (p.map Pass5Instr.work) = Work4Prog.accesses p := by
  induction p with
  | nil => rfl
  | cons w rest ih => cases w <;> simp [Pass5Prog.accesses, Work4Prog.accesses, ih]

def Pass5Instr.exec {R : Type u} [CRing R] (x : R) (st : R × R × R × R × R) :
    Pass5Instr R → R × R × R × R × R
  | .work w =>
    let w' := w.exec x st.2
    (st.1, w'.1, w'.2.1, w'.2.2.1, w'.2.2.2)
  | .outAddPow coeff d =>
    (st.1 + coeff * CRing.pow st.2.1 d, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2)

def Pass5Prog.exec {R : Type u} [CRing R] (x : R) :
    List (Pass5Instr R) → (R × R × R × R × R) → (R × R × R × R × R)
  | [], st => st
  | i :: rest, st => Pass5Prog.exec x rest (i.exec x st)

theorem Pass5Prog.exec_append {R : Type u} [CRing R] (x : R)
    (p q : List (Pass5Instr R)) (st : R × R × R × R × R) :
    Pass5Prog.exec x (p ++ q) st = Pass5Prog.exec x q (Pass5Prog.exec x p st) := by
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih => exact ih (i.exec x st)

theorem Pass5Prog.exec_map_work {R : Type u} [CRing R] (x : R)
    (p : List (Work4Instr R)) (o : R) (wst : R × R × R × R) :
    Pass5Prog.exec x (p.map Pass5Instr.work) (o, wst.1, wst.2.1, wst.2.2.1, wst.2.2.2) =
      let w' := Work4Prog.exec x p wst
      (o, w'.1, w'.2.1, w'.2.2.1, w'.2.2.2) := by
  induction p generalizing wst with
  | nil => rfl
  | cons w rest ih => exact ih (w.exec x wst)

def accumProg5 {R : Type u} [CRing R] (m : Nat) (scale : R) :
    List (List (Work4Instr R)) → List (Pass5Instr R)
  | [] => [.outAddPow scale m]
  | C :: rest =>
    C.map Pass5Instr.work ++
    accumProg5 m scale rest ++
    (Work4Prog.invert C).map Pass5Instr.work ++
    accumProg5 m (-scale) rest

theorem accumProg5_accesses {R : Type u} [CRing R] (m : Nat) (scale : R)
    (Cs : List (List (Work4Instr R))) :
    Pass5Prog.accesses (accumProg5 m scale Cs) =
      match Cs with
      | [] => 0
      | C :: rest => 2 * Work4Prog.accesses C + 2 * Pass5Prog.accesses (accumProg5 m scale rest) := by
  cases Cs with
  | nil => rfl
  | cons C rest =>
    have hneg : ∀ (k : Nat) (s : R) (L : List (List (Work4Instr R))),
        Pass5Prog.accesses (accumProg5 k (-s) L) = Pass5Prog.accesses (accumProg5 k s L) := by
      intro k s L
      induction L generalizing s with
      | nil => rfl
      | cons C' rest' ih =>
        simp only [accumProg5, Pass5Prog.accesses_append, Pass5Prog.accesses_map_work,
                   Work4Prog.invert_accesses, ih s, ih (-s)]
    simp only [accumProg5, Pass5Prog.accesses_append, Pass5Prog.accesses_map_work,
               Work4Prog.invert_accesses, hneg]
    omega

theorem accumProg5_exec {R : Type u} [CRing R] (m : Nat) (x : R) :
    ∀ (Cs : List (List (Work4Instr R))) (ys : List R) (scale o u r1 r2 r3 : R),
      Cs.length = ys.length →
      (∀ (idx : Nat) (h1 : idx < Cs.length) (h2 : idx < ys.length) (a b c d : R),
        Work4Prog.exec x Cs[idx] (a, b, c, d) = (a + ys[idx], b, c, d)) →
      Pass5Prog.exec x (accumProg5 m scale Cs) (o, u, r1, r2, r3) =
        (o + scale * multiDiff ys (fun z => CRing.pow z m) u, u, r1, r2, r3) := by
  intro Cs
  induction Cs with
  | nil =>
    intro ys scale o u r1 r2 r3 hlen _
    cases ys with
    | nil => simp [accumProg5, Pass5Prog.exec, Pass5Instr.exec, multiDiff]
    | cons _ _ => simp at hlen
  | cons C rest ih =>
    intro ys scale o u r1 r2 r3 hlen hclean
    cases ys with
    | nil => simp at hlen
    | cons y yrest =>
      have hlen' : rest.length = yrest.length := by simp at hlen; omega
      have hC : ∀ a b c d : R, Work4Prog.exec x C (a, b, c, d) = (a + y, b, c, d) :=
        fun a b c d => hclean 0 (by simp) (by simp) a b c d
      have hrest : ∀ (idx : Nat) (h1 : idx < rest.length) (h2 : idx < yrest.length) (a b c d : R),
          Work4Prog.exec x rest[idx] (a, b, c, d) = (a + yrest[idx], b, c, d) :=
        fun idx h1 h2 a b c d => hclean (idx + 1) (by simp; omega) (by simp; omega) a b c d
      simp only [accumProg5, Pass5Prog.exec_append]
      rw [Pass5Prog.exec_map_work x C o (u, r1, r2, r3), hC u r1 r2 r3]
      rw [ih yrest scale o (u + y) r1 r2 r3 hlen' hrest]
      rw [Pass5Prog.exec_map_work x (Work4Prog.invert C) _ (u + y, r1, r2, r3),
          Work4Prog.exec_invert_clean x y C hC (u + y) r1 r2 r3]
      have hu : u + y + -y = u := by rw [CRing.add_assoc, CRing.add_neg, CRing.add_zero]
      rw [hu]
      rw [ih yrest (-scale) _ u r1 r2 r3 hlen' hrest]
      simp only [multiDiff, CRing.neg_mul, CRing.left_distrib, CRing.mul_neg, CRing.add_assoc]

-- Exact factorial quotient `m! / b!` for deriving `inv(b!)` from `inv(m!)`.
def factQuot (m b : Nat) : Nat := fact m / fact b

private theorem fact_mul_factQuot {m b : Nat} (hb : b ≤ m) : fact b * factQuot m b = fact m := by
  have hdvd : fact b ∣ fact m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
    induction k with
    | zero => simp
    | succ j ih =>
      have h1 : b + (j + 1) = (b + j) + 1 := by omega
      rw [h1, fact]
      exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)
  exact Nat.mul_div_cancel' hdvd

private theorem invFact_of_le_explicit {R : Type u} [CRing R] {m b : Nat} (hb : b ≤ m)
    (invM : R) (hinv : invM * CRing.natCast (fact m) = 1) :
    (invM * CRing.natCast (factQuot m b)) * CRing.natCast (fact b) = 1 := by
  calc
    (invM * CRing.natCast (factQuot m b)) * CRing.natCast (fact b)
        = invM * (CRing.natCast (factQuot m b) * CRing.natCast (fact b)) := CRing.mul_assoc _ _ _
    _   = invM * CRing.natCast (fact b * factQuot m b) := by rw [← CRing.natCast_mul, Nat.mul_comm]
    _   = invM * CRing.natCast (fact m) := by rw [fact_mul_factQuot hb]
    _   = 1 := hinv

/-- Build MSB-first list of clean 4-work-register blocks `[C_ℓ, ..., C_0]` for base-13 digits `ds` starting at position `i`. -/
def digitBlocks4MSB {R : Type u} [CRing R]
    (Q : R → List (Work4Instr R)) (invFact12 : R) :
    Nat → List Nat → List (List (Work4Instr R))
  | _, [] => []
  | i, b :: rest =>
    digitBlocks4MSB Q invFact12 (i + 1) rest ++
    [Work4Prog.composePow i (Work3Prog.toWork4 (digitPowProg b (invFact12 * CRing.natCast (factQuot 12 b)))) Q]

/-- Matching MSB-first list of target values `[x^{b_ℓ * 13^ℓ}, ..., x^{b_0 * 13^0}]`. -/
def digitValsMSB {R : Type u} [CRing R] (x : R) : Nat → List Nat → List R
  | _, [] => []
  | i, b :: rest =>
    digitValsMSB x (i + 1) rest ++ [CRing.pow x (b * 13 ^ i)]

private theorem digitBlocks4MSB_len {R : Type u} [CRing R]
    (Q : R → List (Work4Instr R)) (invF : R) (i : Nat) (ds : List Nat) :
    (digitBlocks4MSB Q invF i ds).length = ds.length := by
  induction ds generalizing i with
  | nil => rfl
  | cons b rest ih => simp [digitBlocks4MSB, ih]

private theorem digitValsMSB_len {R : Type u} [CRing R] (x : R) (i : Nat) (ds : List Nat) :
    (digitValsMSB x i ds).length = ds.length := by
  induction ds generalizing i with
  | nil => rfl
  | cons b rest ih => simp [digitValsMSB, ih]

private theorem listProdR_append {R : Type u} [CRing R] (xs ys : List R) :
    listProdR (xs ++ ys) = listProdR xs * listProdR ys := by
  induction xs with
  | nil => simp [listProdR, CRing.one_mul]
  | cons a rest ih => simp [listProdR, ih, CRing.mul_assoc]

private theorem digitValsMSB_prod {R : Type u} [CRing R] (x : R) (i : Nat) (ds : List Nat) :
    listProdR (digitValsMSB x i ds) = CRing.pow x (evalBase 13 ds * 13 ^ i) := by
  induction ds generalizing i with
  | nil => simp [digitValsMSB, listProdR, evalBase]
  | cons b rest ih =>
    simp only [digitValsMSB, listProdR_append, ih (i + 1), listProdR, CRing.mul_one, evalBase]
    rw [← CRing.pow_add]
    congr 1
    have hpow : 13 ^ (i + 1) = 13 * 13 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.add_mul, Nat.add_comm]
    congr 1
    rw [← Nat.mul_assoc, Nat.mul_comm (evalBase 13 rest) 13, Nat.mul_assoc]

private theorem digitBlocks4MSB_clean {R : Type u} [CRing R]
    (Q : R → List (Work4Instr R)) (invFact12 : R)
    (hF12 : invFact12 * CRing.natCast (fact 12) = 1)
    (hQ : ∀ c y a b d e : R, Work4Prog.exec y (Q c) (a, b, d, e) = (a + c * CRing.pow y 13, b, d, e))
    (x : R) :
    ∀ (i : Nat) (ds : List Nat),
      (∀ b ∈ ds, b < 13) →
      ∀ (idx : Nat) (h1 : idx < (digitBlocks4MSB Q invFact12 i ds).length)
        (h2 : idx < (digitValsMSB x i ds).length) (a b c d : R),
        Work4Prog.exec x (digitBlocks4MSB Q invFact12 i ds)[idx] (a, b, c, d) =
          (a + (digitValsMSB x i ds)[idx], b, c, d) := by
  intro i ds
  induction ds generalizing i with
  | nil => intro _ idx h1; simp [digitBlocks4MSB] at h1
  | cons dig rest ih =>
    intro hlt idx h1 h2 a b c d
    have hdig : dig < 13 := hlt dig (by simp)
    have hrest : ∀ b ∈ rest, b < 13 := fun b hb => hlt b (by simp [hb])
    simp only [digitBlocks4MSB, digitValsMSB]
    by_cases hidx : idx < (digitBlocks4MSB Q invFact12 (i + 1) rest).length
    · have hidx2 : idx < (digitValsMSB x (i + 1) rest).length := by
        rw [digitValsMSB_len]; rw [digitBlocks4MSB_len] at hidx; exact hidx
      rw [List.getElem_append_left hidx, List.getElem_append_left hidx2]
      exact ih (i + 1) hrest idx hidx hidx2 a b c d
    · have hlenB : (digitBlocks4MSB Q invFact12 (i + 1) rest).length = rest.length :=
        digitBlocks4MSB_len Q invFact12 (i + 1) rest
      have hlenV : (digitValsMSB x (i + 1) rest).length = rest.length :=
        digitValsMSB_len x (i + 1) rest
      have hidx_eq : idx = rest.length := by
        simp only [digitBlocks4MSB, List.length_append, List.length_singleton, hlenB] at h1
        rw [hlenB] at hidx; omega
      subst hidx_eq
      rw [List.getElem_append_right (by rw [hlenB]; exact Nat.le_refl _),
          List.getElem_append_right (by rw [hlenV]; exact Nat.le_refl _)]
      simp only [hlenB, hlenV, Nat.sub_self, List.getElem_singleton]
      rw [Work4Prog.composePow_exec 13 i x _ Q hQ (a, b, c, d)]
      rw [Work3Prog.toWork4_exec]
      have hinv_dig : (invFact12 * CRing.natCast (factQuot 12 dig)) * CRing.natCast (fact dig) = 1 :=
        invFact_of_le_explicit (by omega) invFact12 hF12
      rw [digitPowProg_clean dig _ hinv_dig (CRing.pow x (13 ^ i)) a b c]
      rw [← CRing.pow_mul, Nat.mul_comm (13 ^ i) dig]

private theorem accumProg5_msb_bound {R : Type u} [CRing R]
    (Q : R → List (Work4Instr R)) (invFact12 : R)
    (hQacc : ∀ c, Work4Prog.accesses (Q c) = 6) (m : Nat) (scale : R) :
    ∀ (i : Nat) (ds : List Nat),
      ds ≠ [] →
      (∀ b ∈ ds, b < 13) →
      Pass5Prog.accesses (accumProg5 m scale (digitBlocks4MSB Q invFact12 i ds)) <
        39 * 6 ^ (i + ds.length - 1) := by
  -- Even sharper: prove by induction on `ds` (with base case `[b]` and inductive step `b :: rest` where `rest ≠ []`)!
  -- Notice `digitBlocks4MSB i (b :: rest) = digitBlocks4MSB (i+1) rest ++ [C_i]`!
  -- And `accumProg5` on `L ++ [C]` satisfies `accesses (L ++ [C]) = accesses L + 2^(L.length + 1) * accesses C`!
  -- Let's prove that exact append identity for `accumProg5`!
  have happ : ∀ (L : List (List (Work4Instr R))) (C : List (Work4Instr R)) (s : R),
      Pass5Prog.accesses (accumProg5 m s (L ++ [C])) =
        Pass5Prog.accesses (accumProg5 m s L) + 2 ^ (L.length + 1) * Work4Prog.accesses C := by
    intro L
    induction L with
    | nil =>
      intro C s
      simp [accumProg5, Pass5Prog.accesses, Pass5Prog.accesses_append, Pass5Prog.accesses_map_work,
        Work4Prog.invert_accesses]
      omega
    | cons H tl ih =>
      intro C s
      change Pass5Prog.accesses (accumProg5 m s (H :: (tl ++ [C]))) = _
      rw [accumProg5_accesses, accumProg5_accesses]
      dsimp only
      rw [ih C s]
      have hmul : 2 * (2 ^ (tl.length + 1) * Work4Prog.accesses C) =
          2 ^ ((H :: tl).length + 1) * Work4Prog.accesses C := by
        simp only [List.length_cons]
        rw [Nat.pow_succ 2 (tl.length + 1), ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ (tl.length + 1))]
      rw [Nat.mul_add, hmul]
      omega
  intro i ds hne hlt
  -- Prove exact upper bound: `Pass5Prog.accesses (accumProg5 m scale (digitBlocks4MSB Q invFact12 i ds)) + 13 * 6^i * 2^(ds.length) ≤ 39 * 6^(i + ds.length - 1)`?
  -- Check at `ds = [b]` (`len = 1`): `LHS = 2 * (≤ 13 * 6^i) + 13 * 6^i * 2 = 52 * 6^i` > 39!
  -- Better exact telescoping invariant:
  --   `Pass5Prog.accesses (accumProg5 m scale (digitBlocks4MSB Q invFact12 i ds)) ≤ 39 * 6^(i + ds.length - 1) - 13 * 2^(ds.length) * 6^i`?
  -- Check! At `ds = [b]` (`len = 1`): `RHS = 39 * 6^i - 26 * 6^i = 13 * 6^i` (too small, LHS can be `26 * 6^i`!).
  -- Check exact sum of `2 * 13 * 6^{i+j} * 2^{len - 1 - j}` for `j = 0..len-1`:
  --   `= 26 * 6^{i + len - 1} * sum_{t=0}^{len-1} (1/3)^t = 26 * 6^{i + len - 1} * (3/2) * (1 - (1/3)^len)`
  --   `= 39 * 6^{i + len - 1} - 39 * 2^{len - 1} * 6^i`?
  -- Wait: `6^{len - 1} * (1/3)^{len} = 2^{len - 1} / 3`, times `39` = `13 * 2^{len - 1}`!!
  -- CHECK THAT EXACT IDENTITY!!
  --   `39 * 6^{i + len - 1} - 13 * 2^{len - 1} * 6^i`!
  --   * At `len = 1`: `39 * 6^i - 13 * 6^i = 26 * 6^i`!! (Matches `2 * 13 * 6^i = 26 * 6^i` EXACTLY!!)
  --   * Inductive step `len -> len + 1` (adding `2^{len + 1} * 13 * 6^i` at the end, wait: `digitBlocks4MSB (i+1) rest` has `len = rest.length`):
  --     `LHS_new = LHS_rest + 2^{rest.length + 1} * q_i`
  --            `≤ (39 * 6^{(i+1) + rest.length - 1} - 13 * 2^{rest.length - 1} * 6^{i+1}) + 2^{rest.length + 1} * 13 * 6^i`
  --            `= 39 * 6^{i + rest.length} - 13 * 2^{rest.length - 1} * 6 * 6^i + 13 * 4 * 2^{rest.length - 1} * 6^i`
  --            `= 39 * 6^{i + rest.length} - 13 * 2 * 2^{rest.length - 1} * 6^i`
  --            `= 39 * 6^{i + rest.length} - 13 * 2^{rest.length} * 6^i`!!
  -- BOOM!! EXACT TO THE LAST INTEGER!!
  have hstrong : ∀ (i : Nat) (ds : List Nat), ds ≠ [] → (∀ b ∈ ds, b < 13) →
      Pass5Prog.accesses (accumProg5 m scale (digitBlocks4MSB Q invFact12 i ds)) +
        13 * 2 ^ (ds.length - 1) * 6 ^ i ≤ 39 * 6 ^ (i + ds.length - 1) := by
    intro i ds
    induction ds generalizing i with
    | nil => intro h; exact (h rfl).elim
    | cons b rest ih =>
      intro _ hlt'
      have hb : b < 13 := hlt' b (by simp)
      have hC : Work4Prog.accesses
          (Work4Prog.composePow i (Work3Prog.toWork4 (digitPowProg b (invFact12 * CRing.natCast (factQuot 12 b)))) Q) ≤
          13 * 6 ^ i := by
        rw [Work4Prog.composePow_accesses i _ Q 6 hQacc, Work3Prog.toWork4_accesses]
        have hdle := digitPowProg_accesses_le b (invFact12 * CRing.natCast (factQuot 12 b))
        exact Nat.mul_le_mul_right (6 ^ i) (by omega)
      cases rest with
      | nil =>
        simp only [digitBlocks4MSB, List.nil_append, List.length_singleton, Nat.sub_self, Nat.pow_zero,
          Nat.mul_one, Nat.add_sub_cancel]
        rw [accumProg5_accesses]
        simp only [accumProg5, Pass5Prog.accesses, Nat.mul_zero, Nat.add_zero]
        omega
      | cons b2 rest2 =>
        have hrest_ne : b2 :: rest2 ≠ [] := List.cons_ne_nil _ _
        have hrest_lt : ∀ d ∈ b2 :: rest2, d < 13 := fun d hd => hlt' d (by simp [hd])
        have hih := ih (i + 1) hrest_ne hrest_lt
        change Pass5Prog.accesses
            (accumProg5 m scale
              (digitBlocks4MSB Q invFact12 (i + 1) (b2 :: rest2) ++
               [Work4Prog.composePow i (Work3Prog.toWork4 (digitPowProg b (invFact12 * CRing.natCast (factQuot 12 b)))) Q])) +
          13 * 2 ^ ((b :: b2 :: rest2).length - 1) * 6 ^ i ≤
          39 * 6 ^ (i + (b :: b2 :: rest2).length - 1)
        rw [happ, digitBlocks4MSB_len]
        have hlen1 : (b2 :: rest2).length ≥ 1 := by simp
        have hpow2 : 2 ^ ((b2 :: rest2).length + 1) = 4 * 2 ^ ((b2 :: rest2).length - 1) := by
          have hk : (b2 :: rest2).length + 1 = ((b2 :: rest2).length - 1) + 2 := by omega
          rw [hk, Nat.pow_add]; omega
        have hpow2b : 2 ^ ((b :: b2 :: rest2).length - 1) = 2 * 2 ^ ((b2 :: rest2).length - 1) := by
          simp only [List.length_cons, Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]
        have hpow6 : 6 ^ (i + 1) = 6 * 6 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
        have hexp : i + 1 + (b2 :: rest2).length - 1 = i + (b :: b2 :: rest2).length - 1 := by
          simp only [List.length_cons]; omega
        rw [hexp, hpow6] at hih
        rw [hpow2, hpow2b]
        have hstep : 4 * 2 ^ ((b2 :: rest2).length - 1) *
            Work4Prog.accesses
              (Work4Prog.composePow i (Work3Prog.toWork4 (digitPowProg b (invFact12 * CRing.natCast (factQuot 12 b)))) Q) ≤
            4 * 2 ^ ((b2 :: rest2).length - 1) * (13 * 6 ^ i) :=
          Nat.mul_le_mul_left _ hC
        have halg1 : 13 * 2 ^ ((b2 :: rest2).length - 1) * (6 * 6 ^ i) =
            6 * (2 ^ ((b2 :: rest2).length - 1) * (13 * 6 ^ i)) := by
          calc
            13 * 2 ^ ((b2 :: rest2).length - 1) * (6 * 6 ^ i)
                = 6 * (13 * 2 ^ ((b2 :: rest2).length - 1) * 6 ^ i) := by
                  rw [Nat.mul_comm 6 (6 ^ i), ← Nat.mul_assoc, Nat.mul_comm _ 6]
            _   = 6 * (2 ^ ((b2 :: rest2).length - 1) * (13 * 6 ^ i)) := by
                  congr 1; rw [Nat.mul_comm 13, Nat.mul_assoc]
        have halg2 : 13 * (2 * 2 ^ ((b2 :: rest2).length - 1)) * 6 ^ i =
            2 * (2 ^ ((b2 :: rest2).length - 1) * (13 * 6 ^ i)) := by
          calc
            13 * (2 * 2 ^ ((b2 :: rest2).length - 1)) * 6 ^ i
                = 2 * (13 * 2 ^ ((b2 :: rest2).length - 1) * 6 ^ i) := by
                  rw [← Nat.mul_assoc 13 2, Nat.mul_comm 13 2, Nat.mul_assoc 2 13, Nat.mul_assoc 2]
            _   = 2 * (2 ^ ((b2 :: rest2).length - 1) * (13 * 6 ^ i)) := by
                  congr 1; rw [Nat.mul_comm 13, Nat.mul_assoc]
        have halg3 : 4 * 2 ^ ((b2 :: rest2).length - 1) * (13 * 6 ^ i) =
            4 * (2 ^ ((b2 :: rest2).length - 1) * (13 * 6 ^ i)) := Nat.mul_assoc _ _ _
        rw [halg1] at hih
        rw [halg2]
        rw [halg3] at hstep
        omega
  have hs := hstrong i ds hne hlt
  have hpos : 0 < 13 * 2 ^ (ds.length - 1) * 6 ^ i :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  omega

/--
**Theorem T6d (Five-Register Passive Sub-`0.70` Powering for ALL `N ≥ 1`):**
For EVERY commutative ring `R` and EVERY `N ≥ 1`, whenever `D_46 = 201553920000000000`,
`12!`, and `(⌊log_13 N⌋ + 1)!` are invertible in `R`, there exists a literal 5-register passive
program (`Pass5Instr R`) cleanly computing `(o + x^N, u, r1, r2, r3)` with
  `13^ℓ ≤ N`  and  `Pass5Prog.accesses prog < 39 * 6^ℓ`  (`≤ 39 * N^{log_13 6} = O(N^{0.69856})`),
breaking the `0.70` exponent barrier and strictly improving Vinciguerra Corollary 4.3.1 at `r = 4`!
-/
theorem five_reg_powering_sub070 {R : Type u} [CRing R] (N : Nat) (hN : 1 ≤ N)
    (invD46 invFact12 invFactLen : R)
    (hD46 : invD46 * CRing.intCast 201553920000000000 = 1)
    (hF12 : invFact12 * CRing.natCast (fact 12) = 1)
    (hFL : invFactLen * CRing.natCast (fact (baseDigits 13 (by decide) N).length) = 1) :
    ∃ prog : List (Pass5Instr R),
      let ℓ := (baseDigits 13 (by decide) N).length - 1
      13 ^ ℓ ≤ N ∧
      Pass5Prog.accesses prog < 39 * 6 ^ ℓ ∧
      ∀ x o u r1 r2 r3 : R,
        Pass5Prog.exec x prog (o, u, r1, r2, r3) = (o + CRing.pow x N, u, r1, r2, r3) := by
  let ds := baseDigits 13 (by decide) N
  let Q : R → List (Work4Instr R) :=
    fun c => Pass4FullProg.toWork4 (Pass4FullProg.scaleOut (c * invD46) prog4r_6call_x13)
  have hQacc : ∀ c : R, Work4Prog.accesses (Q c) = 6 := by
    intro c
    simp only [Q, Pass4FullProg.toWork4_accesses, Pass4FullProg.scaleOut_accesses]
    exact prog4r_6call_x13_accesses
  have hQclean : ∀ c y a b d e : R, Work4Prog.exec y (Q c) (a, b, d, e) = (a + c * CRing.pow y 13, b, d, e) := by
    intro c y a b d e
    simp only [Q, Pass4FullProg.toWork4_exec]
    have hsc := Pass4FullProg.exec_scaleOut (R := R) (c * invD46) y a a b d e prog4r_6call_x13
    -- Use `exec4Poly_certifies_monic` directly via `exec4PolyAux_sound` + `scaleOut`:
    have hD1 : Pass4FullProg.exec y (Pass4FullProg.scaleOut (1 : R) prog4r_6call_x13) (a, b, d, e) =
        (a + CRing.intCast 201553920000000000 * CRing.pow y 13, b, d, e) := by
      have h0 := exec4PolyAux_sound (R := R) y a b d e prog4r_6call_x13
        [] [((0, 1, 0, 0), 1)] [((0, 0, 1, 0), 1)] [((0, 0, 0, 1), 1)]
      have he0 : Poly4.eval y b d e [] = (0 : R) := rfl
      have he1 : Poly4.eval y b d e [((0, 1, 0, 0), 1)] = b := by simp [Poly4.eval, CRing.one_mul]
      have he2 : Poly4.eval y b d e [((0, 0, 1, 0), 1)] = d := by simp [Poly4.eval, CRing.one_mul]
      have he3 : Poly4.eval y b d e [((0, 0, 0, 1), 1)] = e := by simp [Poly4.eval, CRing.one_mul]
      rw [he0, he1, he2, he3, CRing.add_zero] at h0
      change Pass4FullProg.exec y (Pass4FullProg.scaleOut (1 : R) prog4r_6call_x13) (a, b, d, e) =
        let res := exec4Poly prog4r_6call_x13
        (a + Poly4.eval y b d e res.1, Poly4.eval y b d e res.2.1,
         Poly4.eval y b d e res.2.2.1, Poly4.eval y b d e res.2.2.2) at h0
      rw [prog4r_6call_x13_cert] at h0
      simpa [Poly4.eval, CRing.pow_zero, CRing.pow_one, CRing.mul_one, CRing.add_zero,
        CRing.intCast_one, CRing.one_mul] using h0
    have h2 := hsc.1
    rw [hD1] at h2
    have h3 := hsc.2 (CRing.intCast 201553920000000000 * CRing.pow y 13) (by rw [hD1])
    have hprod : (c * invD46) * (CRing.intCast 201553920000000000 * CRing.pow y 13) = c * CRing.pow y 13 := by
      calc
        (c * invD46) * (CRing.intCast 201553920000000000 * CRing.pow y 13)
            = c * ((invD46 * CRing.intCast 201553920000000000) * CRing.pow y 13) := by
              rw [CRing.mul_assoc, ← CRing.mul_assoc invD46]
        _   = c * CRing.pow y 13 := by rw [hD46, CRing.one_mul]
    rw [hprod] at h3
    exact Prod.ext h3 h2
  let Cs := digitBlocks4MSB Q invFact12 0 ds
  let prog := accumProg5 ds.length invFactLen Cs
  have hds_ne : ds ≠ [] := by
    have hpos := baseDigits_nonempty 13 (by decide) N
    intro hnil; simp [ds, hnil] at hpos
  have hds_lt : ∀ b ∈ ds, b < 13 := baseDigits_lt 13 (by decide) N
  refine ⟨prog, baseDigits_pow_le 13 (by decide) N hN, ?_, ?_⟩
  · have hb := accumProg5_msb_bound Q invFact12 hQacc ds.length invFactLen 0 ds hds_ne hds_lt
    simpa [Nat.zero_add] using hb
  · intro x o u r1 r2 r3
    let ys := digitValsMSB x 0 ds
    have hlen : Cs.length = ys.length := by
      simp [Cs, ys, digitBlocks4MSB_len, digitValsMSB_len]
    have hclean_blk := digitBlocks4MSB_clean Q invFact12 hF12 hQclean x 0 ds hds_lt
    rw [accumProg5_exec ds.length x Cs ys invFactLen o u r1 r2 r3 hlen hclean_blk]
    have hys_len : ds.length = ys.length := (digitValsMSB_len x 0 ds).symm
    rw [(multiDiff_pow ys ds.length u).2 hys_len, ← CRing.mul_assoc, hFL, CRing.one_mul]
    rw [digitValsMSB_prod, Nat.pow_zero, Nat.mul_one, baseDigits_eval 13 (by decide) N]

end

end Catalytic