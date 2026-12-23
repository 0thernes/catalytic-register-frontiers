module
-- SPDX-License-Identifier: Apache-2.0

public import Catalytic.CommRing
public import Catalytic.PrimeFieldTools

/-!
# Theorem T12: Pure-Integer 4-Register 4-Call `x^7` Sharpening (`char ≠ 2, 3`),
# Universal Weighted-Homogeneous Simplex-Centroid Barrier, and Complete All-`(r ≥ 5, t ≥ 6)`
# Trotter-Bounce Optimality Classification

This module proves three complementary theorems closing characteristic and optimality questions
for 4-register and general `r`-register passive catalytic programs:

1. **Theorem `T12a` (`four_reg_4call_x7_char_ne_2_3`):**
   Vinciguerra (`arXiv:2609.18692`, Theorem 2.3) constructs `x^{2r-1} ∈ RP^{pass}_K(r, 4)`
   under `char(K) = 0` or `char(K) > 2r - 1` (`p > 7` at `r = 4`), while `T6b` (`prog4r_6call_x13`)
   avoids `{2, 3, 5}`. Using an explicit antisymmetric 26-term pure-integer Tschirnhaus cubic-derivation
   4-register passive program `prog4_r4_x7` with exact scaling constant `D = 486 = 2 * 3^5`, we prove
   `x^7 ∈ RP^{pass}_R(4, 4)` over **every** commutative ring `R` in which `486` (equivalently `2` and `3`)
   is invertible — including **`𝔽_5`** and **`𝔽_7`**!

2. **Theorem `T12b` (`weighted_partition_centroid_bound` & `r4_weighted_dimension_barrier`):**
   For EVERY register count `r = m + 2 ≥ 2`, EVERY positive weight vector `ds = [d_1, ..., d_m]`,
   and EVERY target degree `D`:
     `(m + 1) * p(1, 1, ds; D) ≥ (D + m + 1) * p(1, ds; D)`.
   Consequently, any `t`-vertex weighted-homogeneous `r`-register passive ansatz with
   `t * p(1, ds; D) ≥ p(1, 1, ds; D)` satisfies `D ≤ (r - 1) * (t - 1)`. At `r = 4`, `D ≤ 3t - 3`
   combines with the rational separator `5 / 7` (`4^7 < 7^5` and `(3t - 3)^5 < t^7` for all `t ≥ 13`)
   to prove `log_D t > 5/7 > log_7 4` for **every** `t ≥ 13` and **every** `(d_1, d_2)` — proving
   that weighted-homogeneous `r = 4` breakthroughs beating `log_7 4` (such as `T6b` at `t = 6`) are
   confined strictly to the finite window `t ≤ 12`!

3. **Theorem `T12c` (`trotter_bounce_all_r_ge_5_optimal_at_4`):**
   Pure-`Nat` (zero `Classical.choice`!) global optimality classification of the multi-step Trotter
   bounce degree curve `D(r, t) = (r - 1) * t - (2 * r - 3)`: proves that for **EVERY `r ≥ 5`** and
   **EVERY `t ≥ 6`**, there exist `p, q` (`q > 0`) with `4^p < t^q` and `D(r, t)^q < (2r - 1)^p`,
   i.e., `log_{D(r, t)} t > log_{2r - 1} 4`. Combined with `T3f` (`r = 3 → t = 8`) and `T6c`
   (`r = 4 → t = 6`), this establishes that **`r = 3` and `r = 4` are the ONLY two register counts**
   where the multi-step Trotter bounce improves upon Vinciguerra's 4-call exponent `log_{2r - 1} 4`!
-/

namespace Catalytic

@[expose] public section

universe u

/-! ## 1. Literal 4-Register Passive-Output Model (`Pass4SharpInstr` on `(O, u, v, w)`) -/

inductive Pass4SharpInstr (R : Type u) where
  | addOut (terms : List (Nat × Nat × Nat × R)) : Pass4SharpInstr R
  | addWorkW (terms : List (Nat × Nat × R)) : Pass4SharpInstr R
  | addWorkV (coeff : R) (deg : Nat) : Pass4SharpInstr R
  | addInputU (alpha : R) : Pass4SharpInstr R

abbrev Pass4SharpIntInstr := Pass4SharpInstr Int

def Pass4SharpProg.accesses {R : Type u} : List (Pass4SharpInstr R) → Nat
  | [] => 0
  | .addOut _ :: rest => Pass4SharpProg.accesses rest
  | .addWorkW _ :: rest => Pass4SharpProg.accesses rest
  | .addWorkV _ _ :: rest => Pass4SharpProg.accesses rest
  | .addInputU _ :: rest => 1 + Pass4SharpProg.accesses rest

def evalTrivarS {R : Type u} [CRing R] (u v w : R) : List (Nat × Nat × Nat × R) → R
  | [] => 0
  | (a, b, c, k) :: rest =>
    k * (CRing.pow u a * (CRing.pow v b * CRing.pow w c)) + evalTrivarS u v w rest

def evalBivarS {R : Type u} [CRing R] (u v : R) : List (Nat × Nat × R) → R
  | [] => 0
  | (a, b, k) :: rest => k * (CRing.pow u a * CRing.pow v b) + evalBivarS u v rest

def Pass4SharpInstr.exec {R : Type u} [CRing R] (x : R) (st : R × R × R × R) :
    Pass4SharpInstr R → R × R × R × R
  | .addOut terms =>
    (st.1 + evalTrivarS st.2.1 st.2.2.1 st.2.2.2 terms, st.2.1, st.2.2.1, st.2.2.2)
  | .addWorkW terms =>
    (st.1, st.2.1, st.2.2.1, st.2.2.2 + evalBivarS st.2.1 st.2.2.1 terms)
  | .addWorkV c d =>
    (st.1, st.2.1, st.2.2.1 + c * CRing.pow st.2.1 d, st.2.2.2)
  | .addInputU α =>
    (st.1, st.2.1 + α * x, st.2.2.1, st.2.2.2)

def Pass4SharpProg.exec {R : Type u} [CRing R] (x : R) :
    List (Pass4SharpInstr R) → (R × R × R × R) → (R × R × R × R)
  | [], st => st
  | i :: rest, st => Pass4SharpProg.exec x rest (i.exec x st)

def Pass4SharpIntInstr.scaleOut {R : Type u} [CRing R] (s : R) : Pass4SharpIntInstr → Pass4SharpInstr R
  | .addOut terms => .addOut (terms.map fun (a, b, c, k) => (a, b, c, s * CRing.intCast k))
  | .addWorkW terms => .addWorkW (terms.map fun (a, b, k) => (a, b, CRing.intCast k))
  | .addWorkV c d => .addWorkV (CRing.intCast c) d
  | .addInputU α => .addInputU (CRing.intCast α)

def Pass4SharpIntProg.scaleOut {R : Type u} [CRing R] (s : R) (p : List Pass4SharpIntInstr) :
    List (Pass4SharpInstr R) :=
  p.map (Pass4SharpIntInstr.scaleOut s)

theorem Pass4SharpIntProg.scaleOut_accesses {R : Type u} [CRing R] (s : R) (p : List Pass4SharpIntInstr) :
    Pass4SharpProg.accesses (Pass4SharpIntProg.scaleOut s p) = Pass4SharpProg.accesses p := by
  induction p with
  | nil => rfl
  | cons i rest ih =>
    cases i <;>
      exact (by
        change Pass4SharpProg.accesses (Pass4SharpIntInstr.scaleOut s _ :: Pass4SharpIntProg.scaleOut s rest) = _
        simp only [Pass4SharpIntInstr.scaleOut, Pass4SharpProg.accesses, ih])

private theorem evalTrivarS_scale {R : Type u} [CRing R] (s u v w : R)
    (terms : List (Nat × Nat × Nat × Int)) :
    evalTrivarS u v w (terms.map fun (a, b, c, k) => (a, b, c, s * CRing.intCast k)) =
      s * evalTrivarS u v w (terms.map fun (a, b, c, k) => (a, b, c, CRing.intCast k)) := by
  induction terms with
  | nil => simp [evalTrivarS]
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c, k⟩
    simp only [List.map, evalTrivarS, ih, CRing.left_distrib, CRing.mul_assoc]

theorem Pass4SharpIntProg.exec_scaleOut {R : Type u} [CRing R] (s x o o' u v w : R)
    (p : List Pass4SharpIntInstr) :
    let res1 := Pass4SharpProg.exec x (Pass4SharpIntProg.scaleOut (1 : R) p) (o, u, v, w)
    let resS := Pass4SharpProg.exec x (Pass4SharpIntProg.scaleOut s p) (o', u, v, w)
    resS.2 = res1.2 ∧
    ∀ Δ : R, res1.1 = o + Δ → resS.1 = o' + s * Δ := by
  induction p generalizing o o' u v w with
  | nil =>
    refine ⟨rfl, ?_⟩
    intro Δ hΔ
    change o = o + Δ at hΔ
    have h0 : Δ = 0 := by
      have := CRing.add_left_cancel (a := o) (b := 0) (c := Δ) (by rw [CRing.add_zero]; exact hΔ)
      exact this.symm
    change o' = o' + s * Δ
    rw [h0, CRing.mul_zero, CRing.add_zero]
  | cons instr rest ih =>
    cases instr with
    | addOut terms =>
      change let res1 := Pass4SharpProg.exec x (Pass4SharpIntProg.scaleOut (1 : R) rest)
               (o + evalTrivarS u v w (terms.map fun (a, b, c, k) => (a, b, c, (1 : R) * CRing.intCast k)), u, v, w)
             let resS := Pass4SharpProg.exec x (Pass4SharpIntProg.scaleOut s rest)
               (o' + evalTrivarS u v w (terms.map fun (a, b, c, k) => (a, b, c, s * CRing.intCast k)), u, v, w)
             resS.2 = res1.2 ∧ ∀ Δ : R, res1.1 = o + Δ → resS.1 = o' + s * Δ
      let raw := evalTrivarS u v w (terms.map fun (a, b, c, k) => (a, b, c, CRing.intCast k))
      have h1 : evalTrivarS u v w (terms.map fun (a, b, c, k) => (a, b, c, (1 : R) * CRing.intCast k)) = raw := by
        rw [evalTrivarS_scale, CRing.one_mul]
      have hS : evalTrivarS u v w (terms.map fun (a, b, c, k) => (a, b, c, s * CRing.intCast k)) = s * raw :=
        evalTrivarS_scale s u v w terms
      rw [h1, hS]
      have hrec := ih (o + raw) (o' + s * raw) u v w
      refine ⟨hrec.1, ?_⟩
      intro Δ hΔ
      have hΔ' : (Pass4SharpProg.exec x (Pass4SharpIntProg.scaleOut (1 : R) rest) (o + raw, u, v, w)).1 =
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
    | addWorkW terms =>
      simp only [Pass4SharpIntProg.scaleOut, List.map, Pass4SharpIntInstr.scaleOut, Pass4SharpProg.exec,
        Pass4SharpInstr.exec]
      exact ih o o' u v (w + evalBivarS u v (terms.map fun (a, b, k) => (a, b, CRing.intCast k)))
    | addWorkV c d =>
      simp only [Pass4SharpIntProg.scaleOut, List.map, Pass4SharpIntInstr.scaleOut, Pass4SharpProg.exec,
        Pass4SharpInstr.exec]
      exact ih o o' u (v + CRing.intCast c * CRing.pow u d) w
    | addInputU α =>
      simp only [Pass4SharpIntProg.scaleOut, List.map, Pass4SharpIntInstr.scaleOut, Pass4SharpProg.exec,
        Pass4SharpInstr.exec]
      exact ih o o' (u + CRing.intCast α * x) v w

/-! ## 2. Verified Sparse 4-Variable Integer Polynomial Reducer (`Poly4S`) -/

abbrev Mon4S := Nat × Nat × Nat × Nat

def Mon4S.lt (a b : Mon4S) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
  else a.2.2.2 < b.2.2.2

abbrev Poly4S := List (Mon4S × Int)

def Poly4S.eval {R : Type u} [CRing R] (x u v w : R) : Poly4S → R
  | [] => 0
  | ((dx, du, dv, dw), c) :: rest =>
    CRing.intCast c * (CRing.pow x dx * (CRing.pow u du * (CRing.pow v dv * CRing.pow w dw))) +
      Poly4S.eval x u v w rest

def Poly4S.addAux (m1 : Mon4S) (c1 : Int) (addR1 : Poly4S → Poly4S) : Poly4S → Poly4S
  | [] => (m1, c1) :: addR1 []
  | (m2, c2) :: r2 =>
    if m1 == m2 then
      let c := c1 + c2
      if c == 0 then addR1 r2
      else (m1, c) :: addR1 r2
    else if Mon4S.lt m1 m2 then
      (m1, c1) :: addR1 ((m2, c2) :: r2)
    else
      (m2, c2) :: Poly4S.addAux m1 c1 addR1 r2

def Poly4S.add : Poly4S → Poly4S → Poly4S
  | [], q => q
  | (m1, c1) :: r1, q => Poly4S.addAux m1 c1 (Poly4S.add r1) q

def Poly4S.scale (k : Int) (p : Poly4S) : Poly4S :=
  if k == 0 then []
  else p.map fun (m, c) => (m, k * c)

def Poly4S.mulTerm (m : Mon4S) (c : Int) (p : Poly4S) : Poly4S :=
  if c == 0 then []
  else p.map fun (m', c') =>
    ((m.1 + m'.1, m.2.1 + m'.2.1, m.2.2.1 + m'.2.2.1, m.2.2.2 + m'.2.2.2), c * c')

def Poly4S.mul : Poly4S → Poly4S → Poly4S
  | [], _ => []
  | (m, c) :: rest, q => Poly4S.add (Poly4S.mulTerm m c q) (Poly4S.mul rest q)

def Poly4S.pow (p : Poly4S) : Nat → Poly4S
  | 0 => [((0, 0, 0, 0), 1)]
  | n + 1 => Poly4S.mul (Poly4S.pow p n) p

private theorem Poly4S.eval_addAux {R : Type u} [CRing R] (x u v w : R)
    (m1 : Mon4S) (c1 : Int) (r1 : Poly4S) (addR1 : Poly4S → Poly4S)
    (hadd : ∀ q, Poly4S.eval x u v w (addR1 q) = Poly4S.eval x u v w r1 + Poly4S.eval x u v w q)
    (q : Poly4S) :
    Poly4S.eval x u v w (Poly4S.addAux m1 c1 addR1 q) =
      (CRing.intCast c1 * (CRing.pow x m1.1 * (CRing.pow u m1.2.1 *
        (CRing.pow v m1.2.2.1 * CRing.pow w m1.2.2.2))) +
        Poly4S.eval x u v w r1) + Poly4S.eval x u v w q := by
  induction q with
  | nil =>
    rcases m1 with ⟨dx1, du1, dv1, dw1⟩
    simp only [Poly4S.addAux, Poly4S.eval, hadd [], CRing.add_zero]
  | cons t2 r2 ih2 =>
    rcases m1 with ⟨dx1, du1, dv1, dw1⟩
    rcases t2 with ⟨⟨dx2, du2, dv2, dw2⟩, c2⟩
    simp only [Poly4S.addAux]
    split
    · rename_i heq
      have hmeq : (dx1, du1, dv1, dw1) = (dx2, du2, dv2, dw2) := beq_iff_eq.mp heq
      cases hmeq
      split
      · rename_i hc0
        have hc : c1 + c2 = 0 := beq_iff_eq.mp hc0
        rw [hadd r2]
        simp only [Poly4S.eval]
        let M := CRing.pow x dx1 * (CRing.pow u du1 * (CRing.pow v dv1 * CRing.pow w dw1))
        have hsum : (CRing.intCast c1 : R) * M + (CRing.intCast c2 : R) * M = 0 := by
          rw [← CRing.right_distrib, ← CRing.intCast_add, hc, CRing.intCast_zero, CRing.zero_mul]
        calc
          Poly4S.eval x u v w r1 + Poly4S.eval x u v w r2
              = 0 + (Poly4S.eval x u v w r1 + Poly4S.eval x u v w r2) := (CRing.zero_add _).symm
          _   = ((CRing.intCast c1 * M + CRing.intCast c2 * M) +
                 (Poly4S.eval x u v w r1 + Poly4S.eval x u v w r2)) := by rw [hsum]
          _   = (CRing.intCast c1 * M + Poly4S.eval x u v w r1) +
                (CRing.intCast c2 * M + Poly4S.eval x u v w r2) := by
                  rw [CRing.add_assoc, ← CRing.add_assoc (CRing.intCast c2 * M),
                      CRing.add_comm (CRing.intCast c2 * M) (Poly4S.eval x u v w r1),
                      CRing.add_assoc (Poly4S.eval x u v w r1), ← CRing.add_assoc]
      · rw [Poly4S.eval, hadd r2, CRing.intCast_add, CRing.right_distrib]
        simp only [Poly4S.eval]
        let A := CRing.intCast c1 * (CRing.pow x dx1 * (CRing.pow u du1 * (CRing.pow v dv1 * CRing.pow w dw1)))
        let B := CRing.intCast c2 * (CRing.pow x dx1 * (CRing.pow u du1 * (CRing.pow v dv1 * CRing.pow w dw1)))
        let E1 := Poly4S.eval x u v w r1
        let E2 := Poly4S.eval x u v w r2
        change (A + B) + (E1 + E2) = (A + E1) + (B + E2)
        rw [CRing.add_assoc, ← CRing.add_assoc B E1 E2, CRing.add_comm B E1,
            CRing.add_assoc E1 B E2, ← CRing.add_assoc]
    · split
      · rw [Poly4S.eval, hadd (((dx2, du2, dv2, dw2), c2) :: r2)]
        simp only [Poly4S.eval, CRing.add_assoc]
      · rw [Poly4S.eval, ih2]
        simp only [Poly4S.eval]
        let A := CRing.intCast c1 * (CRing.pow x dx1 * (CRing.pow u du1 * (CRing.pow v dv1 * CRing.pow w dw1)))
        let B := CRing.intCast c2 * (CRing.pow x dx2 * (CRing.pow u du2 * (CRing.pow v dv2 * CRing.pow w dw2)))
        let E1 := Poly4S.eval x u v w r1
        let E2 := Poly4S.eval x u v w r2
        change B + ((A + E1) + E2) = (A + E1) + (B + E2)
        rw [← CRing.add_assoc, CRing.add_comm B (A + E1), CRing.add_assoc]

theorem Poly4S.eval_add {R : Type u} [CRing R] (x u v w : R) (p q : Poly4S) :
    Poly4S.eval x u v w (Poly4S.add p q) = Poly4S.eval x u v w p + Poly4S.eval x u v w q := by
  induction p generalizing q with
  | nil => simp [Poly4S.add, Poly4S.eval, CRing.zero_add]
  | cons t1 r1 ih =>
    rcases t1 with ⟨m1, c1⟩
    exact Poly4S.eval_addAux x u v w m1 c1 r1 (Poly4S.add r1) ih q

theorem Poly4S.eval_scale {R : Type u} [CRing R] (x u v w : R) (k : Int) (p : Poly4S) :
    Poly4S.eval x u v w (Poly4S.scale k p) = CRing.intCast k * Poly4S.eval x u v w p := by
  simp only [Poly4S.scale]
  split
  · rename_i hk0
    have hk : k = 0 := beq_iff_eq.mp hk0
    subst hk; simp [Poly4S.eval]
  · induction p with
    | nil => simp [Poly4S.eval]
    | cons hd tl ih =>
      rcases hd with ⟨⟨dx, du, dv, dw⟩, c⟩
      simp only [List.map, Poly4S.eval, ih, CRing.intCast_mul, CRing.left_distrib, CRing.mul_assoc]

private theorem mul_pair_reassocS {R : Type u} [CRing R] (a1 a2 b1 b2 : R) :
    (a1 * a2) * (b1 * b2) = (a1 * b1) * (a2 * b2) := by
  rw [CRing.mul_assoc, ← CRing.mul_assoc a2 b1 b2, CRing.mul_comm a2 b1,
      CRing.mul_assoc b1 a2 b2, ← CRing.mul_assoc]

theorem Poly4S.eval_mulTerm {R : Type u} [CRing R] (x u v w : R) (m : Mon4S) (c : Int) (p : Poly4S) :
    Poly4S.eval x u v w (Poly4S.mulTerm m c p) =
      CRing.intCast c * (CRing.pow x m.1 * (CRing.pow u m.2.1 *
        (CRing.pow v m.2.2.1 * CRing.pow w m.2.2.2))) * Poly4S.eval x u v w p := by
  simp only [Poly4S.mulTerm]
  split
  · rename_i hc0
    have hc : c = 0 := beq_iff_eq.mp hc0
    subst hc; simp [Poly4S.eval]
  · induction p with
    | nil => simp [Poly4S.eval]
    | cons hd tl ih =>
      rcases hd with ⟨⟨dx, du, dv, dw⟩, c'⟩
      simp only [List.map, Poly4S.eval, ih, CRing.intCast_mul, CRing.pow_add, CRing.left_distrib]
      congr 1
      let C1 : R := CRing.intCast c; let C2 : R := CRing.intCast c'
      let X1 := CRing.pow x m.1; let X2 := CRing.pow x dx
      let U1 := CRing.pow u m.2.1; let U2 := CRing.pow u du
      let V1 := CRing.pow v m.2.2.1; let V2 := CRing.pow v dv
      let W1 := CRing.pow w m.2.2.2; let W2 := CRing.pow w dw
      change (C1 * C2) * ((X1 * X2) * ((U1 * U2) * ((V1 * V2) * (W1 * W2)))) =
        C1 * (X1 * (U1 * (V1 * W1))) * (C2 * (X2 * (U2 * (V2 * W2))))
      rw [mul_pair_reassocS V1 V2 W1 W2,
          mul_pair_reassocS U1 U2 (V1 * W1) (V2 * W2),
          mul_pair_reassocS X1 X2 (U1 * (V1 * W1)) (U2 * (V2 * W2)),
          mul_pair_reassocS C1 C2 (X1 * (U1 * (V1 * W1))) (X2 * (U2 * (V2 * W2)))]

theorem Poly4S.eval_mul {R : Type u} [CRing R] (x u v w : R) (p q : Poly4S) :
    Poly4S.eval x u v w (Poly4S.mul p q) = Poly4S.eval x u v w p * Poly4S.eval x u v w q := by
  induction p with
  | nil => simp [Poly4S.mul, Poly4S.eval]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [Poly4S.mul, Poly4S.eval_add, Poly4S.eval_mulTerm, ih, Poly4S.eval, CRing.right_distrib]

theorem Poly4S.eval_pow {R : Type u} [CRing R] (x u v w : R) (p : Poly4S) (n : Nat) :
    Poly4S.eval x u v w (Poly4S.pow p n) = CRing.pow (Poly4S.eval x u v w p) n := by
  induction n with
  | zero => simp [Poly4S.pow, Poly4S.eval]
  | succ k ih => simp only [Poly4S.pow, Poly4S.eval_mul, ih, CRing.pow]

def evalTrivarPoly4S (pu pv pw : Poly4S) : List (Nat × Nat × Nat × Int) → Poly4S
  | [] => []
  | (a, b, c, k) :: rest =>
    Poly4S.add (Poly4S.scale k (Poly4S.mul (Poly4S.pow pu a) (Poly4S.mul (Poly4S.pow pv b) (Poly4S.pow pw c))))
      (evalTrivarPoly4S pu pv pw rest)

def evalBivarPoly4S (pu pv : Poly4S) : List (Nat × Nat × Int) → Poly4S
  | [] => []
  | (a, b, k) :: rest =>
    Poly4S.add (Poly4S.scale k (Poly4S.mul (Poly4S.pow pu a) (Poly4S.pow pv b)))
      (evalBivarPoly4S pu pv rest)

private theorem evalTrivarPoly4S_sound {R : Type u} [CRing R] (x u v w : R)
    (pu pv pw : Poly4S) (terms : List (Nat × Nat × Nat × Int)) :
    Poly4S.eval x u v w (evalTrivarPoly4S pu pv pw terms) =
      evalTrivarS (Poly4S.eval x u v w pu) (Poly4S.eval x u v w pv) (Poly4S.eval x u v w pw)
        (terms.map fun (a, b, c, k) => (a, b, c, (1 : R) * CRing.intCast k)) := by
  induction terms with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c, k⟩
    simp only [evalTrivarPoly4S, List.map, evalTrivarS, Poly4S.eval_add, Poly4S.eval_scale,
      Poly4S.eval_mul, Poly4S.eval_pow, ih, CRing.one_mul]

private theorem evalBivarPoly4S_sound {R : Type u} [CRing R] (x u v w : R)
    (pu pv : Poly4S) (terms : List (Nat × Nat × Int)) :
    Poly4S.eval x u v w (evalBivarPoly4S pu pv terms) =
      evalBivarS (Poly4S.eval x u v w pu) (Poly4S.eval x u v w pv)
        (terms.map fun (a, b, k) => (a, b, CRing.intCast k)) := by
  induction terms with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b, k⟩
    simp only [evalBivarPoly4S, List.map, evalBivarS, Poly4S.eval_add, Poly4S.eval_scale,
      Poly4S.eval_mul, Poly4S.eval_pow, ih]

def exec4PolySAux : List Pass4SharpIntInstr →
    Poly4S × Poly4S × Poly4S × Poly4S → Poly4S × Poly4S × Poly4S × Poly4S
  | [], st => st
  | .addOut terms :: rest, (po, pu, pv, pw) =>
    exec4PolySAux rest (Poly4S.add po (evalTrivarPoly4S pu pv pw terms), pu, pv, pw)
  | .addWorkW terms :: rest, (po, pu, pv, pw) =>
    exec4PolySAux rest (po, pu, pv, Poly4S.add pw (evalBivarPoly4S pu pv terms))
  | .addWorkV c d :: rest, (po, pu, pv, pw) =>
    exec4PolySAux rest (po, pu, Poly4S.add pv (Poly4S.scale c (Poly4S.pow pu d)), pw)
  | .addInputU α :: rest, (po, pu, pv, pw) =>
    exec4PolySAux rest (po, Poly4S.add pu (Poly4S.scale α [((1, 0, 0, 0), 1)]), pv, pw)

def exec4PolyS (p : List Pass4SharpIntInstr) : Poly4S × Poly4S × Poly4S × Poly4S :=
  exec4PolySAux p ([], [((0, 1, 0, 0), 1)], [((0, 0, 1, 0), 1)], [((0, 0, 0, 1), 1)])

private theorem exec4PolySAux_sound {R : Type u} [CRing R] (x o u v w : R)
    (p : List Pass4SharpIntInstr) (po pu pv pw : Poly4S) :
    Pass4SharpProg.exec x (Pass4SharpIntProg.scaleOut (1 : R) p)
      (o + Poly4S.eval x u v w po, Poly4S.eval x u v w pu, Poly4S.eval x u v w pv, Poly4S.eval x u v w pw) =
      let res := exec4PolySAux p (po, pu, pv, pw)
      (o + Poly4S.eval x u v w res.1, Poly4S.eval x u v w res.2.1,
       Poly4S.eval x u v w res.2.2.1, Poly4S.eval x u v w res.2.2.2) := by
  induction p generalizing po pu pv pw with
  | nil => rfl
  | cons instr rest ih =>
    cases instr with
    | addOut terms =>
      simp only [Pass4SharpIntProg.scaleOut, List.map, Pass4SharpIntInstr.scaleOut, Pass4SharpProg.exec,
        Pass4SharpInstr.exec, exec4PolySAux]
      have h1 : o + Poly4S.eval x u v w po +
          evalTrivarS (Poly4S.eval x u v w pu) (Poly4S.eval x u v w pv) (Poly4S.eval x u v w pw)
            (terms.map fun (a, b, c, k) => (a, b, c, (1 : R) * CRing.intCast k)) =
          o + Poly4S.eval x u v w (Poly4S.add po (evalTrivarPoly4S pu pv pw terms)) := by
        rw [Poly4S.eval_add, evalTrivarPoly4S_sound, CRing.add_assoc]
      rw [h1]
      exact ih (Poly4S.add po (evalTrivarPoly4S pu pv pw terms)) pu pv pw
    | addWorkW terms =>
      simp only [Pass4SharpIntProg.scaleOut, List.map, Pass4SharpIntInstr.scaleOut, Pass4SharpProg.exec,
        Pass4SharpInstr.exec, exec4PolySAux]
      have h1 : Poly4S.eval x u v w pw +
          evalBivarS (Poly4S.eval x u v w pu) (Poly4S.eval x u v w pv)
            (terms.map fun (a, b, k) => (a, b, CRing.intCast k)) =
          Poly4S.eval x u v w (Poly4S.add pw (evalBivarPoly4S pu pv terms)) := by
        rw [Poly4S.eval_add, evalBivarPoly4S_sound]
      rw [h1]
      exact ih po pu pv (Poly4S.add pw (evalBivarPoly4S pu pv terms))
    | addWorkV c d =>
      simp only [Pass4SharpIntProg.scaleOut, List.map, Pass4SharpIntInstr.scaleOut, Pass4SharpProg.exec,
        Pass4SharpInstr.exec, exec4PolySAux]
      have h1 : Poly4S.eval x u v w pv + CRing.intCast c * CRing.pow (Poly4S.eval x u v w pu) d =
          Poly4S.eval x u v w (Poly4S.add pv (Poly4S.scale c (Poly4S.pow pu d))) := by
        rw [Poly4S.eval_add, Poly4S.eval_scale, Poly4S.eval_pow]
      rw [h1]
      exact ih po pu (Poly4S.add pv (Poly4S.scale c (Poly4S.pow pu d))) pw
    | addInputU α =>
      simp only [Pass4SharpIntProg.scaleOut, List.map, Pass4SharpIntInstr.scaleOut, Pass4SharpProg.exec,
        Pass4SharpInstr.exec, exec4PolySAux]
      have hx : Poly4S.eval x u v w (Poly4S.scale α [((1, 0, 0, 0), 1)]) = CRing.intCast α * x := by
        simp [Poly4S.eval_scale, Poly4S.eval, CRing.one_mul]
      have h1 : Poly4S.eval x u v w pu + CRing.intCast α * x =
          Poly4S.eval x u v w (Poly4S.add pu (Poly4S.scale α [((1, 0, 0, 0), 1)])) := by
        rw [Poly4S.eval_add, hx]
      rw [h1]
      exact ih po (Poly4S.add pu (Poly4S.scale α [((1, 0, 0, 0), 1)])) pv pw

theorem exec4PolyS_certifies_monic {R : Type u} [CRing R]
    (p : List Pass4SharpIntInstr) (N : Nat) (D : Int)
    (hcert : exec4PolyS p =
      ([((N, 0, 0, 0), D)], [((0, 1, 0, 0), 1)], [((0, 0, 1, 0), 1)], [((0, 0, 0, 1), 1)]))
    (invD : R) (hinv : invD * CRing.intCast D = 1) (x o u v w : R) :
    Pass4SharpProg.exec x (Pass4SharpIntProg.scaleOut invD p) (o, u, v, w) =
      (o + CRing.pow x N, u, v, w) := by
  have h1 := exec4PolySAux_sound (R := R) x o u v w p
    [] [((0, 1, 0, 0), 1)] [((0, 0, 1, 0), 1)] [((0, 0, 0, 1), 1)]
  have he0 : Poly4S.eval x u v w [] = (0 : R) := rfl
  have heu : Poly4S.eval x u v w [((0, 1, 0, 0), 1)] = u := by
    simp [Poly4S.eval, CRing.pow, CRing.one_mul]
  have hev : Poly4S.eval x u v w [((0, 0, 1, 0), 1)] = v := by
    simp [Poly4S.eval, CRing.pow, CRing.one_mul]
  have hew : Poly4S.eval x u v w [((0, 0, 0, 1), 1)] = w := by
    simp [Poly4S.eval, CRing.pow, CRing.one_mul]
  have heN : Poly4S.eval x u v w [((N, 0, 0, 0), D)] = CRing.intCast D * CRing.pow x N := by
    simp [Poly4S.eval, CRing.pow, CRing.mul_one]
  change Pass4SharpProg.exec x (Pass4SharpIntProg.scaleOut (1 : R) p)
      (o + Poly4S.eval x u v w [], Poly4S.eval x u v w [((0, 1, 0, 0), 1)],
       Poly4S.eval x u v w [((0, 0, 1, 0), 1)], Poly4S.eval x u v w [((0, 0, 0, 1), 1)]) =
      let res := exec4PolyS p
      (o + Poly4S.eval x u v w res.1, Poly4S.eval x u v w res.2.1,
       Poly4S.eval x u v w res.2.2.1, Poly4S.eval x u v w res.2.2.2) at h1
  rw [hcert] at h1
  dsimp only at h1
  rw [he0, heu, hev, hew, heN, CRing.add_zero] at h1
  have hscale := Pass4SharpIntProg.exec_scaleOut invD x o o u v w p
  have hrest : (Pass4SharpProg.exec x (Pass4SharpIntProg.scaleOut invD p) (o, u, v, w)).2 = (u, v, w) := by
    rw [hscale.1, h1]
  have hout : (Pass4SharpProg.exec x (Pass4SharpIntProg.scaleOut invD p) (o, u, v, w)).1 = o + CRing.pow x N := by
    have hres1 : (Pass4SharpProg.exec x (Pass4SharpIntProg.scaleOut (1 : R) p) (o, u, v, w)).1 =
        o + CRing.intCast D * CRing.pow x N := congrArg Prod.fst h1
    have h2 := hscale.2 (CRing.intCast D * CRing.pow x N) hres1
    rw [h2, ← CRing.mul_assoc, hinv, CRing.one_mul]
  rcases hpair : Pass4SharpProg.exec x (Pass4SharpIntProg.scaleOut invD p) (o, u, v, w) with ⟨o', u', v', w'⟩
  rw [hpair] at hout hrest
  dsimp only at hout hrest
  rw [hout]
  cases hrest
  rfl

/-! ## 3. Theorem `T12a`: Explicit Pure-Integer 4-Call Program `prog4_r4_x7` (`D = 486 = 2 * 3^5`, `char ≠ 2, 3`) -/

def prog4_r4_x7 : List Pass4SharpIntInstr :=
  [ .addOut [(7, 0, 0, 4229), (5, 1, 0, -14805), (3, 2, 0, 18690),
             (1, 3, 0, -7560), (4, 0, 1, 35), (1, 0, 2, -70)],
    .addWorkW [(1, 1, 15), (3, 0, -10)],
    .addWorkV (-1) 2,
    .addInputU 1,
    .addWorkV 1 2,
    .addWorkW [(1, 1, -15), (3, 0, 10)],
    .addOut [(7, 0, 0, 89013), (5, 1, 0, 177975), (3, 2, 0, 69930),
             (1, 3, 0, 22680), (4, 0, 1, -5145), (2, 1, 1, -5040), (1, 0, 2, 210)],
    .addWorkW [(1, 1, -21), (3, 0, -28)],
    .addWorkV 2 2,
    .addInputU 1,
    .addWorkV (-2) 2,
    .addWorkW [(1, 1, 21), (3, 0, 28)],
    .addOut [(7, 0, 0, -89013), (5, 1, 0, -177975), (3, 2, 0, -69930),
             (1, 3, 0, -22680), (4, 0, 1, 5145), (2, 1, 1, 5040), (1, 0, 2, -210)],
    .addWorkW [(1, 1, 15), (3, 0, -10)],
    .addWorkV (-1) 2,
    .addInputU 1,
    .addWorkV 1 2,
    .addWorkW [(1, 1, -15), (3, 0, 10)],
    .addOut [(7, 0, 0, -4229), (5, 1, 0, 14805), (3, 2, 0, -18690),
             (1, 3, 0, 7560), (4, 0, 1, -35), (1, 0, 2, 70)],
    .addWorkW [(1, 1, 3)],
    .addInputU (-3),
    .addWorkW [(1, 1, -3)]
  ]

theorem prog4_r4_x7_cert :
    exec4PolyS prog4_r4_x7 =
      ([((7, 0, 0, 0), 486)], [((0, 1, 0, 0), 1)], [((0, 0, 1, 0), 1)], [((0, 0, 0, 1), 1)]) := by
  rfl

/--
**Theorem `T12a` (Sharpening Vinciguerra Theorem 2.3 at `r = 4` to `char ≠ 2, 3`, valid over `𝔽_5` & `𝔽_7`):**
-/
theorem four_reg_4call_x7_char_ne_2_3 {R : Type u} [CRing R]
    (inv486 : R) (hinv : inv486 * CRing.intCast 486 = 1) :
    Pass4SharpProg.accesses (Pass4SharpIntProg.scaleOut inv486 prog4_r4_x7) = 4 ∧
    ∀ x o u v w : R,
      Pass4SharpProg.exec x (Pass4SharpIntProg.scaleOut inv486 prog4_r4_x7) (o, u, v, w) =
        (o + CRing.pow x 7, u, v, w) :=
  ⟨by rw [Pass4SharpIntProg.scaleOut_accesses]; rfl,
   exec4PolyS_certifies_monic prog4_r4_x7 7 486 prog4_r4_x7_cert inv486 hinv⟩

/-! ## 4. Theorem `T12b`: Universal Weighted-Homogeneous `r`-Register Simplex-Centroid Barrier -/

def wPart : List Nat → Nat → Nat
  | [], _ => 1
  | d :: rest, D =>
    if d = 0 then 0
    else sumNat (D / d + 1) (fun l => wPart rest (D - l * d))

def wPartTarget (ds : List Nat) (D : Nat) : Nat :=
  sumNat (D + 1) (fun k => wPart ds k)

def wCoordSum : List Nat → Nat → Nat
  | [], _ => 0
  | d :: rest, D =>
    if d = 0 then 0
    else sumNat (D / d + 1) (fun l => l * d * wPart rest (D - l * d) + wCoordSum rest (D - l * d))

def wSlackSum : List Nat → Nat → Nat
  | [], D => D
  | d :: rest, D =>
    if d = 0 then 0
    else sumNat (D / d + 1) (fun l => wSlackSum rest (D - l * d))

private theorem sumNat_add_fn (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumNat, ih]; omega

private theorem sumNat_mul_left_fn (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih => simp only [sumNat, ih, Nat.mul_add]

private theorem sumNat_le_sumNat {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumNat]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h m (Nat.lt_succ_self m))

private theorem sumNat_rev_eq (n : Nat) (f : Nat → Nat) :
    sumNat (n + 1) (fun i => f (n - i)) = sumNat (n + 1) f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hstep : ∀ k (g : Nat → Nat), sumNat (k + 1) g = g 0 + sumNat k (fun i => g (i + 1)) := by
      intro k
      induction k with
      | zero => intro g; simp [sumNat]
      | succ k' ihk => intro g; rw [sumNat, ihk g, sumNat, Nat.add_assoc]
    rw [hstep (m + 1) (fun i => f (m + 1 - i))]
    have hsub : m + 1 - 0 = m + 1 := by omega
    rw [hsub]
    have hcongr : sumNat (m + 1) (fun i => f (m + 1 - (i + 1))) = sumNat (m + 1) (fun i => f (m - i)) := by
      refine sumNat_congr (fun i _ => ?_)
      have : m + 1 - (i + 1) = m - i := by omega
      rw [this]
    rw [hcongr, ih, Nat.add_comm]
    rfl

private theorem sumNat_swap_fn (m n : Nat) (f : Nat → Nat → Nat) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
      sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    symm
    have hz : ∀ k, sumNat k (fun _ => 0) = 0 := by
      intro k; induction k with | zero => rfl | succ t iht => exact iht
    exact hz n
  | succ m' ih =>
    rw [sumNat, ih, ← sumNat_add_fn]
    rfl

private theorem nat_lt_mul_div_succ (A d : Nat) (hd : 0 < d) : A < (A / d + 1) * d := by
  have hdm := Nat.div_add_mod A d
  have hml := Nat.mod_lt A hd
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (A / d) d]
  omega

private theorem wCoordSum_add_wSlackSum (ds : List Nat) :
    ∀ D : Nat, wCoordSum ds D + wSlackSum ds D = D * wPart ds D := by
  induction ds with
  | nil => intro D; simp [wCoordSum, wSlackSum, wPart]
  | cons d rest ih =>
    intro D
    by_cases hd : d = 0
    · subst hd; simp [wCoordSum, wSlackSum, wPart]
    · simp only [wCoordSum, wSlackSum, wPart, hd, ↓reduceIte]
      rw [← sumNat_add_fn, ← sumNat_mul_left_fn]
      refine sumNat_congr (fun l hl => ?_)
      have hld : l * d ≤ D := by
        calc l * d ≤ (D / d) * d := Nat.mul_le_mul_right d (by omega)
          _ = d * (D / d) := Nat.mul_comm _ _
          _ ≤ D := Nat.mul_div_le D d
      have hrec := ih (D - l * d)
      calc
        l * d * wPart rest (D - l * d) + wCoordSum rest (D - l * d) + wSlackSum rest (D - l * d)
            = l * d * wPart rest (D - l * d) + (wCoordSum rest (D - l * d) + wSlackSum rest (D - l * d)) :=
              Nat.add_assoc _ _ _
        _   = l * d * wPart rest (D - l * d) + (D - l * d) * wPart rest (D - l * d) := by rw [hrec]
        _   = (l * d + (D - l * d)) * wPart rest (D - l * d) := (Nat.add_mul _ _ _).symm
        _   = D * wPart rest (D - l * d) := by rw [Nat.add_sub_of_le hld]

theorem wPartTarget_eq_slack_add_part (ds : List Nat) :
    ∀ D : Nat, wPartTarget ds D = wSlackSum ds D + wPart ds D := by
  induction ds with
  | nil =>
    intro D
    unfold wPartTarget wSlackSum wPart
    have h1 : sumNat (D + 1) (fun _ => 1) = D + 1 := by
      induction D with | zero => rfl | succ k ih => rw [sumNat, ih]
    exact h1
  | cons d rest ih =>
    intro D
    by_cases hd : d = 0
    · subst hd
      unfold wPartTarget wSlackSum wPart
      simp only [↓reduceIte]
      have hz : sumNat (D + 1) (fun _ => 0) = 0 := by
        induction D with | zero => rfl | succ k ih0 => rw [sumNat, ih0]
      exact hz
    · unfold wPartTarget
      have hpos : 0 < d := Nat.pos_of_ne_zero hd
      have hstep : ∀ k < D + 1,
          wPart (d :: rest) k =
            sumNat (D / d + 1) (fun l => if l * d ≤ k then wPart rest (k - l * d) else 0) := by
        intro k hk
        simp only [wPart, hd, ↓reduceIte]
        have hle : k / d ≤ D / d := Nat.div_le_div_right (by omega)
        have hext : ∀ n, k / d + 1 ≤ n →
            sumNat n (fun l => if l * d ≤ k then wPart rest (k - l * d) else 0) =
              sumNat (k / d + 1) (fun l => wPart rest (k - l * d)) := by
          intro n hn
          induction n with
          | zero => exact False.elim (Nat.not_succ_le_zero _ hn)
          | succ n' ihn =>
            by_cases hEq : n' = k / d
            · subst hEq
              rw [sumNat]
              have hcongr : sumNat (k / d) (fun l => if l * d ≤ k then wPart rest (k - l * d) else 0) =
                  sumNat (k / d) (fun l => wPart rest (k - l * d)) := by
                refine sumNat_congr (fun l hl => ?_)
                have hld : l * d ≤ k := by
                  calc l * d ≤ (k / d) * d := Nat.mul_le_mul_right d (by omega)
                    _ = d * (k / d) := Nat.mul_comm _ _
                    _ ≤ k := Nat.mul_div_le k d
                simp [hld]
              have htop : (k / d) * d ≤ k := by rw [Nat.mul_comm]; exact Nat.mul_div_le k d
              rw [hcongr, sumNat]
              simp only [htop, ↓reduceIte]
            · rw [sumNat, ihn (by omega)]
              have hgt : k < n' * d :=
                Nat.lt_of_lt_of_le (nat_lt_mul_div_succ k d hpos) (Nat.mul_le_mul_right d (by omega))
              have hnot : ¬ (n' * d ≤ k) := by omega
              simp [hnot]
        exact (hext (D / d + 1) (by omega)).symm
      rw [sumNat_congr hstep, sumNat_swap_fn]
      simp only [wSlackSum, wPart, hd, ↓reduceIte]
      rw [← sumNat_add_fn]
      refine sumNat_congr (fun l hl => ?_)
      have hld : l * d ≤ D := by
        calc l * d ≤ (D / d) * d := Nat.mul_le_mul_right d (by omega)
          _ = d * (D / d) := Nat.mul_comm _ _
          _ ≤ D := Nat.mul_div_le D d
      have hshift : ∀ a r (f : Nat → Nat),
          sumNat (a + r + 1) (fun k => if a ≤ k then f (k - a) else 0) = sumNat (r + 1) f := by
        intro a r f
        induction r with
        | zero =>
          simp only [sumNat, Nat.le_refl, ↓reduceIte, Nat.sub_self]
          have hz : sumNat a (fun k => if a ≤ k then f (k - a) else 0) = 0 := by
            have hgen : ∀ m ≤ a, sumNat m (fun k => if a ≤ k then f (k - a) else 0) = 0 := by
              intro m hm
              induction m with
              | zero => rfl
              | succ m' ihm =>
                rw [sumNat, ihm (by omega)]
                have hnot : ¬ (a ≤ m') := by omega
                simp [hnot]
            exact hgen a (Nat.le_refl _)
          rw [hz, Nat.zero_add]
        | succ r' ihr =>
          have h1 : a + (r' + 1) + 1 = (a + r' + 1) + 1 := by omega
          rw [h1, sumNat, ihr]
          have hle2 : a ≤ a + r' + 1 := by omega
          have hsub2 : a + r' + 1 - a = r' + 1 := by omega
          simp only [hle2, ↓reduceIte, hsub2]
          rfl
      have hD_eq : l * d + (D - l * d) + 1 = D + 1 := by omega
      rw [← hD_eq, hshift (l * d) (D - l * d) (wPart rest)]
      exact ih (D - l * d)

private theorem sum_coord_le_slack_1d (d B : Nat) (_hd : 0 < d) :
    sumNat (B / d + 1) (fun l => l * d) ≤ sumNat (B / d + 1) (fun l => B - l * d) := by
  let q := B / d
  have hqd : q * d ≤ B := by
    change (B / d) * d ≤ B
    rw [Nat.mul_comm]; exact Nat.mul_div_le B d
  have hrev1 := sumNat_rev_eq q (fun l => l * d)
  have hrev2 := sumNat_rev_eq q (fun l => B - l * d)
  have h2le :
      sumNat (q + 1) (fun l => l * d + (q - l) * d) ≤
        sumNat (q + 1) (fun l => (B - l * d) + (B - (q - l) * d)) := by
    refine sumNat_le_sumNat (fun l hl => ?_)
    have hlq : l ≤ q := by omega
    have hsum1 : l * d + (q - l) * d = q * d := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hlq]
    have hld1 : l * d ≤ B := Nat.le_trans (Nat.mul_le_mul_right d hlq) hqd
    have hld2 : (q - l) * d ≤ B := Nat.le_trans (Nat.mul_le_mul_right d (Nat.sub_le q l)) hqd
    omega
  rw [sumNat_add_fn, hrev1, sumNat_add_fn, hrev2] at h2le
  change sumNat (q + 1) (fun l => l * d) ≤ sumNat (q + 1) (fun l => B - l * d)
  omega

private theorem first_coord_le_slack (d : Nat) (hd : 0 < d) (rest : List Nat)
    (hrest : ∀ x ∈ rest, 0 < x) :
    ∀ D : Nat,
      sumNat (D / d + 1) (fun l => l * d * wPart rest (D - l * d)) ≤
        sumNat (D / d + 1) (fun l => wSlackSum rest (D - l * d)) := by
  induction rest with
  | nil =>
    intro D
    simp only [wPart, Nat.mul_one, wSlackSum]
    exact sum_coord_le_slack_1d d D hd
  | cons d2 tl ih =>
    intro D
    have hd2 : 0 < d2 := hrest d2 (by simp)
    have hd2ne : d2 ≠ 0 := by omega
    have htl : ∀ x ∈ tl, 0 < x := fun x hx => hrest x (by simp [hx])
    have hL :
        sumNat (D / d + 1) (fun l => l * d * wPart (d2 :: tl) (D - l * d)) =
          sumNat (D / d2 + 1) (fun j =>
            sumNat ((D - j * d2) / d + 1) (fun l => l * d * wPart tl (D - j * d2 - l * d))) := by
      have h1 : ∀ l < D / d + 1,
          l * d * wPart (d2 :: tl) (D - l * d) =
            sumNat (D / d2 + 1) (fun j =>
              if l * d + j * d2 ≤ D then l * d * wPart tl (D - l * d - j * d2) else 0) := by
        intro l hl
        have hld : l * d ≤ D := by
          calc l * d ≤ (D / d) * d := Nat.mul_le_mul_right d (by omega)
            _ = d * (D / d) := Nat.mul_comm _ _
            _ ≤ D := Nat.mul_div_le D d
        simp only [wPart, hd2ne, ↓reduceIte, ← sumNat_mul_left_fn]
        have hext : ∀ n, (D - l * d) / d2 + 1 ≤ n →
            sumNat n (fun j => if l * d + j * d2 ≤ D then l * d * wPart tl (D - l * d - j * d2) else 0) =
              sumNat ((D - l * d) / d2 + 1) (fun j => l * d * wPart tl (D - l * d - j * d2)) := by
          intro n hn
          induction n with
          | zero => exact False.elim (Nat.not_succ_le_zero _ hn)
          | succ n' ihn =>
            by_cases hEq : n' = (D - l * d) / d2
            · subst hEq
              rw [sumNat]
              have hc : sumNat ((D - l * d) / d2) (fun j =>
                  if l * d + j * d2 ≤ D then l * d * wPart tl (D - l * d - j * d2) else 0) =
                  sumNat ((D - l * d) / d2) (fun j => l * d * wPart tl (D - l * d - j * d2)) := by
                refine sumNat_congr (fun j hj => ?_)
                have hjd : j * d2 ≤ D - l * d := by
                  calc j * d2 ≤ ((D - l * d) / d2) * d2 := Nat.mul_le_mul_right d2 (by omega)
                    _ = d2 * ((D - l * d) / d2) := Nat.mul_comm _ _
                    _ ≤ D - l * d := Nat.mul_div_le (D - l * d) d2
                have hcond : l * d + j * d2 ≤ D := by omega
                simp [hcond]
              have htop : l * d + ((D - l * d) / d2) * d2 ≤ D := by
                have : ((D - l * d) / d2) * d2 ≤ D - l * d := by
                  rw [Nat.mul_comm]; exact Nat.mul_div_le (D - l * d) d2
                omega
              rw [hc, sumNat]
              simp only [htop, ↓reduceIte]
            · rw [sumNat, ihn (by omega)]
              have hgt : D - l * d < n' * d2 :=
                Nat.lt_of_lt_of_le (nat_lt_mul_div_succ (D - l * d) d2 hd2)
                  (Nat.mul_le_mul_right d2 (by omega))
              have hnot : ¬ (l * d + n' * d2 ≤ D) := by omega
              simp [hnot]
        have hle_div : (D - l * d) / d2 ≤ D / d2 := Nat.div_le_div_right (Nat.sub_le D (l * d))
        exact (hext (D / d2 + 1) (by omega)).symm
      rw [sumNat_congr h1, sumNat_swap_fn]
      refine sumNat_congr (fun j hj => ?_)
      have hjd : j * d2 ≤ D := by
        calc j * d2 ≤ (D / d2) * d2 := Nat.mul_le_mul_right d2 (by omega)
          _ = d2 * (D / d2) := Nat.mul_comm _ _
          _ ≤ D := Nat.mul_div_le D d2
      have hext2 : ∀ n, (D - j * d2) / d + 1 ≤ n →
          sumNat n (fun l => if l * d + j * d2 ≤ D then l * d * wPart tl (D - l * d - j * d2) else 0) =
            sumNat ((D - j * d2) / d + 1) (fun l => l * d * wPart tl (D - j * d2 - l * d)) := by
        intro n hn
        induction n with
        | zero => exact False.elim (Nat.not_succ_le_zero _ hn)
        | succ n' ihn =>
          by_cases hEq : n' = (D - j * d2) / d
          · subst hEq
            rw [sumNat]
            have hc : sumNat ((D - j * d2) / d) (fun l =>
                if l * d + j * d2 ≤ D then l * d * wPart tl (D - l * d - j * d2) else 0) =
                sumNat ((D - j * d2) / d) (fun l => l * d * wPart tl (D - j * d2 - l * d)) := by
              refine sumNat_congr (fun l hl => ?_)
              have hld : l * d ≤ D - j * d2 := by
                calc l * d ≤ ((D - j * d2) / d) * d := Nat.mul_le_mul_right d (by omega)
                  _ = d * ((D - j * d2) / d) := Nat.mul_comm _ _
                  _ ≤ D - j * d2 := Nat.mul_div_le (D - j * d2) d
              have hcond : l * d + j * d2 ≤ D := by omega
              have hsub : D - l * d - j * d2 = D - j * d2 - l * d := by omega
              simp only [hcond, ↓reduceIte, hsub]
            have hld_top : ((D - j * d2) / d) * d ≤ D - j * d2 := by
              rw [Nat.mul_comm]; exact Nat.mul_div_le (D - j * d2) d
            have hcond_top : ((D - j * d2) / d) * d + j * d2 ≤ D := by omega
            have hsub_top : D - ((D - j * d2) / d) * d - j * d2 = D - j * d2 - ((D - j * d2) / d) * d := by omega
            rw [hc, sumNat]
            simp only [hcond_top, ↓reduceIte, hsub_top]
          · rw [sumNat, ihn (by omega)]
            have hgt : D - j * d2 < n' * d :=
              Nat.lt_of_lt_of_le (nat_lt_mul_div_succ (D - j * d2) d hd)
                (Nat.mul_le_mul_right d (by omega))
            have hnot : ¬ (n' * d + j * d2 ≤ D) := by omega
            simp [hnot]
      have hle_div2 : (D - j * d2) / d ≤ D / d := Nat.div_le_div_right (Nat.sub_le D (j * d2))
      exact hext2 (D / d + 1) (by omega)
    have hR :
        sumNat (D / d + 1) (fun l => wSlackSum (d2 :: tl) (D - l * d)) =
          sumNat (D / d2 + 1) (fun j =>
            sumNat ((D - j * d2) / d + 1) (fun l => wSlackSum tl (D - j * d2 - l * d))) := by
      have h1 : ∀ l < D / d + 1,
          wSlackSum (d2 :: tl) (D - l * d) =
            sumNat (D / d2 + 1) (fun j =>
              if l * d + j * d2 ≤ D then wSlackSum tl (D - l * d - j * d2) else 0) := by
        intro l hl
        have hld : l * d ≤ D := by
          calc l * d ≤ (D / d) * d := Nat.mul_le_mul_right d (by omega)
            _ = d * (D / d) := Nat.mul_comm _ _
            _ ≤ D := Nat.mul_div_le D d
        simp only [wSlackSum, hd2ne, ↓reduceIte]
        have hext : ∀ n, (D - l * d) / d2 + 1 ≤ n →
            sumNat n (fun j => if l * d + j * d2 ≤ D then wSlackSum tl (D - l * d - j * d2) else 0) =
              sumNat ((D - l * d) / d2 + 1) (fun j => wSlackSum tl (D - l * d - j * d2)) := by
          intro n hn
          induction n with
          | zero => exact False.elim (Nat.not_succ_le_zero _ hn)
          | succ n' ihn =>
            by_cases hEq : n' = (D - l * d) / d2
            · subst hEq
              rw [sumNat]
              have hc : sumNat ((D - l * d) / d2) (fun j =>
                  if l * d + j * d2 ≤ D then wSlackSum tl (D - l * d - j * d2) else 0) =
                  sumNat ((D - l * d) / d2) (fun j => wSlackSum tl (D - l * d - j * d2)) := by
                refine sumNat_congr (fun j hj => ?_)
                have hjd : j * d2 ≤ D - l * d := by
                  calc j * d2 ≤ ((D - l * d) / d2) * d2 := Nat.mul_le_mul_right d2 (by omega)
                    _ = d2 * ((D - l * d) / d2) := Nat.mul_comm _ _
                    _ ≤ D - l * d := Nat.mul_div_le (D - l * d) d2
                have hcond : l * d + j * d2 ≤ D := by omega
                simp [hcond]
              have htop : l * d + ((D - l * d) / d2) * d2 ≤ D := by
                have : ((D - l * d) / d2) * d2 ≤ D - l * d := by
                  rw [Nat.mul_comm]; exact Nat.mul_div_le (D - l * d) d2
                omega
              rw [hc, sumNat]
              simp only [htop, ↓reduceIte]
            · rw [sumNat, ihn (by omega)]
              have hgt : D - l * d < n' * d2 :=
                Nat.lt_of_lt_of_le (nat_lt_mul_div_succ (D - l * d) d2 hd2)
                  (Nat.mul_le_mul_right d2 (by omega))
              have hnot : ¬ (l * d + n' * d2 ≤ D) := by omega
              simp [hnot]
        have hle_div : (D - l * d) / d2 ≤ D / d2 := Nat.div_le_div_right (Nat.sub_le D (l * d))
        exact (hext (D / d2 + 1) (by omega)).symm
      rw [sumNat_congr h1, sumNat_swap_fn]
      refine sumNat_congr (fun j hj => ?_)
      have hjd : j * d2 ≤ D := by
        calc j * d2 ≤ (D / d2) * d2 := Nat.mul_le_mul_right d2 (by omega)
          _ = d2 * (D / d2) := Nat.mul_comm _ _
          _ ≤ D := Nat.mul_div_le D d2
      have hext2 : ∀ n, (D - j * d2) / d + 1 ≤ n →
          sumNat n (fun l => if l * d + j * d2 ≤ D then wSlackSum tl (D - l * d - j * d2) else 0) =
            sumNat ((D - j * d2) / d + 1) (fun l => wSlackSum tl (D - j * d2 - l * d)) := by
        intro n hn
        induction n with
        | zero => exact False.elim (Nat.not_succ_le_zero _ hn)
        | succ n' ihn =>
          by_cases hEq : n' = (D - j * d2) / d
          · subst hEq
            rw [sumNat]
            have hc : sumNat ((D - j * d2) / d) (fun l =>
                if l * d + j * d2 ≤ D then wSlackSum tl (D - l * d - j * d2) else 0) =
                sumNat ((D - j * d2) / d) (fun l => wSlackSum tl (D - j * d2 - l * d)) := by
              refine sumNat_congr (fun l hl => ?_)
              have hld : l * d ≤ D - j * d2 := by
                calc l * d ≤ ((D - j * d2) / d) * d := Nat.mul_le_mul_right d (by omega)
                  _ = d * ((D - j * d2) / d) := Nat.mul_comm _ _
                  _ ≤ D - j * d2 := Nat.mul_div_le (D - j * d2) d
              have hcond : l * d + j * d2 ≤ D := by omega
              have hsub : D - l * d - j * d2 = D - j * d2 - l * d := by omega
              simp only [hcond, ↓reduceIte, hsub]
            have hld_top : ((D - j * d2) / d) * d ≤ D - j * d2 := by
              rw [Nat.mul_comm]; exact Nat.mul_div_le (D - j * d2) d
            have hcond_top : ((D - j * d2) / d) * d + j * d2 ≤ D := by omega
            have hsub_top : D - ((D - j * d2) / d) * d - j * d2 = D - j * d2 - ((D - j * d2) / d) * d := by omega
            rw [hc, sumNat]
            simp only [hcond_top, ↓reduceIte, hsub_top]
          · rw [sumNat, ihn (by omega)]
            have hgt : D - j * d2 < n' * d :=
              Nat.lt_of_lt_of_le (nat_lt_mul_div_succ (D - j * d2) d hd)
                (Nat.mul_le_mul_right d (by omega))
            have hnot : ¬ (n' * d + j * d2 ≤ D) := by omega
            simp [hnot]
      have hle_div2 : (D - j * d2) / d ≤ D / d := Nat.div_le_div_right (Nat.sub_le D (j * d2))
      exact hext2 (D / d + 1) (by omega)
    rw [hL, hR]
    exact sumNat_le_sumNat (fun j _ => ih htl (D - j * d2))

theorem wCoordSum_le_len_mul_wSlackSum (ds : List Nat) (hpos : ∀ x ∈ ds, 0 < x) :
    ∀ D : Nat, wCoordSum ds D ≤ ds.length * wSlackSum ds D := by
  induction ds with
  | nil => intro D; simp [wCoordSum, wSlackSum]
  | cons d rest ih =>
    intro D
    have hd : 0 < d := hpos d (by simp)
    have hdne : d ≠ 0 := by omega
    have hrest : ∀ x ∈ rest, 0 < x := fun x hx => hpos x (by simp [hx])
    simp only [wCoordSum, wSlackSum, List.length_cons, hdne, ↓reduceIte]
    rw [sumNat_add_fn]
    have h1 := first_coord_le_slack d hd rest hrest D
    have h2 : sumNat (D / d + 1) (fun l => wCoordSum rest (D - l * d)) ≤
        rest.length * sumNat (D / d + 1) (fun l => wSlackSum rest (D - l * d)) := by
      rw [← sumNat_mul_left_fn]
      exact sumNat_le_sumNat (fun l _ => ih hrest (D - l * d))
    have hadd : (rest.length + 1) * sumNat (D / d + 1) (fun l => wSlackSum rest (D - l * d)) =
        sumNat (D / d + 1) (fun l => wSlackSum rest (D - l * d)) +
          rest.length * sumNat (D / d + 1) (fun l => wSlackSum rest (D - l * d)) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hadd]
    exact Nat.add_le_add h1 h2

theorem wPart_pos (ds : List Nat) (hpos : ∀ x ∈ ds, 0 < x) : ∀ D : Nat, 0 < wPart ds D := by
  induction ds with
  | nil => intro _; simp [wPart]
  | cons d rest ih =>
    intro D
    have hd : 0 < d := hpos d (by simp)
    have hdne : d ≠ 0 := by omega
    have hrest : ∀ x ∈ rest, 0 < x := fun x hx => hpos x (by simp [hx])
    simp only [wPart, hdne, ↓reduceIte]
    have h0 : 0 < wPart rest (D - 0 * d) := ih hrest (D - 0 * d)
    have hle : ∀ n, 0 < n → wPart rest (D - 0 * d) ≤ sumNat n (fun l => wPart rest (D - l * d)) := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ihm =>
        cases m with
        | zero => simp [sumNat]
        | succ m' => have hrec := ihm (by omega); rw [sumNat]; omega
    exact Nat.lt_of_lt_of_le h0 (hle (D / d + 1) (Nat.zero_lt_succ _))

theorem weighted_partition_centroid_bound (ds : List Nat) (hpos : ∀ x ∈ ds, 0 < x) (D : Nat) :
    (D + ds.length + 1) * wPart ds D ≤ (ds.length + 1) * wPartTarget ds D := by
  have hcs := wCoordSum_add_wSlackSum ds D
  have hle := wCoordSum_le_len_mul_wSlackSum ds hpos D
  have hpt := wPartTarget_eq_slack_add_part ds D
  have h1 : D * wPart ds D ≤ (ds.length + 1) * wSlackSum ds D := by
    rw [← hcs, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right hle _
  rw [hpt, Nat.mul_add]
  have h2 : (D + ds.length + 1) * wPart ds D = D * wPart ds D + (ds.length + 1) * wPart ds D := by
    rw [Nat.add_assoc, Nat.add_mul]
  rw [h2]
  exact Nat.add_le_add_right h1 _

theorem weighted_dimension_degree_ceiling (ds : List Nat) (hpos : ∀ x ∈ ds, 0 < x)
    (t D : Nat) (ht : 1 ≤ t) (hdim : wPartTarget ds D ≤ t * wPart ds D) :
    D ≤ (ds.length + 1) * (t - 1) := by
  have hcb := weighted_partition_centroid_bound ds hpos D
  have hposP : 0 < wPart ds D := wPart_pos ds hpos D
  have hmul : (D + ds.length + 1) * wPart ds D ≤ ((ds.length + 1) * t) * wPart ds D := by
    calc
      (D + ds.length + 1) * wPart ds D
          ≤ (ds.length + 1) * wPartTarget ds D := hcb
      _   ≤ (ds.length + 1) * (t * wPart ds D) := Nat.mul_le_mul_left _ hdim
      _   = ((ds.length + 1) * t) * wPart ds D := (Nat.mul_assoc _ _ _).symm
  have hlin : D + ds.length + 1 ≤ (ds.length + 1) * t :=
    Nat.le_of_mul_le_mul_right hmul hposP
  have hrewrite : (ds.length + 1) * t = (ds.length + 1) * (t - 1) + (ds.length + 1) := by
    have ht1 : t = (t - 1) + 1 := by omega
    conv => lhs; rw [ht1, Nat.mul_add, Nat.mul_one]
  omega

private theorem r4_cube_sep_all_ge_13 (t : Nat) (ht : 13 ≤ t) :
    (3 * t - 3) ^ 5 < t ^ 7 := by
  by_cases h16 : 16 ≤ t
  · have hlt1 : 3 * t - 3 < 3 * t := by omega
    have hpow1 : (3 * t - 3) ^ 5 < (3 * t) ^ 5 := Nat.pow_lt_pow_left hlt1 (by decide)
    have h3t : (3 * t) ^ 5 = 243 * t ^ 5 := Nat.mul_pow 3 t 5
    have h243 : 243 < t * t := by
      have : 16 * 16 ≤ t * t := Nat.mul_le_mul h16 h16
      omega
    have ht5_pos : 0 < t ^ 5 := Nat.pow_pos (by omega)
    have hmul : 243 * t ^ 5 < (t * t) * t ^ 5 := Nat.mul_lt_mul_of_pos_right h243 ht5_pos
    have ht7 : (t * t) * t ^ 5 = t ^ 7 := by
      have : t * t = t ^ 2 := by simp [Nat.pow_succ, Nat.pow_zero]
      rw [this, ← Nat.pow_add]
    omega
  · have hcases : t = 13 ∨ t = 14 ∨ t = 15 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide

/--
**Theorem `T12b` (Universal Simplex-Centroid Barrier & `r = 4` Finite-Window Localization `t ≤ 12`):**
-/
theorem r4_weighted_dimension_barrier :
    4 ^ 7 < 7 ^ 5 ∧
    ∀ (d1 d2 t D : Nat), 0 < d1 → 0 < d2 → 13 ≤ t →
      wPartTarget [d1, d2] D ≤ t * wPart [d1, d2] D →
      D ≤ 3 * t - 3 ∧ D ^ 5 < t ^ 7 := by
  refine ⟨by decide, ?_⟩
  intro d1 d2 t D hd1 hd2 ht hdim
  have hpos : ∀ x ∈ ([d1, d2] : List Nat), 0 < x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  have hD : D ≤ 3 * t - 3 := by
    have h0 := weighted_dimension_degree_ceiling [d1, d2] hpos t D (by omega) hdim
    simp only [List.length_cons, List.length_nil] at h0
    omega
  refine ⟨hD, ?_⟩
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hD 5) (r4_cube_sep_all_ge_13 t ht)

/-! ## 5. Theorem `T12c`: Complete Pure-`Nat` Trotter-Bounce Optimality for ALL `r ≥ 5, t ≥ 6` -/

private theorem trotter_deg_twice_lt (r t : Nat) (hr : 2 ≤ r) (ht : 5 ≤ t) :
    2 * ((r - 1) * t - (2 * r - 3)) < (2 * r - 1) * (t - 2) := by
  have h1 : 2 * r - 3 ≤ (r - 1) * t := by
    have : 2 * r - 3 ≤ (r - 1) * 5 := by omega
    exact Nat.le_trans this (Nat.mul_le_mul_left (r - 1) ht)
  have h2rt : 2 * r * t = r * t + r * t := by
    rw [Nat.two_mul, Nat.add_mul]
  have hrt : t ≤ r * t := Nat.le_mul_of_pos_left t (by omega)
  have h2 : (r - 1) * t = r * t - t := by
    rw [Nat.sub_mul, Nat.one_mul]
  have h3 : (2 * r - 1) * (t - 2) = 2 * r * t - 4 * r - t + 2 := by
    have : (2 * r - 1) * (t - 2) + (2 * r - 1) * 2 = (2 * r - 1) * t := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have : (2 * r - 1) * t + t = 2 * r * t := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel]
      omega
    have : 2 * r * t ≥ 4 * r + t := by
      have hge1 : 2 * r * 5 ≤ 2 * r * t := Nat.mul_le_mul_left (2 * r) ht
      have hge2 : 4 * t ≤ 2 * r * t := Nat.mul_le_mul_right t (by omega)
      omega
    omega
  omega

private theorem trotter_sep_from_ratio {r t p q r0 : Nat}
    (hr : r0 ≤ r) (hr0 : 2 ≤ r0) (ht : 5 ≤ t) (hq : 0 < q) (hpq : q ≤ p)
    (hbound : (t - 2) ^ q ≤ 2 ^ q * (2 * r0 - 1) ^ (p - q)) :
    ((r - 1) * t - (2 * r - 3)) ^ q < (2 * r - 1) ^ p := by
  have h2D : 2 * ((r - 1) * t - (2 * r - 3)) < (2 * r - 1) * (t - 2) :=
    trotter_deg_twice_lt r t (by omega) ht
  have hpow1 : (2 * ((r - 1) * t - (2 * r - 3))) ^ q < ((2 * r - 1) * (t - 2)) ^ q :=
    Nat.pow_lt_pow_left h2D (by omega)
  rw [Nat.mul_pow, Nat.mul_pow] at hpow1
  have h2r : (2 * r0 - 1) ^ (p - q) ≤ (2 * r - 1) ^ (p - q) :=
    Nat.pow_le_pow_left (by omega) (p - q)
  have hbound' : (t - 2) ^ q ≤ 2 ^ q * (2 * r - 1) ^ (p - q) :=
    Nat.le_trans hbound (Nat.mul_le_mul_left (2 ^ q) h2r)
  have hmul : (2 * r - 1) ^ q * (t - 2) ^ q ≤ (2 * r - 1) ^ q * (2 ^ q * (2 * r - 1) ^ (p - q)) :=
    Nat.mul_le_mul_left _ hbound'
  have hre : (2 * r - 1) ^ q * (2 ^ q * (2 * r - 1) ^ (p - q)) = 2 ^ q * (2 * r - 1) ^ p := by
    rw [← Nat.mul_assoc, Nat.mul_comm ((2 * r - 1) ^ q) (2 ^ q), Nat.mul_assoc,
        ← Nat.pow_add, Nat.add_sub_of_le hpq]
  have hstrict : 2 ^ q * ((r - 1) * t - (2 * r - 3)) ^ q < 2 ^ q * (2 * r - 1) ^ p :=
    Nat.lt_of_lt_of_le hpow1 (by rw [← hre]; exact hmul)
  exact Decidable.byContradiction fun hnot => by
    have hge : (2 * r - 1) ^ p ≤ ((r - 1) * t - (2 * r - 3)) ^ q := Nat.le_of_not_lt hnot
    have hmul' : 2 ^ q * (2 * r - 1) ^ p ≤ 2 ^ q * ((r - 1) * t - (2 * r - 3)) ^ q :=
      Nat.mul_le_mul_left (2 ^ q) hge
    exact Nat.not_lt.mpr hmul' hstrict

private theorem pow16_le_pow9_shift : ∀ m : Nat, 7 ≤ m → 16 ^ m ≤ 9 ^ (2 * m - 5) := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => decide
  | succ k' ih =>
    have hrec := ih (by omega)
    have hL : 16 ^ (7 + (k' + 1)) = 16 ^ (7 + k') * 16 := by
      have : 7 + (k' + 1) = (7 + k') + 1 := by omega
      rw [this, Nat.pow_succ]
    have hR : 9 ^ (2 * (7 + (k' + 1)) - 5) = 9 ^ (2 * (7 + k') - 5) * 81 := by
      have : 2 * (7 + (k' + 1)) - 5 = (2 * (7 + k') - 5) + 2 := by omega
      rw [this, Nat.pow_add]
    rw [hL, hR]
    exact Nat.mul_le_mul hrec (by decide)

private theorem nat_log2_bounds : ∀ t : Nat, 1 ≤ t → 2 ^ Nat.log2 t ≤ t ∧ t < 2 ^ (Nat.log2 t + 1) := by
  intro t ht
  exact ⟨Nat.log2_self_le (by omega), Nat.lt_log2_self⟩

/--
**Theorem `T12c` (Complete Pure-`Nat` Trotter-Bounce Optimality Classification for ALL `r ≥ 5, t ≥ 6`):**
Using pure natural-number inequalities (standard 3 Lean axioms), proves that for EVERY register count
`r ≥ 5` and EVERY access budget `t ≥ 6`, there exist positive integers `(p, q)` separating
`log_{2r - 1} 4 < p / q < log_{(r - 1) * t - (2 * r - 3)} t`:
  `0 < q ∧ 4 ^ p < t ^ q ∧ ((r - 1) * t - (2 * r - 3)) ^ q < (2 * r - 1) ^ p`.
Combined with `T3f` (`r = 3 → t = 8`) and `T6c` (`r = 4 → t = 6`), this proves that `r ∈ {3, 4}`
are the **unique** register counts where the multi-step Trotter bounce `D = (r - 1)t - (2r - 3)`
beats Vinciguerra's 4-call exponent `log_{2r - 1} 4`!
-/
theorem trotter_bounce_all_r_ge_5_optimal_at_4 (r t : Nat) (hr : 5 ≤ r) (ht : 6 ≤ t) :
    ∃ p q : Nat,
      0 < q ∧
      4 ^ p < t ^ q ∧
      ((r - 1) * t - (2 * r - 3)) ^ q < (2 * r - 1) ^ p := by
  have hrange : ∀ (p q : Nat), 0 < q → q ≤ p → 4 ^ p < t ^ q →
      (t - 2) ^ q ≤ 2 ^ q * 9 ^ (p - q) →
      ∃ p' q' : Nat, 0 < q' ∧ 4 ^ p' < t ^ q' ∧
        ((r - 1) * t - (2 * r - 3)) ^ q' < (2 * r - 1) ^ p' := by
    intro p q hq hpq h4 h9
    exact ⟨p, q, hq, h4, trotter_sep_from_ratio (r0 := 5) hr (by decide) (by omega) hq hpq h9⟩
  have hrange6 : ∀ (p q : Nat), 0 < q → q ≤ p → 4 ^ p < t ^ q →
      (4 * t - 7) ^ q < 9 ^ p →
      (t - 2) ^ q ≤ 2 ^ q * 11 ^ (p - q) →
      ∃ p' q' : Nat, 0 < q' ∧ 4 ^ p' < t ^ q' ∧
        ((r - 1) * t - (2 * r - 3)) ^ q' < (2 * r - 1) ^ p' := by
    intro p q hq hpq h4 hr5 h11
    by_cases heq5 : r = 5
    · subst heq5; exact ⟨p, q, hq, h4, hr5⟩
    · exact ⟨p, q, hq, h4, trotter_sep_from_ratio (r0 := 6) (by omega) (by decide) (by omega) hq hpq h11⟩
  by_cases h128 : 128 ≤ t
  · let m := Nat.log2 t
    have hmb := nat_log2_bounds t (by omega)
    have hm7 : 7 ≤ m := by
      have hlog128 : Nat.log2 128 = 7 := by decide
      have hmono : Nat.log2 128 ≤ Nat.log2 t := by
        -- `2^7 = 128 ≤ t < 2^(m+1)` implies `7 < m + 1`, so `7 ≤ m`!
        have hlt : 2 ^ 7 < 2 ^ (m + 1) := Nat.lt_of_le_of_lt (by decide : 2 ^ 7 ≤ 128) (Nat.lt_of_le_of_lt h128 hmb.2)
        have h7lt : 7 < m + 1 := by
          exact Decidable.byContradiction fun hnot => by
            have hle : m + 1 ≤ 7 := by omega
            have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
            omega
        omega
      omega
    refine ⟨2 * m - 1, 4, by decide, ?_, ?_⟩
    · have h4 : 4 ^ (2 * m - 1) = 2 ^ (2 * (2 * m - 1)) := by
        have : (4 : Nat) = 2 ^ 2 := by decide
        rw [this, ← Nat.pow_mul]
      have h2t : (2 ^ m) ^ 4 = 2 ^ (4 * m) := by rw [← Nat.pow_mul, Nat.mul_comm]
      have hlt : 2 ^ (2 * (2 * m - 1)) < 2 ^ (4 * m) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      have hle : (2 ^ m) ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left hmb.1 4
      omega
    · have h2D : 2 * ((r - 1) * t - (2 * r - 3)) < (2 * r - 1) * (t - 2) :=
        trotter_deg_twice_lt r t (by omega) (by omega)
      have hDlt : ((r - 1) * t - (2 * r - 3)) < (2 * r - 1) * 2 ^ m := by
        have htm : t - 2 < 2 ^ (m + 1) := Nat.lt_of_le_of_lt (Nat.sub_le t 2) hmb.2
        have hstep : (2 * r - 1) * (t - 2) < (2 * r - 1) * (2 * 2 ^ m) := by
          have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [← hpow]
          exact Nat.mul_lt_mul_of_pos_left htm (by omega)
        have hre : (2 * r - 1) * (2 * 2 ^ m) = 2 * ((2 * r - 1) * 2 ^ m) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 * r - 1) 2, Nat.mul_assoc]
        omega
      have hpowD : ((r - 1) * t - (2 * r - 3)) ^ 4 < ((2 * r - 1) * 2 ^ m) ^ 4 :=
        Nat.pow_lt_pow_left hDlt (by decide)
      rw [Nat.mul_pow] at hpowD
      have h16 : (2 ^ m) ^ 4 = 16 ^ m := by
        rw [← Nat.pow_mul, Nat.mul_comm m 4, Nat.pow_mul]
      rw [h16] at hpowD
      have h16le : 16 ^ m ≤ (2 * r - 1) ^ (2 * m - 5) :=
        Nat.le_trans (pow16_le_pow9_shift m hm7) (Nat.pow_le_pow_left (by omega) _)
      have hmul : (2 * r - 1) ^ 4 * 16 ^ m ≤ (2 * r - 1) ^ 4 * (2 * r - 1) ^ (2 * m - 5) :=
        Nat.mul_le_mul_left _ h16le
      have hcomb : (2 * r - 1) ^ 4 * (2 * r - 1) ^ (2 * m - 5) = (2 * r - 1) ^ (2 * m - 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      exact Nat.lt_of_lt_of_le hpowD (by rw [← hcomb]; exact hmul)
  · by_cases h86 : 86 ≤ t
    · exact hrange 3 1 (by decide) (by decide)
        (Nat.lt_of_lt_of_le (by decide : 4 ^ 3 < 86 ^ 1) (Nat.pow_le_pow_left h86 1))
        (Nat.le_trans (Nat.pow_le_pow_left (by omega : t - 2 ≤ 125) 1) (by decide))
    · by_cases h56 : 56 ≤ t
      · exact hrange6 8 3 (by decide) (by decide)
          (Nat.lt_of_lt_of_le (by decide : 4 ^ 8 < 56 ^ 3) (Nat.pow_le_pow_left h56 3))
          (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : 4 * t - 7 ≤ 4 * 85 - 7) 3) (by decide))
          (Nat.le_trans (Nat.pow_le_pow_left (by omega : t - 2 ≤ 83) 3) (by decide))
      · by_cases h36 : 36 ≤ t
        · exact hrange 5 2 (by decide) (by decide)
            (Nat.lt_of_lt_of_le (by decide : 4 ^ 5 < 36 ^ 2) (Nat.pow_le_pow_left h36 2))
            (Nat.le_trans (Nat.pow_le_pow_left (by omega : t - 2 ≤ 53) 2) (by decide))
        · by_cases h26 : 26 ≤ t
          · exact hrange 7 3 (by decide) (by decide)
              (Nat.lt_of_lt_of_le (by decide : 4 ^ 7 < 26 ^ 3) (Nat.pow_le_pow_left h26 3))
              (Nat.le_trans (Nat.pow_le_pow_left (by omega : t - 2 ≤ 33) 3) (by decide))
          · by_cases h19 : 19 ≤ t
            · exact hrange6 19 9 (by decide) (by decide)
                (Nat.lt_of_lt_of_le (by decide : 4 ^ 19 < 19 ^ 9) (Nat.pow_le_pow_left h19 9))
                (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : 4 * t - 7 ≤ 4 * 25 - 7) 9) (by decide))
                (Nat.le_trans (Nat.pow_le_pow_left (by omega : t - 2 ≤ 23) 9) (by decide))
            · by_cases h14 : 14 ≤ t
              · exact hrange6 19 10 (by decide) (by decide)
                  (Nat.lt_of_lt_of_le (by decide : 4 ^ 19 < 14 ^ 10) (Nat.pow_le_pow_left h14 10))
                  (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : 4 * t - 7 ≤ 4 * 18 - 7) 10) (by decide))
                  (Nat.le_trans (Nat.pow_le_pow_left (by omega : t - 2 ≤ 16) 10) (by decide))
              · have hcases : t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 := by omega
                rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hrange6 31 24 (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact hrange6 7 5 (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact hrange6 22 15 (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact hrange 11 7 (by decide) (by decide) (by decide) (by decide)
                · exact hrange6 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact hrange 12 7 (by decide) (by decide) (by decide) (by decide)
                · exact hrange6 7 4 (by decide) (by decide) (by decide) (by decide) (by decide)
                · exact hrange6 9 5 (by decide) (by decide) (by decide) (by decide) (by decide)

end

end Catalytic
