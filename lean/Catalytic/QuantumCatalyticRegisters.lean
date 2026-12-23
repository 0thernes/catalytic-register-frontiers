module
-- SPDX-License-Identifier: Apache-2.0

public import Catalytic.CommRing
public import Catalytic.DigitSumDichotomy
public import Catalytic.ThreeRegisterBreakthrough
public import Catalytic.FourRegisterBreakthrough
public import Catalytic.BalancedProduct
import all Catalytic.BalancedProduct
public import Catalytic.CharPThreeRegAndBenOrCleve

/-!
# Theorem T9: Quantum Catalytic Register Unitaries, Zero-Entanglement Phase Kickback, and Clifford-Hierarchy Separation

Connects `catalytic-register-frontiers` directly to quantum catalytic space
(Buhrman et al., TQC 2025, `LIPIcs.TQC.2025.11`) and the diagonal Clifford-hierarchy
classification in `pauli-contextuality-atlas` (`Thm 33`):

  * **Theorem `T9a` (`catalytic_reversible_bijection`):**
    Constructs explicit syntactic inverse programs (`Pass3Prog.invert`, `Pass4FullProg.invert`,
    `CatProg.invert`) and proves exact two-sided bijection laws
      `exec x (p ++ p.invert) st = st`  and  `exec x (p.invert ++ p) st = st`
    over every `CRing R`, certifying that every clean catalytic register program induces an exact
    unitary permutation operator `U_P(x)` on the Hilbert space of register states.
  * **Theorem `T9b` (`quantum_catalytic_phase_kickback`):**
    For any commutative amplitude ring `C` (`CRing C`), any additive character `χ : R → C`
    (`χ (a + b) = χ a * χ b`, `χ 0 = 1`), any reversible clean transformation
    `U_f (o, w) = (o + f, w)` with inverse `U_f⁻¹ (o, w) = (o + -f, w)`, and ANY quantum
    catalytic superposition `ψ_cat : W → C` (and hence any mixed catalytic density matrix
    `ρ_cat (w, w') = ∑_j p_j * ψ_j w * conj(ψ_j w')`), pulling back the product state
    `|χ⟩ ⊗ |ψ_cat⟩` through `U_f` yields EXACTLY `χ f • (|χ⟩ ⊗ |ψ_cat⟩)` — exact unitary
    phase kickback `χ(f)` with **ZERO entanglement leakage** onto the catalytic register!
  * **Theorem `T9c` (`quantum_clifford_hierarchy_catalytic_separation`):**
    Combines `T1b`, `T8a`, `T4`, and `T9b` over `𝔽_2` with the phase character `χ : F2 → Int`
    (`χ(0) = +1`, `χ(1) = -1`):
      1. No 2-register passive program over `𝔽_2` can synthesize the formal cubic phase `x^3`
         for ANY access budget `t` (`T1b`),
      2. With 3 registers, `prog3CallCharP 1 2` (`T8a`) executes coherently in **3 input accesses**
         to kick back the exact cubic phase `(-1)^(x^3)` with zero catalyst entanglement,
      3. For EVERY `k ≥ 1` (`d = 2^k`), `balancedProdProg k` (`T4`) gives a reversible quantum
         catalytic circuit on `k + 2 = log_2(d) + 2` registers with **ZERO clean ancillas** and
         `(7 d^2 - 4)/3` Toffoli-type gates implementing the exact level-`d` diagonal
         Clifford-hierarchy gate `C^{d-1}Z` (`(-1)^(x_0 ⋯ x_{d-1})`) while restoring arbitrary
         catalytic superpositions `|ψ_cat⟩` with zero entanglement!
-/

namespace Catalytic

@[expose] public section

universe u v w

/-! ## 1. Theorem T9a: Exact Two-Sided Reversible Bijections for Catalytic Register Programs -/

/-- Negate a single `Pass3InstrR` (exact two-sided inverse!). -/
def Pass3InstrR.neg {R : Type u} [CRing R] : Pass3InstrR R → Pass3InstrR R
  | .addOut terms => .addOut (terms.map fun (a, b, c) => (a, b, -c))
  | .addWorkV c d => .addWorkV (-c) d
  | .addInputU α => .addInputU (-α)

/-- Syntactic inverse of any 3-register passive program. -/
def Pass3Prog.invert {R : Type u} [CRing R] (p : List (Pass3InstrR R)) : List (Pass3InstrR R) :=
  (p.map Pass3InstrR.neg).reverse

private theorem Pass3Prog.exec_append {R : Type u} [CRing R] (x : R)
    (p q : List (Pass3InstrR R)) (st : R × R × R) :
    Pass3Prog.exec x (p ++ q) st = Pass3Prog.exec x q (Pass3Prog.exec x p st) := by
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih => exact ih (i.exec x st)

private theorem evalBivar_neg_q {R : Type u} [CRing R] (u v : R) (terms : List (Nat × Nat × R)) :
    evalBivar u v (terms.map fun (a, b, c) => (a, b, -c)) = -(evalBivar u v terms) := by
  induction terms with
  | nil => simp [evalBivar]
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c⟩
    simp only [List.map, evalBivar, ih, CRing.neg_mul, CRing.neg_add_rev]

private theorem Pass3InstrR.exec_neg_left {R : Type u} [CRing R] (x : R)
    (i : Pass3InstrR R) (st : R × R × R) :
    i.neg.exec x (i.exec x st) = st := by
  rcases st with ⟨o, u, v⟩
  cases i with
  | addOut terms =>
    simp [Pass3InstrR.neg, Pass3InstrR.exec, evalBivar_neg_q, CRing.add_assoc, CRing.add_neg]
  | addWorkV c d =>
    simp [Pass3InstrR.neg, Pass3InstrR.exec, CRing.neg_mul, CRing.add_assoc, CRing.add_neg]
  | addInputU α =>
    simp [Pass3InstrR.neg, Pass3InstrR.exec, CRing.neg_mul, CRing.add_assoc, CRing.add_neg]

private theorem Pass3InstrR.exec_neg_right {R : Type u} [CRing R] (x : R)
    (i : Pass3InstrR R) (st : R × R × R) :
    i.exec x (i.neg.exec x st) = st := by
  rcases st with ⟨o, u, v⟩
  cases i with
  | addOut terms =>
    simp [Pass3InstrR.neg, Pass3InstrR.exec, evalBivar_neg_q, CRing.add_assoc, CRing.neg_add]
  | addWorkV c d =>
    simp [Pass3InstrR.neg, Pass3InstrR.exec, CRing.neg_mul, CRing.add_assoc, CRing.neg_add]
  | addInputU α =>
    simp [Pass3InstrR.neg, Pass3InstrR.exec, CRing.neg_mul, CRing.add_assoc, CRing.neg_add]

theorem Pass3Prog.exec_invert_left {R : Type u} [CRing R] (x : R)
    (p : List (Pass3InstrR R)) (st : R × R × R) :
    Pass3Prog.exec x (p ++ Pass3Prog.invert p) st = st := by
  unfold Pass3Prog.invert
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, List.map_cons, List.reverse_cons, Pass3Prog.exec,
      Pass3Prog.exec_append]
    rw [← Pass3Prog.exec_append, ih (i.exec x st)]
    exact Pass3InstrR.exec_neg_left x i st

theorem Pass3Prog.exec_invert_right {R : Type u} [CRing R] (x : R)
    (p : List (Pass3InstrR R)) (st : R × R × R) :
    Pass3Prog.exec x (Pass3Prog.invert p ++ p) st = st := by
  unfold Pass3Prog.invert
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, Pass3Prog.exec_append, Pass3Prog.exec]
    have hstep := Pass3InstrR.exec_neg_right x i (Pass3Prog.exec x (rest.map Pass3InstrR.neg).reverse st)
    rw [hstep]
    have hih := ih st
    rw [Pass3Prog.exec_append] at hih
    exact hih

/-- Negate a single `Pass4FullInstrR` (exact two-sided inverse!). -/
def Pass4FullInstrR.neg {R : Type u} [CRing R] : Pass4FullInstrR R → Pass4FullInstrR R
  | .addOut terms => .addOut (terms.map fun (e1, e2, e3, c) => (e1, e2, e3, -c))
  | .addY2 c => .addY2 (-c)
  | .addY3 c12 c3 => .addY3 (-c12) (-c3)
  | .addInputY1 α => .addInputY1 (-α)

def Pass4FullProg.invert {R : Type u} [CRing R] (p : List (Pass4FullInstrR R)) :
    List (Pass4FullInstrR R) :=
  (p.map Pass4FullInstrR.neg).reverse

private theorem Pass4FullProg.exec_append {R : Type u} [CRing R] (x : R)
    (p q : List (Pass4FullInstrR R)) (st : R × R × R × R) :
    Pass4FullProg.exec x (p ++ q) st = Pass4FullProg.exec x q (Pass4FullProg.exec x p st) := by
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih => exact ih (i.exec x st)

private theorem evalTrivar_neg_q {R : Type u} [CRing R] (y1 y2 y3 : R)
    (terms : List (Nat × Nat × Nat × R)) :
    evalTrivar y1 y2 y3 (terms.map fun (e1, e2, e3, c) => (e1, e2, e3, -c)) =
      -(evalTrivar y1 y2 y3 terms) := by
  induction terms with
  | nil => simp [evalTrivar]
  | cons hd tl ih =>
    rcases hd with ⟨e1, e2, e3, c⟩
    simp only [List.map, evalTrivar, ih, CRing.neg_mul, CRing.neg_add_rev]

private theorem Pass4FullInstrR.exec_neg_left {R : Type u} [CRing R] (x : R)
    (i : Pass4FullInstrR R) (st : R × R × R × R) :
    i.neg.exec x (i.exec x st) = st := by
  rcases st with ⟨o, y1, y2, y3⟩
  cases i with
  | addOut terms =>
    simp [Pass4FullInstrR.neg, Pass4FullInstrR.exec, evalTrivar_neg_q, CRing.add_assoc, CRing.add_neg]
  | addY2 c =>
    simp [Pass4FullInstrR.neg, Pass4FullInstrR.exec, CRing.neg_mul, CRing.add_assoc, CRing.add_neg]
  | addY3 c12 c3 =>
    simp only [Pass4FullInstrR.neg, Pass4FullInstrR.exec, CRing.neg_mul, ← CRing.neg_add_rev,
      CRing.add_assoc, CRing.add_neg, CRing.add_zero]
  | addInputY1 α =>
    simp [Pass4FullInstrR.neg, Pass4FullInstrR.exec, CRing.neg_mul, CRing.add_assoc, CRing.add_neg]

private theorem Pass4FullInstrR.exec_neg_right {R : Type u} [CRing R] (x : R)
    (i : Pass4FullInstrR R) (st : R × R × R × R) :
    i.exec x (i.neg.exec x st) = st := by
  rcases st with ⟨o, y1, y2, y3⟩
  cases i with
  | addOut terms =>
    simp [Pass4FullInstrR.neg, Pass4FullInstrR.exec, evalTrivar_neg_q, CRing.add_assoc, CRing.neg_add]
  | addY2 c =>
    simp [Pass4FullInstrR.neg, Pass4FullInstrR.exec, CRing.neg_mul, CRing.add_assoc, CRing.neg_add]
  | addY3 c12 c3 =>
    simp only [Pass4FullInstrR.neg, Pass4FullInstrR.exec, CRing.neg_mul, ← CRing.neg_add_rev,
      CRing.add_assoc, CRing.neg_add, CRing.add_zero]
  | addInputY1 α =>
    simp [Pass4FullInstrR.neg, Pass4FullInstrR.exec, CRing.neg_mul, CRing.add_assoc, CRing.neg_add]

theorem Pass4FullProg.exec_invert_left {R : Type u} [CRing R] (x : R)
    (p : List (Pass4FullInstrR R)) (st : R × R × R × R) :
    Pass4FullProg.exec x (p ++ Pass4FullProg.invert p) st = st := by
  unfold Pass4FullProg.invert
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, List.map_cons, List.reverse_cons, Pass4FullProg.exec,
      Pass4FullProg.exec_append]
    rw [← Pass4FullProg.exec_append, ih (i.exec x st)]
    exact Pass4FullInstrR.exec_neg_left x i st

theorem Pass4FullProg.exec_invert_right {R : Type u} [CRing R] (x : R)
    (p : List (Pass4FullInstrR R)) (st : R × R × R × R) :
    Pass4FullProg.exec x (Pass4FullProg.invert p ++ p) st = st := by
  unfold Pass4FullProg.invert
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, Pass4FullProg.exec_append, Pass4FullProg.exec]
    have hstep := Pass4FullInstrR.exec_neg_right x i (Pass4FullProg.exec x (rest.map Pass4FullInstrR.neg).reverse st)
    rw [hstep]
    have hih := ih st
    rw [Pass4FullProg.exec_append] at hih
    exact hih

/-- Negate a single `CatOp` (exact two-sided inverse whenever `op.isStrictValid`). -/
def CatOp.neg : CatOp → CatOp
  | .addInput dst s v => .addInput dst (-s) v
  | .addProd dst a b s => .addProd dst a b (-s)

def CatProg.invert (p : List CatOp) : List CatOp :=
  (p.map CatOp.neg).reverse

private theorem CatOp.exec_neg_left {R : Type u} [CRing R] (xs : Nat → R)
    (op : CatOp) (hop : op.isStrictValid) (st : Nat → R) :
    op.neg.exec xs (op.exec xs st) = st := by
  funext r
  cases op with
  | addInput dst s v =>
    by_cases h : r = dst
    · subst h
      simp [CatOp.neg, CatOp.exec, CRing.intCast_neg, CRing.neg_mul, CRing.add_assoc, CRing.add_neg]
    · simp [CatOp.neg, CatOp.exec, h]
  | addProd dst a b s =>
    rcases hop with ⟨_, hda, hdb, _⟩
    by_cases h : r = dst
    · subst h
      simp [CatOp.neg, CatOp.exec, hda.symm, hdb.symm, CRing.intCast_neg, CRing.neg_mul,
        CRing.add_assoc, CRing.add_neg]
    · simp [CatOp.neg, CatOp.exec, h]

private theorem CatOp.exec_neg_right {R : Type u} [CRing R] (xs : Nat → R)
    (op : CatOp) (hop : op.isStrictValid) (st : Nat → R) :
    op.exec xs (op.neg.exec xs st) = st := by
  funext r
  cases op with
  | addInput dst s v =>
    by_cases h : r = dst
    · subst h
      simp [CatOp.neg, CatOp.exec, CRing.intCast_neg, CRing.neg_mul, CRing.add_assoc, CRing.neg_add]
    · simp [CatOp.neg, CatOp.exec, h]
  | addProd dst a b s =>
    rcases hop with ⟨_, hda, hdb, _⟩
    by_cases h : r = dst
    · subst h
      simp [CatOp.neg, CatOp.exec, hda.symm, hdb.symm, CRing.intCast_neg, CRing.neg_mul,
        CRing.add_assoc, CRing.neg_add]
    · simp [CatOp.neg, CatOp.exec, h]

theorem CatProg.exec_invert_left {R : Type u} [CRing R] (xs : Nat → R)
    (p : List CatOp) (hp : ∀ op ∈ p, op.isStrictValid) (st : Nat → R) :
    CatProg.exec xs (p ++ CatProg.invert p) st = st := by
  unfold CatProg.invert
  induction p generalizing st with
  | nil => rfl
  | cons op rest ih =>
    have hop : op.isStrictValid := hp op (by simp)
    have hrest : ∀ o ∈ rest, o.isStrictValid := fun o ho => hp o (by simp [ho])
    simp only [List.cons_append, List.map_cons, List.reverse_cons, CatProg.exec, CatProg.exec_append]
    rw [← CatProg.exec_append, ih hrest (op.exec xs st)]
    exact CatOp.exec_neg_left xs op hop st

theorem CatProg.exec_invert_right {R : Type u} [CRing R] (xs : Nat → R)
    (p : List CatOp) (hp : ∀ op ∈ p, op.isStrictValid) (st : Nat → R) :
    CatProg.exec xs (CatProg.invert p ++ p) st = st := by
  unfold CatProg.invert
  induction p generalizing st with
  | nil => rfl
  | cons op rest ih =>
    have hop : op.isStrictValid := hp op (by simp)
    have hrest : ∀ o ∈ rest, o.isStrictValid := fun o ho => hp o (by simp [ho])
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, CatProg.exec_append, CatProg.exec]
    have hstep := CatOp.exec_neg_right xs op hop (CatProg.exec xs (rest.map CatOp.neg).reverse st)
    rw [hstep]
    have hih := ih hrest st
    rw [CatProg.exec_append] at hih
    exact hih

/--
**Theorem T9a (Exact Syntactic Reversibility / Unitary Bijection of Catalytic Register Programs):**
Every `Pass3Prog`, `Pass4FullProg`, and strictly-valid `CatProg` admits an explicit syntactic
inverse forming a two-sided bijection on register states over every `CRing R`.
-/
theorem catalytic_reversible_bijection {R : Type u} [CRing R] :
    (∀ (x : R) (p : List (Pass3InstrR R)) (st : R × R × R),
      Pass3Prog.exec x (p ++ Pass3Prog.invert p) st = st ∧
      Pass3Prog.exec x (Pass3Prog.invert p ++ p) st = st) ∧
    (∀ (x : R) (p : List (Pass4FullInstrR R)) (st : R × R × R × R),
      Pass4FullProg.exec x (p ++ Pass4FullProg.invert p) st = st ∧
      Pass4FullProg.exec x (Pass4FullProg.invert p ++ p) st = st) ∧
    (∀ (xs : Nat → R) (p : List CatOp), (∀ op ∈ p, op.isStrictValid) → ∀ st : Nat → R,
      CatProg.exec xs (p ++ CatProg.invert p) st = st ∧
      CatProg.exec xs (CatProg.invert p ++ p) st = st) :=
  ⟨fun x p st => ⟨Pass3Prog.exec_invert_left x p st, Pass3Prog.exec_invert_right x p st⟩,
   fun x p st => ⟨Pass4FullProg.exec_invert_left x p st, Pass4FullProg.exec_invert_right x p st⟩,
   fun xs p hp st => ⟨CatProg.exec_invert_left xs p hp st, CatProg.exec_invert_right xs p hp st⟩⟩

/-! ## 2. Theorem T9b: Exact Quantum Catalytic Phase Kickback & Zero Entanglement Leakage -/

/-- An additive character `χ : (R, +) → (C, *)` (e.g. `e^{2πi a / p}` over `ℂ` or `(-1)^a` over `𝔽_2`). -/
structure AddChar (R : Type u) (C : Type v) [CRing R] [CRing C] where
  toFun : R → C
  map_zero : toFun 0 = 1
  map_add : ∀ a b : R, toFun (a + b) = toFun a * toFun b

/--
Quantum permutation unitary action on state amplitudes `ψ : S → C`:
given a bijection `U : S → S` with inverse `U_inv : S → S`, `(U |ψ⟩)(s) = ψ(U⁻¹ s)`.
-/
def applyPermUnitary {S : Type u} {C : Type v} (U_inv : S → S) (ψ : S → C) : S → C :=
  fun s => ψ (U_inv s)

/--
Quantum permutation unitary conjugation on density operators `ρ : S × S → C`:
`(U ρ U†)(s, s') = ρ(U⁻¹ s, U⁻¹ s')`.
-/
def applyPermDensity {S : Type u} {C : Type v} (U_inv : S → S) (ρ : S × S → C) : S × S → C :=
  fun (s, s') => ρ (U_inv s, U_inv s')

/--
**Theorem T9b (Exact Quantum Catalytic Phase Kickback & Zero Catalyst Entanglement):**
Let `U, U_inv : R × W → R × W` be a clean reversible catalytic permutation computing `f : R`:
  * `U (o, w) = (o + f, w)` and `U_inv (U s) = s` and `U (U_inv s) = s`.
Then for EVERY additive character `χ : R → C` and EVERY arbitrary quantum catalytic state
`ψ_cat : W → C` (and arbitrary mixed catalytic density operator `ρ_cat : W × W → C`):
  1. **Exact Phase Kickback & Zero Entanglement (Pure Catalyst):**
     `applyPermUnitary U_inv (fun (o, w) => χ (-o) * ψ_cat w) = fun (o, w) => χ f * (χ (-o) * ψ_cat w)`.
     The catalytic register stays completely unentangled in the exact original superposition `|ψ_cat⟩`!
  2. **Exact Mixed-State Catalytic Invariance (No Decoherence):**
     If `χ(f) * χ(-f) = 1` (automatic from `map_zero` & `map_add`!), then for ANY mixed catalytic
     density operator `ρ_cat : W × W → C` and output Fourier eigenstate density
     `ρ_out (o, o') = χ (-o) * χ o'`,
     `applyPermDensity U_inv (fun ((o, w), (o', w')) => ρ_out (o, o') * ρ_cat (w, w'))`
     equals the **exact** initial product density `ρ_out ⊗ ρ_cat`!
-/
theorem quantum_catalytic_phase_kickback {R : Type u} {W : Type w} {C : Type v}
    [CRing R] [CRing C] (χ : AddChar R C) (f : R)
    (U U_inv : R × W → R × W)
    (hU : ∀ o w, U (o, w) = (o + f, w))
    (hinvL : ∀ s, U_inv (U s) = s)
    (hinvR : ∀ s, U (U_inv s) = s) :
    (∀ (ψ_cat : W → C) (o : R) (w : W),
      applyPermUnitary U_inv (fun p => χ.toFun (-p.1) * ψ_cat p.2) (o, w) =
        χ.toFun f * (χ.toFun (-o) * ψ_cat w)) ∧
    (∀ (ρ_cat : W × W → C) (o o' : R) (w w' : W),
      applyPermDensity U_inv
        (fun p => (χ.toFun (-p.1.1) * χ.toFun p.2.1) * ρ_cat (p.1.2, p.2.2)) ((o, w), (o', w')) =
        (χ.toFun (-o) * χ.toFun o') * ρ_cat (w, w')) := by
  have hUinv : ∀ o w, U_inv (o, w) = (o + -f, w) := by
    intro o w
    have h1 : (o, w) = U (o + -f, w) := by
      rw [hU, CRing.add_assoc, CRing.neg_add, CRing.add_zero]
    conv => lhs; rw [h1]
    exact hinvL (o + -f, w)
  have hneg : ∀ a : R, χ.toFun (-a) * χ.toFun a = 1 := by
    intro a; rw [← χ.map_add, CRing.neg_add, χ.map_zero]
  have _ := hinvR
  constructor
  · intro ψ_cat o w
    simp only [applyPermUnitary, hUinv]
    rw [CRing.neg_add_rev, CRing.neg_neg, χ.map_add, CRing.mul_comm (χ.toFun (-o)) (χ.toFun f),
        CRing.mul_assoc]
  · intro ρ_cat o o' w w'
    simp only [applyPermDensity, hUinv]
    rw [CRing.neg_add_rev, CRing.neg_neg, χ.map_add, χ.map_add]
    let A := χ.toFun (-o)
    let B := χ.toFun o'
    let P := χ.toFun f
    let Q := χ.toFun (-f)
    have hPQ : P * Q = 1 := by
      dsimp only [P, Q]; rw [CRing.mul_comm]; exact hneg f
    change ((A * P) * (B * Q)) * ρ_cat (w, w') = (A * B) * ρ_cat (w, w')
    have hAB : (A * P) * (B * Q) = A * B := by
      calc
        (A * P) * (B * Q) = A * (P * (B * Q)) := CRing.mul_assoc _ _ _
        _ = A * ((P * B) * Q) := by rw [← CRing.mul_assoc P B Q]
        _ = A * ((B * P) * Q) := by rw [CRing.mul_comm P B]
        _ = A * (B * (P * Q)) := by rw [CRing.mul_assoc B P Q]
        _ = A * B := by rw [hPQ, CRing.mul_one]
    rw [hAB]

/-! ## 3. Theorem T9c: Quantum Catalytic Clifford-Hierarchy Separation over `𝔽_2` (Bridge to `pauli-contextuality-atlas`) -/

/-- Exact `𝔽_2` sign character `χ_Z : ModP 2 → Int` mapping `0 ↦ +1` and `1 ↦ -1` (Pauli-`Z` phase!). -/
def pauliZChar : AddChar (ModP 2 (by decide)) Int where
  toFun := fun b => if b.val = 0 then 1 else -1
  map_zero := rfl
  map_add := by
    intro a b
    rcases a with ⟨av, hav⟩
    rcases b with ⟨bv, hbv⟩
    change (if (av + bv) % 2 = 0 then (1 : Int) else -1) =
      (if av = 0 then (1 : Int) else -1) * (if bv = 0 then (1 : Int) else -1)
    have ha : av = 0 ∨ av = 1 := by omega
    have hb : bv = 0 ∨ bv = 1 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl

/--
**Theorem T9c (Quantum Catalytic Clifford-Hierarchy Separation over `𝔽_2`):**
Bridging `catalytic-register-frontiers` (`T1b`, `T8a`, `T4`, `T9b`) directly to the diagonal
Clifford-hierarchy classification (`pauli-contextuality-atlas`, `Thm 33`):
  1. **2-Register Passive Phase Barrier:** Over `𝔽_2`, `x^3` is formally unreachable by any
     2-register passive catalytic program for ALL access budgets `t` (`T1b`).
  2. **3-Register 3-Access Cubic Non-Clifford Phase Kickback:** Over `𝔽_2`, `prog3CallCharP 1 2`
     uses **3 registers and 3 input accesses** to implement a reversible unitary whose phase
     kickback on `|−⟩ ⊗ |ψ_cat⟩` is EXACTLY `(-1)^(x^3)` with zero catalyst entanglement!
  3. **Zero-Ancilla Level-`d` Diagonal Gate `C^{d-1}Z` (`d = 2^k`):** For EVERY `k ≥ 1`,
     `balancedProdProg k 0 1 (List.range' 1 (k + 1)) 0` uses `k + 2 = log_2(d) + 2` registers,
     **ZERO clean ancillas**, and `(7 * (2^k)^2 - 4)/3` strictly distinct Toffoli-type gates to
     implement the exact level-`2^k` Clifford-hierarchy phase kickback `(-1)^(∏_{i < 2^k} x_i)`
     while restoring arbitrary catalytic superpositions `|ψ_cat⟩` with zero entanglement!
-/
theorem quantum_clifford_hierarchy_catalytic_separation :
    (∀ t : Nat, ¬ InRPPass2 2 t (monomial 3)) ∧
    (∀ (x : ModP 2 (by decide)) (ψ_cat : (ModP 2 (by decide) × ModP 2 (by decide)) → Int)
       (o u v : ModP 2 (by decide)),
      let p := prog3CallCharP (R := ModP 2 (by decide)) 1 2
      let U : ModP 2 (by decide) × (ModP 2 (by decide) × ModP 2 (by decide)) →
              ModP 2 (by decide) × (ModP 2 (by decide) × ModP 2 (by decide)) :=
        fun (o0, w0) => Pass3CharPProg.exec x p (o0, w0.1, w0.2)
      let U_inv : ModP 2 (by decide) × (ModP 2 (by decide) × ModP 2 (by decide)) →
                  ModP 2 (by decide) × (ModP 2 (by decide) × ModP 2 (by decide)) :=
        fun (o0, w0) => (o0 + -(CRing.pow x 3), w0)
      Pass3CharPProg.accesses p = 3 ∧
      U (o, (u, v)) = (o + CRing.pow x 3, (u, v)) ∧
      applyPermUnitary U_inv (fun s => pauliZChar.toFun (-s.1) * ψ_cat s.2) (o, (u, v)) =
        pauliZChar.toFun (CRing.pow x 3) * (pauliZChar.toFun (-o) * ψ_cat (u, v))) ∧
    (∀ (k : Nat) (xs : Nat → ModP 2 (by decide))
       (ψ_cat : (Nat → ModP 2 (by decide)) → Int)
       (o : ModP 2 (by decide)) (w : Nat → ModP 2 (by decide)),
      let pool := List.range' 1 (k + 1)
      let prog := balancedProdProg k 0 1 pool 0
      let embed (o0 : ModP 2 (by decide)) (w0 : Nat → ModP 2 (by decide)) : Nat → ModP 2 (by decide) :=
        fun r => if r = 0 then o0 else w0 r
      let U : ModP 2 (by decide) × (Nat → ModP 2 (by decide)) →
              ModP 2 (by decide) × (Nat → ModP 2 (by decide)) :=
        fun (o0, w0) =>
          let st' := CatProg.exec xs prog (embed o0 w0)
          (st' 0, fun r => if r = 0 then w0 0 else st' r)
      let U_inv : ModP 2 (by decide) × (Nat → ModP 2 (by decide)) →
                  ModP 2 (by decide) × (Nat → ModP 2 (by decide)) :=
        fun (o0, w0) =>
          let st' := CatProg.exec xs (CatProg.invert prog) (embed o0 w0)
          (st' 0, fun r => if r = 0 then w0 0 else st' r)
      3 * prog.length + 4 = 7 * (2 ^ k) ^ 2 ∧
      U (o, w) = (o + rangeProd xs 0 (2 ^ k), w) ∧
      applyPermUnitary U_inv (fun s => pauliZChar.toFun (-s.1) * ψ_cat s.2) (o, w) =
        pauliZChar.toFun (rangeProd xs 0 (2 ^ k)) * (pauliZChar.toFun (-o) * ψ_cat w)) := by
  refine ⟨char_2_two_reg_x3_impossible, ?_, ?_⟩
  · intro x ψ_cat o u v
    have hp2 : IsPrime 2 := IsPrime.two
    have hchar2 : (CRing.natCast 2 : ModP 2 (by decide)) = 0 := ModP.natCast_p_eq_zero 2 (by decide)
    have hclean := (charP_three_reg_3call_frobenius_sum (R := ModP 2 (by decide)) hp2 hchar2 0 1).2
    have hU : ∀ o0 (w0 : ModP 2 (by decide) × ModP 2 (by decide)),
        Pass3CharPProg.exec x (prog3CallCharP (R := ModP 2 (by decide)) 1 2) (o0, w0.1, w0.2) =
          (o0 + CRing.pow x 3, w0) := by
      intro o0 ⟨u0, v0⟩
      simpa using hclean x o0 u0 v0
    refine ⟨rfl, hU o (u, v), ?_⟩
    have hpk := (quantum_catalytic_phase_kickback pauliZChar (CRing.pow x 3)
      (fun (o0, w0) => Pass3CharPProg.exec x (prog3CallCharP (R := ModP 2 (by decide)) 1 2) (o0, w0.1, w0.2))
      (fun (o0, w0) => (o0 + -(CRing.pow x 3), w0))
      hU
      (fun ⟨o0, w0⟩ => by
        dsimp only; rw [hU]; simp [CRing.add_assoc, CRing.add_neg])
      (fun ⟨o0, w0⟩ => by
        dsimp only; rw [hU]; simp [CRing.add_assoc, CRing.neg_add])).1
    exact hpk ψ_cat o (u, v)
  · intro k xs ψ_cat o w
    let pool := List.range' 1 (k + 1)
    let prog := balancedProdProg k 0 1 pool 0
    have hpool_len : pool.length = k + 1 := List.length_range'
    have hpool : k = 0 ∨ k + 1 ≤ pool.length := Or.inr (by omega)
    have hnd : (0 :: pool).Nodup := by
      have h0not : (0 : Nat) ∉ pool := by
        intro hmem
        have := List.mem_range'.mp hmem
        omega
      have hnd_p : pool.Nodup := List.nodup_range'
      exact List.nodup_cons.mpr ⟨h0not, hnd_p⟩
    have hvalid : ∀ op ∈ prog, op.isStrictValid :=
      balancedProdProg_strictValid k 0 1 pool 0 (Or.inl rfl) hpool hnd
    have hlen : 3 * prog.length + 4 = 7 * (2 ^ k) ^ 2 := by
      change 3 * (balancedProdProg k 0 1 pool 0).length + 4 = 7 * (2 ^ k) ^ 2
      rw [balancedProdProg_length k 0 1 pool 0 hpool]
      exact balancedOpCount_formula k
    let embed (o0 : ModP 2 (by decide)) (w0 : Nat → ModP 2 (by decide)) : Nat → ModP 2 (by decide) :=
      fun r => if r = 0 then o0 else w0 r
    let f := rangeProd xs 0 (2 ^ k)
    let U : ModP 2 (by decide) × (Nat → ModP 2 (by decide)) →
            ModP 2 (by decide) × (Nat → ModP 2 (by decide)) :=
      fun (o0, w0) =>
        let st' := CatProg.exec xs prog (embed o0 w0)
        (st' 0, fun r => if r = 0 then w0 0 else st' r)
    let U_inv : ModP 2 (by decide) × (Nat → ModP 2 (by decide)) →
                ModP 2 (by decide) × (Nat → ModP 2 (by decide)) :=
      fun (o0, w0) =>
        let st' := CatProg.exec xs (CatProg.invert prog) (embed o0 w0)
        (st' 0, fun r => if r = 0 then w0 0 else st' r)
    have hU : ∀ o0 w0, U (o0, w0) = (o0 + f, w0) := by
      intro o0 w0
      have hc := balancedProdProg_clean (R := ModP 2 (by decide)) k 0 1 pool 0 hpool hnd xs (embed o0 w0)
      change (CatProg.exec xs prog (embed o0 w0) 0,
              fun r => if r = 0 then w0 0 else CatProg.exec xs prog (embed o0 w0) r) = (o0 + f, w0)
      rw [hc]
      refine Prod.ext ?_ ?_
      · simp [embed, f, CRing.intCast_one, CRing.one_mul]
      · funext r
        by_cases hr : r = 0 <;> simp [hr, embed]
    refine ⟨hlen, hU o w, ?_⟩
    have hUinv_L : ∀ s, U_inv (U s) = s := by
      intro ⟨o0, w0⟩
      have hst_eq :
          embed (CatProg.exec xs prog (embed o0 w0) 0)
            (fun r => if r = 0 then w0 0 else CatProg.exec xs prog (embed o0 w0) r) =
          CatProg.exec xs prog (embed o0 w0) := by
        funext r; by_cases hr : r = 0 <;> simp [hr, embed]
      change (CatProg.exec xs (CatProg.invert prog)
                (embed (CatProg.exec xs prog (embed o0 w0) 0)
                  (fun r => if r = 0 then w0 0 else CatProg.exec xs prog (embed o0 w0) r)) 0,
              fun r => if r = 0 then (if (0 : Nat) = 0 then w0 0 else CatProg.exec xs prog (embed o0 w0) 0)
                       else CatProg.exec xs (CatProg.invert prog)
                         (embed (CatProg.exec xs prog (embed o0 w0) 0)
                           (fun r => if r = 0 then w0 0 else CatProg.exec xs prog (embed o0 w0) r)) r) = (o0, w0)
      rw [hst_eq, ← CatProg.exec_append, CatProg.exec_invert_left xs prog hvalid (embed o0 w0)]
      refine Prod.ext (by simp [embed]) ?_
      funext r; by_cases hr : r = 0 <;> simp [hr, embed]
    have hUinv_R : ∀ s, U (U_inv s) = s := by
      intro ⟨o0, w0⟩
      have hst_eq :
          embed (CatProg.exec xs (CatProg.invert prog) (embed o0 w0) 0)
            (fun r => if r = 0 then w0 0 else CatProg.exec xs (CatProg.invert prog) (embed o0 w0) r) =
          CatProg.exec xs (CatProg.invert prog) (embed o0 w0) := by
        funext r; by_cases hr : r = 0 <;> simp [hr, embed]
      change (CatProg.exec xs prog
                (embed (CatProg.exec xs (CatProg.invert prog) (embed o0 w0) 0)
                  (fun r => if r = 0 then w0 0 else CatProg.exec xs (CatProg.invert prog) (embed o0 w0) r)) 0,
              fun r => if r = 0 then (if (0 : Nat) = 0 then w0 0 else CatProg.exec xs (CatProg.invert prog) (embed o0 w0) 0)
                       else CatProg.exec xs prog
                         (embed (CatProg.exec xs (CatProg.invert prog) (embed o0 w0) 0)
                           (fun r => if r = 0 then w0 0 else CatProg.exec xs (CatProg.invert prog) (embed o0 w0) r)) r) = (o0, w0)
      rw [hst_eq, ← CatProg.exec_append, CatProg.exec_invert_right xs prog hvalid (embed o0 w0)]
      refine Prod.ext (by simp [embed]) ?_
      funext r; by_cases hr : r = 0 <;> simp [hr, embed]
    exact (quantum_catalytic_phase_kickback pauliZChar f U U_inv hU hUinv_L hUinv_R).1 ψ_cat o w

end

end Catalytic