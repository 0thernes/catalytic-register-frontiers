module
-- SPDX-License-Identifier: Apache-2.0

public import Catalytic

/-!
# Formal Challenge Statements (`T1`–`T13` and Corollaries — `v3.0.0`)

Exported literal theorem specifications for independent audit (Palomar convention).
All proofs live in `Solution.lean` and `Catalytic.*`; this file defines only propositions.
-/

namespace Catalytic.Challenge

@[expose] public section

/-- **T1 (Base-`p` Digit-Sum Dichotomy for `RP^{pass}_{𝔽_p}(2, t)`):**
For every prime `p`, every `t ≥ 1`, and every univariate polynomial `f ∈ 𝔽_p[x]`,
`f ∈ RP^{pass}_{𝔽_p}(2, t)` iff every degree `d ≥ 2` with `[x^d]f ≢ 0 (mod p)`
satisfies `s_p(d) ≤ min (p - 1) (t - 1)`. -/
def T1_DigitSumDichotomy : Prop :=
  ∀ (p t : Nat), IsPrime p → 1 ≤ t → ∀ (f : List Nat),
    InRPPass2 p t f ↔
      ∀ d : Nat, 2 ≤ d → f.getD d 0 % p ≠ 0 →
        digitSum p d ≤ min (p - 1) (t - 1)

/-- **T1a (2-Access Unbounded-Degree Frobenius Collapse):**
For every prime `p` and every `m : Nat`, `x^(p^m) ∈ RP^{pass}_{𝔽_p}(2, 2)`. -/
def T1a_TwoAccessFrobeniusCollapse : Prop :=
  ∀ (p m : Nat), IsPrime p → InRPPass2 p 2 (monomial (p ^ m))

/-- **T1b (Exact `𝔽_2` 2-Register Saturation):**
Over `𝔽_2`, `x^3 ∉ RP^{pass}_{𝔽_2}(2, t)` for every `t : Nat`. -/
def T1b_F2Saturation : Prop :=
  ∀ (t : Nat), ¬ InRPPass2 2 t (monomial 3)

/-- **T1c (Exact Prime-Field Impossibility Threshold):**
If `s_p(d) ≥ p` and `d ≥ 2`, then `x^d ∉ RP^{pass}_{𝔽_p}(2, t)` for all `t ≥ 1`. -/
def T1c_ImpossibilityThreshold : Prop :=
  ∀ (p d t : Nat), IsPrime p → 2 ≤ d → 1 ≤ t → p ≤ digitSum p d →
    ¬ InRPPass2 p t (monomial d)

/-- **T1d (Large-Characteristic Analogue of Vinciguerra Theorem 3.5):**
Whenever `2 ≤ d < p` and `t ≥ 1`, `x^d ∈ RP^{pass}_{𝔽_p}(2, t) ↔ d + 1 ≤ t`. -/
def T1d_VinciguerraRecovery : Prop :=
  ∀ (p d t : Nat), IsPrime p → 2 ≤ d → d < p → 1 ≤ t →
    (InRPPass2 p t (monomial d) ↔ d + 1 ≤ t)

/-- **T1e (Exact Sharp `𝔽_4` Extension-Field Separation):**
Over the non-prime extension field `𝔽_4 = 𝔽_2[ω]/(ω^2 + ω + 1)`:
  1. `x^5 ∈ RP^{pass}_{𝔽_4}(2, 3)` AND `x^5 ∉ RP^{pass}_{𝔽_4}(2, 2)` (exact `t_min(5) = 3`),
  2. `x^3 ∈ RP^{pass}_{𝔽_4}(2, 4)` AND `x^3 ∉ RP^{pass}_{𝔽_4}(2, 3)` (exact `t_min(3) = 4`),
  3. `∀ t, x^7 ∉ RP^{pass}_{𝔽_4}(2, t)` (impossibility in `𝔽_4`, formal-polynomial model). -/
def T1e_ExtensionFieldSeparation : Prop :=
  InRPPass2GF4 3 (monomialGF4 5) ∧
  ¬ InRPPass2GF4 2 (monomialGF4 5) ∧
  InRPPass2GF4 4 (monomialGF4 3) ∧
  ¬ InRPPass2GF4 3 (monomialGF4 3) ∧
  (∀ t : Nat, ¬ InRPPass2GF4 t (monomialGF4 7))

/-- **T1s (Literal `CRing` Soundness Bridge for `T1`):**
For EVERY program `prog`, EVERY modulus `p`, and EVERY commutative ring `R` of characteristic `p`
(`natCast p = 0`), literal ring execution `Pass2Prog.execRing` agrees identically with symbolic
`Pass2Prog.exec`, and `CleanlyComputes2 p prog f` implies literal clean execution
`Pass2Prog.execRing x prog (o, u) = (o + evalPolyR f x, u)` for all `o, u, x : R`. -/
def T1s_Pass2RingSoundness : Prop :=
  (∀ (R : Type) [CRing R] (p : Nat), (CRing.natCast p : R) = 0 →
    ∀ (prog : List Pass2Instr) (D : Nat), Pass2Prog.maxDeg prog ≤ D →
      ∀ o u x : R,
        Pass2Prog.execRing x prog (o, u) =
          let st := Pass2Prog.exec p prog
          (o + evalState2Coeff D st.coeff u x, u + CRing.natCast st.b + CRing.natCast st.a * x)) ∧
  (∀ (p : Nat) (prog : List Pass2Instr) (f : List Nat), CleanlyComputes2 p prog f →
    ∀ (R : Type) [CRing R], (CRing.natCast p : R) = 0 →
      ∀ o u x : R, Pass2Prog.execRing x prog (o, u) = (o + evalPolyR f x, u))

/-- **T1es (Literal `GF4`-Algebra Soundness Bridge for `T1e`):**
For EVERY program `prog` and EVERY commutative `GF4`-algebra `(R, φ)` (including `R = GF4` via `GF4Hom.id`),
literal algebra execution `Pass2GF4Prog.execAlg` agrees identically with symbolic `Pass2GF4Prog.exec`,
and `CleanlyComputes2GF4 prog f` implies literal clean execution
`Pass2GF4Prog.execAlg φ x prog (o, u) = (o + evalPolyGF4Alg φ f x, u)` for all `o, u, x : R`. -/
def T1es_Pass2GF4Soundness : Prop :=
  (∀ (R : Type) [CRing R] (φ : GF4Hom R) (prog : List Pass2GF4Instr) (D : Nat),
    Pass2GF4Prog.maxDeg prog ≤ D →
      ∀ o u x : R,
        Pass2GF4Prog.execAlg φ x prog (o, u) =
          let st := Pass2GF4Prog.exec prog
          (o + evalState2GF4Coeff φ D st.coeff u x, u + φ.toFun st.b + φ.toFun st.a * x)) ∧
  (∀ (prog : List Pass2GF4Instr) (f : List GF4), CleanlyComputes2GF4 prog f →
    ∀ (R : Type) [CRing R] (φ : GF4Hom R) (o u x : R),
      Pass2GF4Prog.execAlg φ x prog (o, u) = (o + evalPolyGF4Alg φ f x, u))

/-- **T1sc (Exact Bi-Directional Soundness + Completeness & Direct Literal-Ring Theorem `T1`):**
Proved via the formal power series ring `FPS (FPS (ModP p hp))`:
  1. For every `p > 1`, `CleanlyComputes2 p prog f ↔` literal clean execution over every char-`p` `CRing R`,
  2. Theorem `T1` stated directly on literal `Pass2Prog.execRing` across all char-`p` commutative rings
     (zero symbolic `State2` / `polyAtShiftCoeff` in the statement). -/
def T1sc_Pass2RingEquiv : Prop :=
  (∀ (p : Nat), 1 < p → ∀ (prog : List Pass2Instr) (f : List Nat),
    CleanlyComputes2 p prog f ↔
      ∀ (R : Type) [CRing R], (CRing.natCast p : R) = 0 →
        ∀ o u x : R, Pass2Prog.execRing x prog (o, u) = (o + evalPolyR f x, u)) ∧
  (∀ (p t : Nat), IsPrime p → 1 ≤ t → ∀ (f : List Nat),
    (∃ prog : List Pass2Instr, Pass2Prog.accesses prog ≤ t ∧
      ∀ (R : Type) [CRing R], (CRing.natCast p : R) = 0 →
        ∀ o u x : R, Pass2Prog.execRing x prog (o, u) = (o + evalPolyR f x, u)) ↔
      ∀ d : Nat, 2 ≤ d → f.getD d 0 % p ≠ 0 →
        digitSum p d ≤ min (p - 1) (t - 1))

/-- **T1esc (Exact Bi-Directional Soundness + Completeness for `GF4`-Algebras):**
Proved via `FPS (FPS GF4)`: `CleanlyComputes2GF4 prog f ↔` literal clean execution over every
commutative `GF4`-algebra `(R, φ)`. -/
def T1esc_Pass2GF4Equiv : Prop :=
  ∀ (prog : List Pass2GF4Instr) (f : List GF4),
    CleanlyComputes2GF4 prog f ↔
      ∀ (R : Type) [CRing R] (φ : GF4Hom R) (o u x : R),
        Pass2GF4Prog.execAlg φ x prog (o, u) = (o + evalPolyGF4Alg φ f x, u)

/-- **T2 (Strictly Bilinear 2-Access Frobenius Collapse over Characteristic 2):**
For every `k ≥ 1`, there is a passive-output strictly bilinear register program on `k + 1`
registers using ONLY 2 input accesses and `4*k - 2` bilinear ops that cleanly computes
`x^(2^k)` over EVERY characteristic-2 commutative ring `R`. -/
def T2_BilinearFrobeniusCollapse : Prop :=
  ∀ (k : Nat) (hk : 1 ≤ k),
    BilinProg.accesses (frobBilinProg k hk) = 2 ∧
    BilinProg.bilinOps (frobBilinProg k hk) = 4 * k - 2 ∧
    (∀ instr ∈ frobBilinProg k hk, instr.isValidPassive) ∧
    ∀ (R : Type) [Char2CRing R] (x : R) (init : Fin (k + 1) → R),
      let final := BilinProg.exec x (frobBilinProg k hk) init
      final ⟨0, by omega⟩ = init ⟨0, by omega⟩ + CRing.pow x (2 ^ k) ∧
      ∀ i : Fin (k + 1), i.val ≠ 0 → final i = init i

/-- **T2b (Strictly Distinct-Operand 2-Access Frobenius Collapse over Characteristic 2):**
Adding one swap catalyst (`k + 2` registers total) eliminates ALL self-squares `R_a * R_a`
(strictly pairwise-distinct bilinear operands `dst ≠ a ∧ dst ≠ b ∧ a ≠ b` plus passive linear copies)
while keeping exact cleanliness and **ONLY 2 input accesses** for `x^(2^k)` over every `Char2CRing`. -/
def T2b_DistinctOperandFrobenius : Prop :=
  ∀ (k : Nat) (hk : 1 ≤ k),
    DistinctBilinProg.accesses (frobDistinctProg k hk) = 2 ∧
    (∀ instr ∈ frobDistinctProg k hk, instr.isStrictValidPassive) ∧
    ∀ (R : Type) [Char2CRing R] (x : R) (init : Fin (k + 2) → R),
      let final := DistinctBilinProg.exec x (frobDistinctProg k hk) init
      final ⟨0, by omega⟩ = init ⟨0, by omega⟩ + CRing.pow x (2 ^ k) ∧
      ∀ i : Fin (k + 2), i.val ≠ 0 → final i = init i

/-- **T3a (`x^7 ∈ RP^{pass}_R(3, 5)` whenever `576` is invertible, i.e. `char ≠ 2, 3`):** -/
def T3a_ThreeReg5CallX7 : Prop :=
  ∀ (R : Type) [CRing R] (inv576 : R), inv576 * CRing.intCast 576 = 1 →
    Pass3Prog.accesses (Pass3Prog.scaleOut inv576 prog5_x7) = 5 ∧
    ∀ x o u v : R,
      Pass3Prog.exec x (Pass3Prog.scaleOut inv576 prog5_x7) (o, u, v) = (o + CRing.pow x 7, u, v)

/-- **T3b (`x^9 ∈ RP^{pass}_R(3, 6)` whenever `382500000` is invertible, i.e. `char ∉ {2,3,5,17}`):** -/
def T3b_ThreeReg6CallX9 : Prop :=
  ∀ (R : Type) [CRing R] (invD : R), invD * CRing.intCast 382500000 = 1 →
    Pass3Prog.accesses (Pass3Prog.scaleOut invD prog6_x9) = 6 ∧
    ∀ x o u v : R,
      Pass3Prog.exec x (Pass3Prog.scaleOut invD prog6_x9) (o, u, v) = (o + CRing.pow x 9, u, v)

/-- **T3c (`x^11 ∈ RP^{pass}_R(3, 7)` over `ℚ` and good prime fields):** -/
def T3c_ThreeReg7CallX11 : Prop :=
  ∀ (R : Type) [CRing R] (invD : R), invD * CRing.intCast 68724637549388656012800 = 1 →
    Pass3Prog.accesses (Pass3Prog.scaleOut invD prog7_x11) = 7 ∧
    ∀ x o u v : R,
      Pass3Prog.exec x (Pass3Prog.scaleOut invD prog7_x11) (o, u, v) = (o + CRing.pow x 11, u, v)

/-- **T3d (`x^13 ∈ RP^{pass}_R(3, 8)` — smallest constructed 3-register exponent `log_13 8 ≈ 0.810714`):** -/
def T3d_ThreeReg8CallX13 : Prop :=
  ∀ (R : Type) [CRing R] (invD : R), invD * CRing.intCast 2656207148788801777680 = 1 →
    Pass3Prog.accesses (Pass3Prog.scaleOut invD prog8_x13) = 8 ∧
    ∀ x o u v : R,
      Pass3Prog.exec x (Pass3Prog.scaleOut invD prog8_x13) (o, u, v) = (o + CRing.pow x 13, u, v)

/-- **T3e (Exact Rational Separation of Strictly Decreasing Exponents):**
`log_13 8 < 30/37 < log_11 7 < 13/16 < log_9 6 < 9/11 < log_7 5 < 5/6 < log_5 4`
and `log_13 8 < 30/37 < log_15 9`. -/
def T3e_ExponentChain : Prop :=
  (8 ^ 37 < 13 ^ 30) ∧ (11 ^ 30 < 7 ^ 37) ∧
  (7 ^ 16 < 11 ^ 13) ∧ (9 ^ 13 < 6 ^ 16) ∧
  (6 ^ 11 < 9 ^ 9)   ∧ (7 ^ 9 < 5 ^ 11) ∧
  (5 ^ 6 < 7 ^ 5)    ∧ (5 ^ 5 < 4 ^ 6) ∧
  (15 ^ 30 < 9 ^ 37)

/-- **T3f (Unique Integer Minimizer `t = 8` of `log_{2t - 3} t` for All `t ≥ 4`):**
Integer-arithmetic inequality (no register program in statement): via `30 / 37`, certifies
`log_13 8 < 30 / 37 < log_{2t - 3} t` for EVERY integer `t ≥ 4` with `t ≠ 8`. -/
def T3f_GlobalIntegerOptimality : Prop :=
  (8 ^ 37 < 13 ^ 30) ∧
  (∀ t : Nat, 4 ≤ t → t ≠ 8 → (2 * t - 3) ^ 30 < t ^ 37)

/-- **T3g (`x^15 ∈ RP^{pass}_R(3, 9)` — post-minimum ascent point `log_15 9 ≈ 0.811368`):** -/
def T3g_ThreeReg9CallX15 : Prop :=
  ∀ (R : Type) [CRing R] (invD : R),
    invD * CRing.intCast 876702103804656272895371895753963647960420947968000 = 1 →
    Pass3Prog.accesses (Pass3Prog.scaleOut invD prog9_x15) = 9 ∧
    ∀ x o u v : R,
      Pass3Prog.exec x (Pass3Prog.scaleOut invD prog9_x15) (o, u, v) = (o + CRing.pow x 15, u, v)

/-- **T3h (Four-Register Passive Powering over Rings Satisfying Stated Invertibility Hypotheses):**
For EVERY commutative ring `R` and EVERY `N ≥ 1`:
  1. Using `prog8_x13`, whenever `D_8`, `12!`, and `(ℓ + 1)!` (`ℓ = ⌊log_13 N⌋`) are invertible in `R`,
     there is a literal 4-register passive program computing `O ← O + x^N` cleanly in
     `3 * accesses < 104 * 8^ℓ` (`< (104/3) * N^{log_13 8} = O(N^{0.81072})`).
  2. Using `prog5_x7`, whenever `6!` and `(ℓ + 1)!` (`ℓ = ⌊log_7 N⌋`) are invertible in `R`,
     there is a literal 4-register passive program computing `O ← O + x^N` cleanly in
     `3 * accesses < 70 * 5^ℓ` (`< (70/3) * N^{log_7 5} = O(N^{0.82709})`). -/
def T3h_FourRegPowering : Prop :=
  (∀ (R : Type) [CRing R] (N : Nat) (_ : 1 ≤ N) (invD8 invFact12 invFactLen : R),
    invD8 * CRing.intCast 2656207148788801777680 = 1 →
    invFact12 * CRing.natCast (fact 12) = 1 →
    invFactLen * CRing.natCast (fact (baseDigits 13 (by decide) N).length) = 1 →
    ∃ prog : List (Pass4Instr R),
      let ℓ := (baseDigits 13 (by decide) N).length - 1
      13 ^ ℓ ≤ N ∧
      3 * Pass4Prog.accesses prog < 104 * 8 ^ ℓ ∧
      ∀ x o u r1 r2 : R,
        Pass4Prog.exec x prog (o, u, r1, r2) = (o + CRing.pow x N, u, r1, r2)) ∧
  (∀ (R : Type) [CRing R] (N : Nat) (_ : 1 ≤ N) (invFact6 invFactLen : R),
    invFact6 * CRing.natCast (fact 6) = 1 →
    invFactLen * CRing.natCast (fact (baseDigits 7 (by decide) N).length) = 1 →
    ∃ prog : List (Pass4Instr R),
      let ℓ := (baseDigits 7 (by decide) N).length - 1
      7 ^ ℓ ≤ N ∧
      3 * Pass4Prog.accesses prog < 70 * 5 ^ ℓ ∧
      ∀ x o u r1 r2 : R,
        Pass4Prog.exec x prog (o, u, r1, r2) = (o + CRing.pow x N, u, r1, r2))

/-- **T3i (Coordinatewise Four-Register Powering Bound over `R^n`; no stream/space model in statement):**
Instantiates `T3h` over the pointwise product ring `Fin n → R` (e.g. `𝔽_p^n`): for EVERY
universe size `n`, EVERY commutative ring `R`, and EVERY moment order `D ≥ 1` where `D_8`,
`12!`, and `(⌊log_13 D⌋ + 1)!` are invertible, an explicit 4-vector-register passive program
performs strictly fewer than `(104/3) * 8^ℓ ≤ (8/3) * 13 * D^{log_13 8}` passes over the
frequency vector `f : Fin n → R`, cleanly updates `O_i ← O_i + f_i^D` for all `i : Fin n`,
restores `(U, R1, R2)` identically, and accumulates `F_D(f) = ∑_{i < n} f_i^D` in `sumFin O`. -/
def T3i_StreamingFrequencyMoment : Prop :=
  ∀ (R : Type) [CRing R] (n D : Nat) (_ : 1 ≤ D) (invD8 invFact12 invFactLen : R),
    invD8 * CRing.intCast 2656207148788801777680 = 1 →
    invFact12 * CRing.natCast (fact 12) = 1 →
    invFactLen * CRing.natCast (fact (baseDigits 13 (by decide) D).length) = 1 →
    ∃ prog : List (Pass4Instr (Fin n → R)),
      let ℓ := (baseDigits 13 (by decide) D).length - 1
      13 ^ ℓ ≤ D ∧
      3 * Pass4Prog.accesses prog < 104 * 8 ^ ℓ ∧
      ∀ f o u r1 r2 : Fin n → R,
        let res := Pass4Prog.exec f prog (o, u, r1, r2)
        (∀ i : Fin n, res.1 i = o i + CRing.pow (f i) D) ∧
        res.2 = (u, r1, r2) ∧
        sumFin res.1 = sumFin o + sumFin (fun i => CRing.pow (f i) D)

/-- **T4 (Balanced Zero-Workspace Bilinear Multilinear Product):**
For every `k : Nat`, arbitrary commutative ring `R`, inputs `xs`, arbitrary catalytic state `st`,
and distinct register list `target :: pool` (`pool.length ≥ k + 1` for `k ≥ 1`),
`balancedProdProg` cleanly computes `x_0 * ... * x_{2^k - 1}` with strictly distinct indices,
every operation restricted to the `≤ k + 2` designated registers (`[target]` for `k = 0`,
`target :: pool.take (k + 1)` for `k ≥ 1`), and exact op count `3 * ops + 4 = 7 * (2^k)^2`. -/
def T4_BalancedMultilinearProduct : Prop :=
  ∀ (k target : Nat) (sign : Int) (pool : List Nat) (offset : Nat),
    (sign = 1 ∨ sign = -1) →
    (k = 0 ∨ k + 1 ≤ pool.length) →
    (target :: pool).Nodup →
    let regs := if k = 0 then [target] else target :: pool.take (k + 1)
    3 * (balancedProdProg k target sign pool offset).length + 4 = 7 * (2 ^ k) ^ 2 ∧
    regs.length ≤ k + 2 ∧
    (∀ op ∈ balancedProdProg k target sign pool offset, op.isStrictValid ∧ op.usesOnly regs) ∧
    ∀ (R : Type) [CRing R] (xs st : Nat → R),
      CatProg.exec xs (balancedProdProg k target sign pool offset) st =
        (fun r => if r = target then st target + CRing.intCast sign * rangeProd xs offset (2 ^ k)
                  else st r)

/-! ### `v2.0.0` Frontier Breakthroughs (`T5`–`T9`) -/

/-- **T5a (Complete All-Finite-Field `𝔽_{p^e}` Feasibility Characterization — Closes `O3`):**
For EVERY finite field `𝔽_q` (`FiniteFieldData K p q`) and EVERY `d ≥ 2`, `x^d` is cleanly
computable in `⋃_t RP^{pass}_{𝔽_q}(2, t)` iff NO strict Lucas shadow `1 ≤ b < d` with
`C(d, b) ≢ 0 (mod p)` collides with `d` modulo `q - 1`. -/
def T5a_ExtensionFieldPassive2Iff : Prop :=
  ∀ (K : Type) (p q : Nat) [FiniteFieldData K p q] (d : Nat), 2 ≤ d →
    ((∃ t : Nat, 1 ≤ t ∧ InRPPass2F K t (monomialF K d)) ↔
      ¬ ∃ b : Nat, 1 ≤ b ∧ b < d ∧ choose d b % p ≠ 0 ∧ b % (q - 1) = d % (q - 1))

/-- **T5b (Multiplicative Subgroup Collapse Upper Bound):**
Whenever an order-`m` subgroup `H_m ≤ 𝔽_q^×` (`m ∣ q - 1`) separates `d` from every strict Lucas
shadow `1 ≤ b < d` (`C(d, b) ≢ 0 (mod p) → b % m ≠ d % m`), `x^d ∈ RP^{pass}_{𝔽_q}(2, m + 1)`. -/
def T5b_SubgroupCollapseBound : Prop :=
  ∀ (K : Type) (p q : Nat) [FiniteFieldData K p q] (m d : Nat),
    1 ≤ m → m ∣ q - 1 → 1 ≤ d →
    (∀ b : Nat, 1 ≤ b → b < d → choose d b % p ≠ 0 → b % m ≠ d % m) →
    InRPPass2F K (m + 1) (monomialF K d)

/-- **T5c (`𝔽_9` Concrete Subgroup-Collapse Separation Witness):**
Over `𝔽_9 = 𝔽_3[i]/(i^2 + 1)`: `x^4 ∈ RP(2, 3)` via `H_2 = {+1, -1}`, `∀ t ≥ 1, x^17 ∉ RP(2, t)`,
and `x^10 ∈ RP(2, 9)`. -/
def T5c_GF9SubgroupCollapseWitness : Prop :=
  InRPPass2F GF9 3 (monomialF GF9 4) ∧
  (∀ t : Nat, 1 ≤ t → ¬ InRPPass2F GF9 t (monomialF GF9 17)) ∧
  InRPPass2F GF9 9 (monomialF GF9 10)

/-- **T6a (Uniform All-`(a, m)` Symmetric `1/m`-Trotter Bounce Closed-Loop Identity):**
Generalizes Vinciguerra Lemma 4.2 (`m = 2`) to all `a ≥ 1, m ≥ 1` and all `CRing R` with `m` invertible. -/
def T6a_TrotterBounceClosedLoop : Prop :=
  ∀ (R : Type) [CRing R] (a m : Nat), 1 ≤ m → ∀ (invM : R), invM * CRing.natCast m = 1 →
    ∀ (x : R) (P : R → R),
      opTrotterNegD a x (opTrotterA a invM x (iterPairAB a invM x (m - 1) P)) = P

/-- **T6b (`x^13 ∈ RP^{pass}_R(4, 6)` — Shatters Open Frontier `O2`!):**
Pure-integer 6-access 4-register passive program with `D_46 = 201553920000000000 = 2^20 * 3^9 * 5^10`
(bad primes strictly `{2, 3, 5}`; valid over `ℚ` and every prime `p ≥ 7`). -/
def T6b_FourReg6CallX13 : Prop :=
  ∀ (R : Type) [CRing R] (invD : R), invD * CRing.intCast 201553920000000000 = 1 →
    Pass4FullProg.accesses (Pass4FullProg.scaleOut invD prog4r_6call_x13) = 6 ∧
    ∀ x o y1 y2 y3 : R,
      Pass4FullProg.exec x (Pass4FullProg.scaleOut invD prog4r_6call_x13) (o, y1, y2, y3) =
        (o + CRing.pow x 13, y1, y2, y3)

/-- **T6c (Exact `r = 4` Sub-`0.70` Exponent Shatter & Unique Global Minimizer `t = 6`):**
`log_13 6 < 7/10 < log_19 8 < 17/24 < log_7 4`, and via `51/73`, `t = 6` uniquely minimizes
`log_{3t - 5} t` over ALL integers `t ≥ 4`. -/
def T6c_FourRegExponentShatter : Prop :=
  (6 ^ 10 < 13 ^ 7) ∧ (19 ^ 7 < 8 ^ 10) ∧ (8 ^ 24 < 19 ^ 17) ∧ (7 ^ 17 < 4 ^ 24) ∧
  (6 ^ 73 < 13 ^ 51) ∧ (∀ t : Nat, 4 ≤ t → t ≠ 6 → (3 * t - 5) ^ 51 < t ^ 73)

/-- **T6d (Five-Register Passive Sub-`0.70` Powering for ALL `N ≥ 1`):**
Literal 5-register passive powering cleanly computing `x^N` in `< 39 * 6^ℓ ≤ 39 * N^{log_13 6}`
(`O(N^{0.69856})`) accesses whenever `D_46`, `12!`, and `(ℓ + 1)!` are invertible in `R`. -/
def T6d_FiveRegPoweringSub070 : Prop :=
  ∀ (R : Type) [CRing R] (N : Nat), 1 ≤ N →
    ∀ (invD46 invFact12 invFactLen : R),
      invD46 * CRing.intCast 201553920000000000 = 1 →
      invFact12 * CRing.natCast (fact 12) = 1 →
      invFactLen * CRing.natCast (fact (baseDigits 13 (by decide) N).length) = 1 →
      ∃ prog : List (Pass5Instr R),
        let ℓ := (baseDigits 13 (by decide) N).length - 1
        13 ^ ℓ ≤ N ∧
        Pass5Prog.accesses prog < 39 * 6 ^ ℓ ∧
        ∀ x o u r1 r2 r3 : R,
          Pass5Prog.exec x prog (o, u, r1, r2, r3) = (o + CRing.pow x N, u, r1, r2, r3)

/-- **T7a (Smooth-Prime Quadratic-Shear Trotter Family on `r = 3` for `t = 6, 8, 10`):**
Pure `deg_w = 2` programs for `x^9, x^13, x^17` with bad primes strictly `{2, 3, 5}` (`t = 6`)
and `{2, 3, 5, 7}` (`t = 8, 10`), eliminating all sporadic bad primes from `v1.1.0`. -/
def T7a_ThreeRegTrotterQuadFamily : Prop :=
  ∀ (R : Type) [CRing R],
    (∀ invD : R, invD * CRing.intCast 9331200000 = 1 →
      Pass3Prog.accesses (Pass3Prog.scaleOut invD prog3r_6call_x9_trotter) = 6 ∧
      ∀ x o u v : R, Pass3Prog.exec x (Pass3Prog.scaleOut invD prog3r_6call_x9_trotter) (o, u, v) =
        (o + CRing.pow x 9, u, v)) ∧
    (∀ invD : R, invD * CRing.intCast 17705420793446400000000 = 1 →
      Pass3Prog.accesses (Pass3Prog.scaleOut invD prog3r_8call_x13_trotter) = 8 ∧
      ∀ x o u v : R, Pass3Prog.exec x (Pass3Prog.scaleOut invD prog3r_8call_x13_trotter) (o, u, v) =
        (o + CRing.pow x 13, u, v)) ∧
    (∀ invD : R, invD * CRing.intCast 1260710773608692286720000000000 = 1 →
      Pass3Prog.accesses (Pass3Prog.scaleOut invD prog3r_10call_x17_trotter) = 10 ∧
      ∀ x o u v : R, Pass3Prog.exec x (Pass3Prog.scaleOut invD prog3r_10call_x17_trotter) (o, u, v) =
        (o + CRing.pow x 17, u, v))

/-- **T7b (Non-Commutative Matrix `A^13` Symmetrization Lifts & `Θ(m^8)` Register Collapse):**
Applies Vinciguerra §4.4's `symLift 13` to both `prog3r_8call_x13_trotter` (`O(m^4)` scalar registers)
and `prog4r_6call_x13` (`O(m^6)` scalar registers, sub-`0.70` exponent!) over ANY non-commutative `RAlg R M`. -/
def T7b_NoncommSymLiftMatrixPow13 : Prop :=
  (∀ m : Nat, 2 * m ^ 2 + (choose (m ^ 2 + 2) 2 - 1) = 3 * m ^ 2 + choose (m ^ 2 + 1) 2) ∧
  ∀ (b : Nat) (R M : Type) [CRing R] [RAlg R M] (invFact13 : R),
    invFact13 * CRing.natCast (fact 13) = 1 →
    ∀ (a : Fin b → R) (e : Fin b → M),
      (∀ (invD8 : R), invD8 * CRing.intCast 17705420793446400000000 = 1 →
        ∀ (o u v : MvFPS b R),
          let prog := Pass3Prog.scaleOut (R := MvFPS b R) (mvConst b invD8) prog3r_8call_x13_trotter
          let res := Pass3Prog.exec (linForm a) prog (o, u, v)
          Pass3Prog.accesses prog = 8 ∧
          symLift 13 invFact13 e res.1 = symLift 13 invFact13 e o + NCRing.pow (linElemM a e) 13 ∧
          res.2 = (u, v)) ∧
      (∀ (invD46 : R), invD46 * CRing.intCast 201553920000000000 = 1 →
        ∀ (o y1 y2 y3 : MvFPS b R),
          let prog := Pass4FullProg.scaleOut (R := MvFPS b R) (mvConst b invD46) prog4r_6call_x13
          let res := Pass4FullProg.exec (linForm a) prog (o, y1, y2, y3)
          Pass4FullProg.accesses prog = 6 ∧
          symLift 13 invFact13 e res.1 = symLift 13 invFact13 e o + NCRing.pow (linElemM a e) 13 ∧
          res.2 = (y1, y2, y3))

/-- **T7c (Tier-1 Non-Commutative Matrix Powering `A^N` for ALL `N ≥ 1` — Upgrades `R3` to Tier-1!):**
Computes `A^N` cleanly inside `R[A] ⊆ Mat m R` in `< 39 * 6^ℓ` recursive calls for every `m, A, N ≥ 1`. -/
def T7c_NoncommMatPoweringAllN : Prop :=
  ∀ (m : Nat) (R : Type) [CRing R] (A : Mat m R) (N : Nat), 1 ≤ N →
    ∀ (invD46 invFact12 invFactLen : R),
      invD46 * CRing.intCast 201553920000000000 = 1 →
      invFact12 * CRing.natCast (fact 12) = 1 →
      invFactLen * CRing.natCast (fact (baseDigits 13 (by decide) N).length) = 1 →
      ∃ prog : List (Pass5Instr (SubalgGen (R := R) A)),
        let ℓ := (baseDigits 13 (by decide) N).length - 1
        13 ^ ℓ ≤ N ∧
        Pass5Prog.accesses prog < 39 * 6 ^ ℓ ∧
        ∀ (o u r1 r2 r3 : SubalgGen (R := R) A),
          let res := Pass5Prog.exec (SubalgGen.genA (R := R) A) prog (o, u, r1, r2, r3)
          res.1.val = o.val + NCRing.pow A N ∧ res.2 = (u, r1, r2, r3)

/-- **T8a (Positive-Characteristic 3-Access Breakdown of Vinciguerra Corollary 3.3.1):**
For EVERY prime `p`, EVERY char-`p` `CRing R`, and ALL `a, b : Nat`, `prog3CallCharP (p^a) (p^b)`
uses strictly **3 registers and 3 input accesses** to cleanly compute `x^(p^a + p^b)`. -/
def T8a_CharPThreeReg3CallFrobeniusSum : Prop :=
  ∀ (R : Type) [CRing R] (p : Nat), IsPrime p → (CRing.natCast p : R) = 0 → ∀ a b : Nat,
    Pass3CharPProg.accesses (prog3CallCharP (R := R) (p ^ a) (p ^ b)) = 3 ∧
    ∀ x o u v : R,
      Pass3CharPProg.exec x (prog3CallCharP (R := R) (p ^ a) (p ^ b)) (o, u, v) =
        (o + CRing.pow x (p ^ a + p ^ b), u, v)

/-- **T8b (Weight-`k` Positive-Characteristic Hypercube Separation):**
On `k + 1` registers, `2 * (2^k - 1)` accesses cleanly compute `x^(∑_{i < k} p^(es i))` over every char-`p` `CRing R`. -/
def T8b_CharPHypercubeWeightK : Prop :=
  ∀ (R : Type) [CRing R] (p : Nat), IsPrime p → (CRing.natCast p : R) = 0 →
    ∀ (k : Nat) (es : Fin k → Nat),
      let prog := hypercubeProgAux (R := R) (fun i => p ^ es i) k (Nat.le_refl k) 1
      HypercubeProg.accesses prog = 2 ^ k * 2 - 2 ∧
      ∀ (x o : R) (w : Fin k → R),
        HypercubeProg.exec x prog (o, w) = (o + CRing.pow x (sumPrimePows p es), w)

/-- **T8c (Machine-Checked Ben-Or–Cleve 1992 3-Register Non-Commutative Catalytic Product):**
Over EVERY `NCRing M`, strictly 3 registers and `4^k` instructions cleanly compute
`R_dst ← R_dst ± (∏_{i < 2^k} x_{offset + i}) * R_ctrl` while restoring the other two registers. -/
def T8c_BenOrCleveThreeRegNCRing : Prop :=
  ∀ (M : Type) [NCRing M] (k : Nat) (dst ctrl aux : Fin 3) (offset : Nat) (pos : Bool),
    dst ≠ ctrl → dst ≠ aux → ctrl ≠ aux →
    (bocProdProg k dst ctrl aux offset pos).length = 4 ^ k ∧
    (∀ op ∈ bocProdProg k dst ctrl aux offset pos, op.isValid) ∧
    ∀ (xs : Nat → M) (st : Fin 3 → M),
      BOC3Prog.exec xs (bocProdProg k dst ctrl aux offset pos) st =
        fun r =>
          if r = dst then
            if pos then st dst + ncRangeProd xs offset (2 ^ k) * st ctrl
            else st dst + -(ncRangeProd xs offset (2 ^ k) * st ctrl)
          else st r

/-- **T9a (Exact Syntactic Reversibility / Unitary Bijection of Catalytic Register Programs):**
Two-sided syntactic inverses for `Pass3Prog`, `Pass4FullProg`, and strictly-valid `CatProg`. -/
def T9a_CatalyticReversibleBijection : Prop :=
  ∀ (R : Type) [CRing R],
    (∀ (x : R) (p : List (Pass3InstrR R)) (st : R × R × R),
      Pass3Prog.exec x (p ++ Pass3Prog.invert p) st = st ∧
      Pass3Prog.exec x (Pass3Prog.invert p ++ p) st = st) ∧
    (∀ (x : R) (p : List (Pass4FullInstrR R)) (st : R × R × R × R),
      Pass4FullProg.exec x (p ++ Pass4FullProg.invert p) st = st ∧
      Pass4FullProg.exec x (Pass4FullProg.invert p ++ p) st = st) ∧
    (∀ (xs : Nat → R) (p : List CatOp), (∀ op ∈ p, op.isStrictValid) → ∀ st : Nat → R,
      CatProg.exec xs (p ++ CatProg.invert p) st = st ∧
      CatProg.exec xs (CatProg.invert p ++ p) st = st)

/-- **T9b (Exact Quantum Catalytic Phase Kickback & Zero Catalyst Entanglement / Decoherence):**
Clean reversible catalytic permutations kick back exact phase `χ(f)` on Fourier eigenstates while
preserving arbitrary pure superpositions `|ψ_cat⟩` and mixed catalytic density operators `ρ_cat`. -/
def T9b_QuantumCatalyticPhaseKickback : Prop :=
  ∀ (R W C : Type) [CRing R] [CRing C] (χ : AddChar R C) (f : R)
    (U U_inv : R × W → R × W),
    (∀ o w, U (o, w) = (o + f, w)) →
    (∀ s, U_inv (U s) = s) →
    (∀ s, U (U_inv s) = s) →
    (∀ (ψ_cat : W → C) (o : R) (w : W),
      applyPermUnitary U_inv (fun p => χ.toFun (-p.1) * ψ_cat p.2) (o, w) =
        χ.toFun f * (χ.toFun (-o) * ψ_cat w)) ∧
    (∀ (ρ_cat : W × W → C) (o o' : R) (w w' : W),
      applyPermDensity U_inv
        (fun p => (χ.toFun (-p.1.1) * χ.toFun p.2.1) * ρ_cat (p.1.2, p.2.2)) ((o, w), (o', w')) =
        (χ.toFun (-o) * χ.toFun o') * ρ_cat (w, w'))

/-- **T9c (Quantum Catalytic Clifford-Hierarchy Separation over `𝔽_2` — Bridge to `pauli-contextuality-atlas`):**
Separates 2-register passive impossibility of `x^3` from 3-register 3-access cubic phase kickback
`(-1)^(x^3)` and zero-ancilla `T4` level-`2^k` diagonal Clifford-hierarchy gates `C^{2^k - 1}Z`. -/
def T9c_QuantumCliffordHierarchySeparation : Prop :=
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
      pauliZChar.toFun (rangeProd xs 0 (2 ^ k)) * (pauliZChar.toFun (-o) * ψ_cat w))

/-! ### `v3.0.0` Frontier Breakthroughs (`T10`–`T13`) -/

/-- **T10a (Exact Characteristic-0 Two-Register Dichotomy — Formal Vinciguerra Theorem 3.5):**
For EVERY characteristic-0 field `K` (`Char0Field K`, including `RatQ = ℚ`), EVERY access budget `t ≥ 1`,
and EVERY univariate polynomial `f ∈ K[x]`, `f ∈ RP^{pass}_K(2, t)` iff every degree `d ≥ 2` with
`f[d] ≠ 0` satisfies `d ≤ t - 1`. -/
def T10a_Char0TwoRegDichotomy : Prop :=
  ∀ (K : Type) [Char0Field K] (t : Nat), 1 ≤ t → ∀ (f : List K),
    InRPPass2K K t f ↔ ∀ d : Nat, 2 ≤ d → f.getD d 0 ≠ 0 → d ≤ t - 1

/-- **T10b (Bi-Directional `K`-Algebra Soundness & Completeness via `FPS (FPS K)`):**
For EVERY commutative ring `K`, `CleanlyComputes2K K prog f` holds iff literal `K`-algebra
execution `Pass2KProg.execAlg` cleanly computes `f` over EVERY commutative `K`-algebra `(R, φ)`. -/
def T10b_Pass2KAlgEquiv : Prop :=
  ∀ (K : Type) [CRing K] (prog : List (Pass2KInstr K)) (f : List K),
    CleanlyComputes2K K prog f ↔
      ∀ (R : Type) [CRing R] (φ : KHom K R) (o u x : R),
        Pass2KProg.execAlg φ x prog (o, u) = (o + evalPolyKAlg φ f x, u)

/-- **T10c (Direct Literal-`K`-Algebra Vinciguerra Theorem 3.5 — Zero Symbolic Intermediates):**
Stated directly on literal `Pass2KProg.execAlg` across all commutative `K`-algebras `(R, φ)` for
every characteristic-0 field `K`, every `t ≥ 1`, and every `f : List K`. -/
def T10c_Char0TwoRegLiteralAlg : Prop :=
  ∀ (K : Type) [Char0Field K] (t : Nat), 1 ≤ t → ∀ (f : List K),
    (∃ prog : List (Pass2KInstr K), Pass2KProg.accesses prog ≤ t ∧
      ∀ (R : Type) [CRing R] (φ : KHom K R) (o u x : R),
        Pass2KProg.execAlg φ x prog (o, u) = (o + evalPolyKAlg φ f x, u)) ↔
      ∀ d : Nat, 2 ≤ d → f.getD d 0 ≠ 0 → d ≤ t - 1

/-- **T11a (Uniform Infinite All-`t` Three-Register Passive Powering in Characteristic `0`):**
Via exact Bombieri–Weyl harmonic-number apolarity, for EVERY characteristic-0 field `K` and
EVERY `t ≥ 5` to infinity, `uniformProg3 K t` makes strictly `t` input accesses and cleanly
computes `x^t` in 3 passive registers. -/
def T11a_UniformThreeRegAllT : Prop :=
  ∀ (K : Type) [Char0Field K] (t : Nat), 5 ≤ t →
    Pass3Prog.accesses (uniformProg3 K t) = t ∧
    ∀ x o u v : K, Pass3Prog.exec x (uniformProg3 K t) (o, u, v) = (o + CRing.pow x t, u, v)

/-- **T11b (Uniform Infinite All-`t` Three-vs.-Two Strict Separation — Partially Resolves `O1`):**
For EVERY characteristic-0 field `K` and EVERY `t ≥ 4` to infinity, `D_{3, K}^{pass}(t) ≥ t > t - 1 = D_{2, K}^{pass}(t)`:
there exists `d ≥ t` (`d = 5` at `t = 4`, `d = t` at `t ≥ 5`) cleanly computable in `t` accesses
with 3 passive registers yet provably impossible in `t` accesses with 2 passive registers. -/
def T11b_ThreeBeatsTwoAllT : Prop :=
  ∀ (K : Type) [Char0Field K] (t : Nat), 4 ≤ t →
    ∃ d : Nat, t ≤ d ∧
      (∃ prog : List (Pass3InstrR K),
        Pass3Prog.accesses prog = t ∧
        ∀ x o u v : K, Pass3Prog.exec x prog (o, u, v) = (o + CRing.pow x d, u, v)) ∧
      ¬ InRPPass2K K t (monomialK d)

/-- **T12a (Sharpened Pure-Integer 4-Register 4-Call `x^7` Valid Over `𝔽_5` & `𝔽_7`):**
Pure-integer antisymmetric Tschirnhaus program `prog4_r4_x7` with scaling constant `D = 486 = 2 * 3^5`
(bad primes strictly `{2, 3}`), sharpening Vinciguerra Thm. 2.3 (`p > 7`) and `T6b` (`p ≥ 7`) down
to every commutative ring where `486` is invertible, including `𝔽_5` and `𝔽_7`. -/
def T12a_FourReg4CallX7CharNe23 : Prop :=
  ∀ (R : Type) [CRing R] (inv486 : R), inv486 * CRing.intCast 486 = 1 →
    Pass4SharpProg.accesses (Pass4SharpIntProg.scaleOut inv486 prog4_r4_x7) = 4 ∧
    ∀ x o u v w : R,
      Pass4SharpProg.exec x (Pass4SharpIntProg.scaleOut inv486 prog4_r4_x7) (o, u, v, w) =
        (o + CRing.pow x 7, u, v, w)

/-- **T12b (Universal Simplex-Centroid Weighted-Homogeneous Barrier & `r = 4` Finite-Window Localization `t ≤ 12`):**
For every positive weight list `ds`, any `t`-vertex weighted-homogeneous passive ansatz satisfying
`wPartTarget ds D ≤ t * wPart ds D` obeys `D ≤ (ds.length + 1) * (t - 1)`. At `r = 4` (`ds = [d1, d2]`),
for every `t ≥ 13`, `D ≤ 3t - 3` and `D^5 < t^7` while `4^7 < 7^5` (`log_D t > 5/7 > log_7 4`). -/
def T12b_WeightedSimplexBarrier : Prop :=
  (∀ (ds : List Nat), (∀ x ∈ ds, 0 < x) → ∀ (t D : Nat), 1 ≤ t →
    wPartTarget ds D ≤ t * wPart ds D → D ≤ (ds.length + 1) * (t - 1)) ∧
  (4 ^ 7 < 7 ^ 5 ∧
    ∀ (d1 d2 t D : Nat), 0 < d1 → 0 < d2 → 13 ≤ t →
      wPartTarget [d1, d2] D ≤ t * wPart [d1, d2] D →
      D ≤ 3 * t - 3 ∧ D ^ 5 < t ^ 7)

/-- **T12c (Complete Pure-`Nat` Trotter-Bounce Optimality Classification for ALL `r ≥ 5, t ≥ 6`):**
Using pure natural-number exponentiation, proves that for EVERY `r ≥ 5` and EVERY `t ≥ 6`, the multi-step
Trotter bounce degree `D(r, t) = (r - 1)t - (2r - 3)` satisfies `log_{D(r,t)} t > log_{2r - 1} 4`,
establishing that `r ∈ {3, 4}` are the unique register counts beating Vinciguerra's 4-call exponent
along the multi-step Trotter bounce curve. -/
def T12c_TrotterOptimalityAllRGe5 : Prop :=
  ∀ (r t : Nat), 5 ≤ r → 6 ≤ t →
    ∃ p q : Nat,
      0 < q ∧
      4 ^ p < t ^ q ∧
      ((r - 1) * t - (2 * r - 3)) ^ q < (2 * r - 1) ^ p

/-- **T13a (General Non-Commutative Cook–Mertz Finite-Difference Identity over Any `NCRing M`):**
For EVERY associative unital non-commutative ring `M`, EVERY pairwise-commuting list `ys : List M`,
and **EVERY arbitrary non-commuting catalytic element `u : M`**, `multiDiffNC ys (·^m) u = 0` for
`m < ys.length` and `multiDiffNC ys (·^ys.length) u = (ys.length)! * listProdNC ys`. -/
def T13a_NoncommCookMertzDiff : Prop :=
  ∀ (M : Type) [NCRing M] (ys : List M),
    (∀ a ∈ ys, ∀ b ∈ ys, a * b = b * a) →
    ∀ u : M,
      (∀ m : Nat, m < ys.length → multiDiffNC ys (fun z => NCRing.pow z m) u = 0) ∧
      multiDiffNC ys (fun z => NCRing.pow z ys.length) u =
        NCRing.natCast (fact ys.length) * listProdNC ys

/-- **T13b (True Non-Commuting-Catalyst `O(m^4)`-Scalar Matrix Powering `A^N` for ALL `m ≥ 1, N ≥ 1`):**
Removes `v2.0.0` `T7c`'s `SubalgGen A` commuting-catalyst restriction! Over ANY `CRing R` where
`D_8 = 2^23 * 3^8 * 5^8 * 7^7`, `13!`, and `(ℓ + 1)!` are invertible, constructs a literal 4-slot
passive matrix program on `(O, U, W, V)` (`3 * m^2 + C(m^2 + 1, 2)` scalars, `O` strictly passive)
with `3 * accesses < 104 * 8^ℓ` (`O(N^{log_13 8})`) cleanly computing `O ← O + A^N` for **EVERY
arbitrary non-commuting catalytic triple `(O, U, W : Mat m R)` and `V : Sym2Vec R (m * m)`**. -/
def T13b_TrueNoncommMatPowNQuad : Prop :=
  ∀ (m : Nat) (hm : 0 < m) (R : Type) [CRing R] (N : Nat), 1 ≤ N →
    ∀ (invD8 invFact13 invFactLen : R),
      invD8 * CRing.intCast 17705420793446400000000 = 1 →
      invFact13 * CRing.natCast (fact 13) = 1 →
      invFactLen * CRing.natCast (fact (baseDigits 13 (by decide) N).length) = 1 →
      ∃ prog : List (MatPass4Instr m R),
        let ℓ := (baseDigits 13 (by decide) N).length - 1
        13 ^ ℓ ≤ N ∧
        3 * MatPass4Prog.accesses prog < 104 * 8 ^ ℓ ∧
        (upperPairs (m * m)).length = choose (m * m + 1) 2 ∧
        ∀ (A O U W : Mat m R) (V : Sym2Vec R (m * m)),
          MatPass4Prog.exec hm A prog (O, U, W, V) = (O + NCRing.pow A N, U, W, V)

end

end Catalytic.Challenge
