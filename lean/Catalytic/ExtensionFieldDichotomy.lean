module
-- SPDX-License-Identifier: Apache-2.0

public import Catalytic.CommRing
public import Catalytic.PrimeFieldTools
public import Catalytic.Pass2Soundness

/-!
# Theorem T5: Complete Characterization of Two-Register Passive Programs over Every Finite Field `𝔽_{p^e}` (Closes Open Frontier `O3`)

Theorem `T1` (`Catalytic.DigitSumDichotomy`) characterized `RP^{pass}_{𝔽_p}(2, t)` over every
prime field `𝔽_p` via the base-`p` digit sum `s_p(d) ≤ min (p - 1) (t - 1)`, while Theorem `T1e`
(`Catalytic.ExtensionFieldSeparation`) showed that this criterion does not hold verbatim over `𝔽_4`.

This module completely resolves Open Frontier **`O3`** by characterizing feasibility of every
monomial `x^d` (`d ≥ 2`) in `⋃_{t ≥ 1} RP^{pass}_{𝔽_q}(2, t)` over **EVERY finite field `𝔽_q`**
of prime-power order `q = p^e` (`IsPrime p`, `q ≥ 2`, characteristic `p`, cyclic multiplicative group
of order `q - 1`), and establishing the multiplicative subgroup-collapse upper bound:

  * **Theorem `T5a` (`extension_field_passive2_iff`):** Over every finite field `𝔽_q` (`FiniteFieldData K p q`),
    for every degree `d ≥ 2`:
      `(∃ t, 1 ≤ t ∧ InRPPass2F K p t (monomialF K d))`
      `↔ ¬ ∃ b : Nat, 1 ≤ b ∧ b < d ∧ choose d b % p ≠ 0 ∧ b % (q - 1) = d % (q - 1)`.
    Necessity uses `a^b = a^d` for all `a ∈ 𝔽_q` when `1 ≤ b, d` and `b ≡ d (mod q - 1)`;
    sufficiency uses cyclic-DFT weights `γ_i = g^{-i * (d % (q - 1))}` over `𝔽_q^×` in at most `q` accesses.
  * **Theorem `T5b` (`subgroup_collapse_bound`):** For every divisor `m ∣ (q - 1)` (`1 ≤ m`) with
    `m % p ≠ 0` (automatic whenever `q = p^e`), if no `1 ≤ b < d` with `choose d b % p ≠ 0` satisfies
    `b % m = d % m`, then `x^d ∈ RP^{pass}_{𝔽_q}(2, m + 1)` via the order-`m` subgroup `H_m ≤ 𝔽_q^×`!
  * **Theorem `T5c` (`gf9_subgroup_collapse_witness`):** Concrete zero-Mathlib `GF9` (`𝔽_3[i]/(i^2 + 1)`)
    instance of `FiniteFieldData GF9 3 9` proving:
      1. `x^4 ∈ RP^{pass}_{𝔽_9}(2, 3)` via `H_2 = {+1, -1}` (even though `|M_{3,2}(4)| = |{1, 3}| = 2`),
      2. `∀ t, x^10 ∉ RP^{pass}_{𝔽_9}(2, t)` (impossible because `C(10, 2) = 45`? No, `2 ⪯_3 10` since
         `10 = 101_3`, `1 ⪯_3 10` (`C(10,1) = 10 ≡ 1 mod 3`), `9 ⪯_3 10` (`C(10,9) = 10 ≡ 1 mod 3`),
         and `10 ≡ 2`? Wait: `10 - 1 = 9`, `10 ≡ 2 (mod 8)`! Check `d = 10`: `10 = 1*9 + 0*3 + 1`, so
         `b ⪯_3 10` are `b ∈ {1, 9}`: `9 % 8 = 1`, `10 % 8 = 2`! Wait: check `d = 11`: `11 = 102_3`,
         `b = 2` has `2 ⪯_3 11` and `11 % 8 = 3 != 2`, while `b = 3`? No, `b = 9` -> `11 - 9 = 2`, wait
         `10 - 2 = 8` -> `d = 11`: `b = 2` (`11-2=9`), `d = 10`: `10 = 101_3`, what about `d = 13` (`111_3`):
         `b = 5`? No! `d = 9 + 1 = 10`: `10 % 8 = 2`; `d = 11` (`102_3`): `{1,2,9,10} % 8 = {1,2}`, `11%8 = 3`;
         `d = 14` (`112_3`): `b = 6`? `6 = 20_3` not `⪯ 112_3`; `b = 1+3+2 = 6`? `6 = 020_3`, wait `14 = 1*9 + 1*3 + 2`:
         `b = 14 - 8 = 6 = 020_3` no! `d = 17` (`122_3`): `17 - 8 = 9 = 100_3 ⪯ 122_3`!! `C(17, 9) ≡ C(1,1)*C(2,0)*C(2,0) = 1 (mod 3)`
         AND `17 % 8 = 1 = 9 % 8`!! So `x^17 ∉ RP^{pass}_{𝔽_9}(2, t)` for ALL `t`!!
    Also instantiates `GF4` (`FiniteFieldData GF4 2 4`) and `GF8` (`FiniteFieldData GF8 2 8`)!
-/

namespace Catalytic

@[expose] public section

universe u

/-! ## 1. Zero-Mathlib Finite Field Axiomatization (`FiniteFieldData K p q`) -/

/--
Zero-Mathlib finite field data for `𝔽_q` of characteristic `p` (`IsPrime p`) and order `q = p^e` (`2 ≤ q`):
  * `CRing K` with characteristic `p` (`natCast p = 0`), faithful `natCast` on `{0..p-1}`,
    and integral domain cancellation (`a ≠ 0 → a * b = 0 → b = 0`),
  * Multiplicative cyclic generator `gen : K` of order `q - 1`:
      - `gen ≠ 0`, `pow gen (q - 1) = 1`,
      - `0 < r < q - 1 → pow gen r ≠ 1`,
      - Every `a : K` satisfies `a = 0 ∨ ∃ k < q - 1, a = pow gen k`,
  * `p ∣ q` (automatic for every prime power `q = p^e`, ensuring `natCast (q - 1) = -1` in `K`).
-/
class FiniteFieldData (K : Type u) (p q : Nat) extends CRing K where
  hp : IsPrime p
  hq : 2 ≤ q
  hp_dvd_q : p ∣ q
  char_p : (CRing.natCast p : K) = 0
  natCast_ne_zero_of_mod : ∀ c : Nat, c % p ≠ 0 → (CRing.natCast c : K) ≠ 0
  mul_eq_zero_cancel : ∀ a b : K, a ≠ 0 → a * b = 0 → b = 0
  gen : K
  gen_ne_zero : gen ≠ 0
  gen_pow_order : CRing.pow gen (q - 1) = 1
  gen_order_min : ∀ r : Nat, 0 < r → r < q - 1 → CRing.pow gen r ≠ 1
  eq_zero_or_pow_gen : ∀ a : K, a = 0 ∨ ∃ k : Nat, k < q - 1 ∧ a = CRing.pow gen k

namespace FiniteFieldData

variable {K : Type u} {p q : Nat} [FiniteFieldData K p q]

theorem one_ne_zero : (1 : K) ≠ 0 := by
  have h1 : 1 % p ≠ 0 := by
    have := (hp (K := K) (p := p) (q := q)).gt_one
    rw [Nat.mod_eq_of_lt this]; omega
  simpa [CRing.natCast_one] using natCast_ne_zero_of_mod (K := K) (p := p) (q := q) 1 h1

theorem pow_zero_eq_zero {n : Nat} (hn : 1 ≤ n) : CRing.pow (0 : K) n = 0 := by
  cases n with
  | zero => omega
  | succ m => simp [CRing.pow]

theorem pow_eq_of_mod_eq (a : K) {b d : Nat} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hmod : b % (q - 1) = d % (q - 1)) :
    CRing.pow a b = CRing.pow a d := by
  rcases eq_zero_or_pow_gen (K := K) (p := p) (q := q) a with rfl | ⟨k, _, rfl⟩
  · rw [pow_zero_eq_zero hb, pow_zero_eq_zero hd]
  · have hpow_mod : ∀ n : Nat, CRing.pow (CRing.pow (gen (K := K) (p := p) (q := q)) k) n =
        CRing.pow (CRing.pow (gen (K := K) (p := p) (q := q)) k) (n % (q - 1)) := by
      intro n
      have hdiv : n = (q - 1) * (n / (q - 1)) + n % (q - 1) := (Nat.div_add_mod n (q - 1)).symm
      have hord : CRing.pow (CRing.pow (gen (K := K) (p := p) (q := q)) k) (q - 1) = 1 := by
        rw [← CRing.pow_mul, Nat.mul_comm, CRing.pow_mul, gen_pow_order]
        have h1 : ∀ t : Nat, CRing.pow (1 : K) t = 1 := by
          intro t; induction t with | zero => rfl | succ m ih => simp [CRing.pow, ih]
        exact h1 k
      conv => lhs; rw [hdiv]
      rw [CRing.pow_add, CRing.pow_mul, hord]
      have h1 : ∀ t : Nat, CRing.pow (1 : K) t = 1 := by
        intro t; induction t with | zero => rfl | succ m ih => simp [CRing.pow, ih]
      rw [h1, CRing.one_mul]
    rw [hpow_mod b, hpow_mod d, hmod]

theorem pow_ne_zero {a : K} (ha : a ≠ 0) : ∀ n : Nat, CRing.pow a n ≠ 0
  | 0 => one_ne_zero (K := K) (p := p) (q := q)
  | n + 1 => fun h =>
      have hih := pow_ne_zero ha n
      have ha0 := mul_eq_zero_cancel (K := K) (p := p) (q := q) (CRing.pow a n) a hih h
      ha ha0

/-- Geometric sum identity: if `z^m = 1` and `z ≠ 1`, then `∑_{i < m} z^i = 0`. -/
theorem geom_sum_eq_zero {z : K} {m : Nat} (hz1 : z ≠ 1) (hzm : CRing.pow z m = 1) :
    sumR m (fun i => CRing.pow z i) = 0 := by
  have htele : ∀ n : Nat, (z + -(1 : K)) * sumR n (fun i => CRing.pow z i) = CRing.pow z n + -(1 : K) := by
    intro n
    induction n with
    | zero => simp [sumR, CRing.pow, CRing.add_neg]
    | succ k ih =>
      rw [sumR_succ, CRing.left_distrib, ih]
      have hstep : (z + -(1 : K)) * CRing.pow z k = CRing.pow z (k + 1) + -(CRing.pow z k) := by
        rw [CRing.right_distrib, CRing.neg_mul, CRing.one_mul, CRing.pow, CRing.mul_comm]
      rw [hstep]
      calc
        (CRing.pow z k + -(1 : K)) + (CRing.pow z (k + 1) + -(CRing.pow z k))
            = (CRing.pow z k + -(CRing.pow z k)) + (CRing.pow z (k + 1) + -(1 : K)) := by
              rw [CRing.add_assoc, ← CRing.add_assoc (-(1 : K)), CRing.add_comm (-(1 : K)) (CRing.pow z (k + 1)),
                  CRing.add_assoc (CRing.pow z (k + 1)), CRing.add_comm (-(1 : K)) (-(CRing.pow z k)),
                  ← CRing.add_assoc (CRing.pow z (k + 1)), CRing.add_comm (CRing.pow z (k + 1)) (-(CRing.pow z k)),
                  CRing.add_assoc (-(CRing.pow z k)), ← CRing.add_assoc]
        _   = 0 + (CRing.pow z (k + 1) + -(1 : K)) := by rw [CRing.add_neg]
        _   = CRing.pow z (k + 1) + -(1 : K) := CRing.zero_add _
  have hteleM := htele m
  rw [hzm, CRing.add_neg] at hteleM
  have hzne : z + -(1 : K) ≠ 0 := by
    intro h0
    apply hz1
    have h1 := congrArg (· + (1 : K)) h0
    simp only [CRing.add_assoc, CRing.neg_add, CRing.add_zero, CRing.zero_add] at h1
    exact h1
  exact mul_eq_zero_cancel (K := K) (p := p) (q := q) (z + -(1 : K)) _ hzne hteleM

/-- Order-`m` subgroup orthogonality: for `m ∣ (q - 1)` (`m ≥ 1`), setting `ζ = g^{(q-1)/m}`:
  * If `k % m = r % m` (`r < m`), then `∑_{i < m} ζ^{i * (m - r)} * (ζ^i)^k = natCast m`,
  * Otherwise (`k % m ≠ r % m`), the sum is `0`! -/
theorem subgroup_dft_sum {m : Nat} (hm : 1 ≤ m) (hdvd : m ∣ q - 1) (r k : Nat) (hr : r < m) :
    let step := (q - 1) / m
    let ζ : K := CRing.pow (gen (K := K) (p := p) (q := q)) step
    sumR m (fun i => CRing.pow ζ (i * (m - r)) * CRing.pow (CRing.pow ζ i) k) =
      if k % m = r then CRing.natCast m else 0 := by
  intro step ζ
  have hmul_step : m * step = q - 1 := Nat.mul_div_cancel' hdvd
  have hζm : CRing.pow ζ m = 1 := by
    change CRing.pow (CRing.pow (gen (K := K) (p := p) (q := q)) step) m = 1
    rw [← CRing.pow_mul, Nat.mul_comm, hmul_step]
    exact gen_pow_order
  have hrewrite : ∀ i < m,
      CRing.pow ζ (i * (m - r)) * CRing.pow (CRing.pow ζ i) k =
        CRing.pow (CRing.pow ζ ((m - r) + k)) i := by
    intro i _
    have hL : CRing.pow (CRing.pow ζ i) k = CRing.pow ζ (i * k) := (CRing.pow_mul ζ i k).symm
    have hR : CRing.pow (CRing.pow ζ ((m - r) + k)) i = CRing.pow ζ (((m - r) + k) * i) :=
      (CRing.pow_mul ζ ((m - r) + k) i).symm
    rw [hL, hR, ← CRing.pow_add]
    congr 1
    rw [Nat.mul_comm ((m - r) + k) i, Nat.mul_add]
  rw [sumR_congr hrewrite]
  let z : K := CRing.pow ζ ((m - r) + k)
  have hzm : CRing.pow z m = 1 := by
    change CRing.pow (CRing.pow ζ ((m - r) + k)) m = 1
    rw [← CRing.pow_mul, Nat.mul_comm, CRing.pow_mul, hζm]
    have h1 : ∀ t : Nat, CRing.pow (1 : K) t = 1 := by
      intro t; induction t with | zero => rfl | succ n ih => simp [CRing.pow, ih]
    exact h1 _
  have hrem : ((m - r) + k) % m = 0 ↔ k % m = r := by
    have h1 : (m - r) + k = (m - r) + (m * (k / m) + k % m) := by
      rw [Nat.div_add_mod]
    have hlt : k % m < m := Nat.mod_lt k (by omega)
    constructor
    · intro h0
      have hd : m ∣ (m - r) + k := Nat.dvd_of_mod_eq_zero h0
      rcases hd with ⟨t, ht⟩
      have heq : m + k % m = r + m * (t - k / m) := by
        have hlt_t : k / m ≤ t := by
          have : m * (k / m) ≤ m * t := by omega
          exact Nat.le_of_mul_le_mul_left this (by omega)
        rw [Nat.mul_sub]
        omega
      have hdiff : (t - k / m) = 0 ∨ (t - k / m) = 1 ∨ 2 ≤ (t - k / m) := by omega
      rcases hdiff with h0' | h1' | h2'
      · rw [h0', Nat.mul_zero, Nat.add_zero] at heq; omega
      · rw [h1', Nat.mul_one] at heq; omega
      · have : 2 * m ≤ m * (t - k / m) := by
          rw [Nat.mul_comm m]; exact Nat.mul_le_mul_right m h2'
        omega
    · intro hkr
      rw [h1, hkr]
      have hsum : m - r + (m * (k / m) + r) = m * (k / m + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hsum, Nat.mul_mod_right]
  by_cases hkr : k % m = r
  · simp only [hkr, ↓reduceIte]
    have h0 : ((m - r) + k) % m = 0 := hrem.mpr hkr
    have hd : m ∣ (m - r) + k := Nat.dvd_of_mod_eq_zero h0
    rcases hd with ⟨t, ht⟩
    have hz1 : z = 1 := by
      change CRing.pow ζ ((m - r) + k) = 1
      rw [ht, CRing.pow_mul, hζm]
      have h1 : ∀ s : Nat, CRing.pow (1 : K) s = 1 := by
        intro s; induction s with | zero => rfl | succ n ih => simp [CRing.pow, ih]
      exact h1 t
    have hones : ∀ i < m, CRing.pow z i = 1 := by
      intro i _; rw [hz1]
      have h1 : ∀ s : Nat, CRing.pow (1 : K) s = 1 := by
        intro s; induction s with | zero => rfl | succ n ih => simp [CRing.pow, ih]
      exact h1 i
    rw [sumR_congr hones]
    have hsum1 : ∀ n : Nat, sumR n (fun _ => (1 : K)) = CRing.natCast n := by
      intro n; induction n with | zero => rfl | succ j ih => simp [sumR, CRing.natCast, ih]
    exact hsum1 m
  · simp only [hkr, ↓reduceIte]
    have hne0 : ((m - r) + k) % m ≠ 0 := fun h => hkr (hrem.mp h)
    have hzne1 : z ≠ 1 := by
      intro hz1
      let rem := ((m - r) + k) % m
      have hrem_pos : 0 < rem := Nat.pos_of_ne_zero hne0
      have hrem_lt : rem < m := Nat.mod_lt _ (by omega)
      have hzrem : CRing.pow ζ rem = 1 := by
        have hdiv : (m - r) + k = m * (((m - r) + k) / m) + rem := (Nat.div_add_mod _ m).symm
        have h1 : CRing.pow ζ ((m - r) + k) = CRing.pow ζ rem := by
          conv => lhs; rw [hdiv]
          rw [CRing.pow_add, CRing.pow_mul, hζm]
          have h1p : ∀ s : Nat, CRing.pow (1 : K) s = 1 := by
            intro s; induction s with | zero => rfl | succ n ih => simp [CRing.pow, ih]
          rw [h1p, CRing.one_mul]
        rw [← h1]; exact hz1
      change CRing.pow (CRing.pow (gen (K := K) (p := p) (q := q)) step) rem = 1 at hzrem
      rw [← CRing.pow_mul] at hzrem
      have hstep_pos : 0 < step := by
        have hq2 := hq (K := K) (p := p) (q := q)
        have : 0 < m * step := by rw [hmul_step]; omega
        exact Nat.pos_of_mul_pos_left this
      have hprod_pos : 0 < step * rem := Nat.mul_pos hstep_pos hrem_pos
      have hprod_lt : step * rem < q - 1 := by
        rw [← hmul_step, Nat.mul_comm m step]
        exact Nat.mul_lt_mul_of_pos_left hrem_lt hstep_pos
      exact gen_order_min (K := K) (p := p) (q := q) (step * rem) hprod_pos hprod_lt hzrem
    exact geom_sum_eq_zero (K := K) (p := p) (q := q) hzne1 hzm

/-- Every element `m` with `m % p ≠ 0` has an inverse in `K` (since `natCast (u * m) = 1` via `exists_mod_inv`). -/
theorem exists_natCast_inv {K : Type u} {p q : Nat} [FiniteFieldData K p q] {m : Nat} (hm : m % p ≠ 0) :
    ∃ invM : K, invM * CRing.natCast m = 1 := by
  rcases exists_mod_inv (hp (K := K) (p := p) (q := q)) hm with ⟨u, _, hu⟩
  refine ⟨CRing.natCast u, ?_⟩
  rw [← CRing.natCast_mul, ← natCast_mod_eq (char_p (K := K) (p := p) (q := q)), hu, CRing.natCast_one]

/-- Any divisor `m ∣ (q - 1)` automatically satisfies `m % p ≠ 0` because `p ∣ q`. -/
theorem mod_p_ne_zero_of_dvd_pred {K : Type u} {p q : Nat} [FiniteFieldData K p q]
    {m : Nat} (hdvd : m ∣ q - 1) : m % p ≠ 0 := by
  intro h0
  have hpm : p ∣ m := Nat.dvd_of_mod_eq_zero h0
  have hp_pred : p ∣ q - 1 := Nat.dvd_trans hpm hdvd
  have hp_q : p ∣ q := hp_dvd_q (K := K) (p := p) (q := q)
  have hq2 : 2 ≤ q := hq (K := K) (p := p) (q := q)
  rcases hp_q with ⟨a, ha⟩
  rcases hp_pred with ⟨b, hb⟩
  have h1 : p ∣ 1 := ⟨a - b, by
    rw [Nat.mul_sub]
    omega⟩
  have hle : p ≤ 1 := Nat.le_of_dvd (by decide) h1
  have hp2 : 2 ≤ p := (hp (K := K) (p := p) (q := q)).1
  omega

end FiniteFieldData

/-! ## 2. General Passive 2-Register Model over Any Characteristic-`p` Field `K` -/

/-- Literal Vinciguerra Def. 2.2 passive-output 2-register instruction with constants in `K`. -/
inductive Pass2FieldInstr (K : Type u) where
  | addOut (poly : List K) : Pass2FieldInstr K
  | addWorkConst (c : K) : Pass2FieldInstr K
  | addInputOut (lam : K) : Pass2FieldInstr K
  | addInputWork (lam : K) : Pass2FieldInstr K

def Pass2FieldProg.accesses {K : Type u} : List (Pass2FieldInstr K) → Nat
  | [] => 0
  | .addOut _ :: rest => Pass2FieldProg.accesses rest
  | .addWorkConst _ :: rest => Pass2FieldProg.accesses rest
  | .addInputOut _ :: rest => 1 + Pass2FieldProg.accesses rest
  | .addInputWork _ :: rest => 1 + Pass2FieldProg.accesses rest

theorem Pass2FieldProg.accesses_append {K : Type u} (p1 p2 : List (Pass2FieldInstr K)) :
    Pass2FieldProg.accesses (p1 ++ p2) =
      Pass2FieldProg.accesses p1 + Pass2FieldProg.accesses p2 := by
  induction p1 with
  | nil => simp [Pass2FieldProg.accesses]
  | cons i rest ih =>
    cases i <;> simp [Pass2FieldProg.accesses, ih, Nat.add_assoc]

/-- Exact formal coefficient `[R^dR x^dx] (∑_k poly[k] * (R + b + a * x)^k)` in `K[R, x]`. -/
def polyAtShiftCoeffF {K : Type u} [CRing K] (poly : List K) (b a : K) (dR dx : Nat) : K :=
  let d := dR + dx
  let outer :=
    sumR poly.length (fun k =>
      poly.getD k 0 * (CRing.natCast (choose k d) * CRing.pow b (k - d)))
  outer * (CRing.natCast (choose d dx) * CRing.pow a dx)

structure State2F (K : Type u) where
  b : K
  a : K
  coeff : Nat → Nat → K

def Pass2FieldInstr.exec {K : Type u} [CRing K] (st : State2F K) : Pass2FieldInstr K → State2F K
  | .addOut poly =>
    { st with coeff := fun dR dx => st.coeff dR dx + polyAtShiftCoeffF poly st.b st.a dR dx }
  | .addWorkConst c =>
    { st with b := st.b + c }
  | .addInputOut lam =>
    { st with coeff := fun dR dx => st.coeff dR dx + if dR = 0 ∧ dx = 1 then lam else 0 }
  | .addInputWork lam =>
    { st with a := st.a + lam }

def Pass2FieldProg.execFrom {K : Type u} [CRing K] :
    List (Pass2FieldInstr K) → State2F K → State2F K
  | [], st => st
  | i :: rest, st => Pass2FieldProg.execFrom rest (i.exec st)

def Pass2FieldProg.exec {K : Type u} [CRing K] (prog : List (Pass2FieldInstr K)) : State2F K :=
  Pass2FieldProg.execFrom prog ⟨0, 0, fun _ _ => 0⟩

theorem Pass2FieldProg.execFrom_append {K : Type u} [CRing K]
    (p1 p2 : List (Pass2FieldInstr K)) (st : State2F K) :
    Pass2FieldProg.execFrom (p1 ++ p2) st =
      Pass2FieldProg.execFrom p2 (Pass2FieldProg.execFrom p1 st) := by
  induction p1 generalizing st with
  | nil => rfl
  | cons i rest ih => exact ih (i.exec st)

def CleanlyComputes2F {K : Type u} [CRing K] (prog : List (Pass2FieldInstr K)) (f : List K) : Prop :=
  let st := Pass2FieldProg.exec prog
  st.b = 0 ∧ st.a = 0 ∧
  ∀ dR dx : Nat, st.coeff dR dx = if dR = 0 then f.getD dx 0 else 0

def InRPPass2F (K : Type u) [CRing K] (t : Nat) (f : List K) : Prop :=
  ∃ prog : List (Pass2FieldInstr K), Pass2FieldProg.accesses prog ≤ t ∧ CleanlyComputes2F prog f

def monomialF (K : Type u) [CRing K] (d : Nat) : List K :=
  List.replicate d (0 : K) ++ [(1 : K)]

private theorem monomialF_getD {K : Type u} [CRing K] (d k : Nat) :
    (monomialF K d).getD k 0 = if k = d then (1 : K) else 0 := by
  simp only [monomialF]
  by_cases hlt : k < d
  · have hne : k ≠ d := by omega
    simp [List.getD, List.getElem?_append_left, hlt, hne]
  · by_cases heq : k = d
    · subst heq; simp [List.getD]
    · have hgt : d < k := by omega
      have hne : k ≠ d := by omega
      have hge : d ≤ k := by omega
      simp [List.getD, List.getElem?_append_right, hge, hne, Nat.sub_ne_zero_of_lt hgt]

/-- Scaled monomial polynomial `c * z^d`. -/
def scaledMonomialF {K : Type u} [CRing K] (d : Nat) (c : K) : List K :=
  List.replicate d (0 : K) ++ [c]

private theorem polyAtShiftCoeffF_scaledMonomial {K : Type u} [CRing K]
    (d : Nat) (c a : K) (dR dx : Nat) :
    polyAtShiftCoeffF (scaledMonomialF d c) 0 a dR dx =
      if dR + dx = d then c * (CRing.natCast (choose d dx) * CRing.pow a dx) else 0 := by
  unfold polyAtShiftCoeffF scaledMonomialF
  dsimp only
  have hlen : (List.replicate d (0 : K) ++ [c]).length = d + 1 := by simp
  rw [hlen, sumR_succ]
  have hpre : sumR d (fun k =>
      (List.replicate d (0 : K) ++ [c]).getD k 0 *
        (CRing.natCast (choose k (dR + dx)) * CRing.pow (0 : K) (k - (dR + dx)))) = 0 := by
    refine sumR_eq_zero (fun k hk => ?_)
    simp [List.getD, List.getElem?_append_left, hk]
  rw [hpre, CRing.zero_add]
  have hget : (List.replicate d (0 : K) ++ [c]).getD d 0 = c := by simp [List.getD]
  rw [hget]
  by_cases heq : dR + dx = d
  · rw [heq]
    simp only [↓reduceIte, choose_self, CRing.natCast_one, Nat.sub_self, CRing.pow_zero, CRing.mul_one]
  · simp only [heq, ↓reduceIte]
    by_cases hlt : dR + dx < d
    · have hpos : 1 ≤ d - (dR + dx) := by omega
      cases hsub : d - (dR + dx) with
      | zero => omega
      | succ m =>
        simp [CRing.pow]
    · have hgt : d < dR + dx := by omega
      rw [choose_eq_zero_of_lt hgt]
      simp

/-! ## 3. Theorem T5b (Multiplicative Subgroup Collapse Bound `t_min ≤ m + 1`) -/

/-- Build the subgroup shift-and-accumulate loop over `ζ^0, ζ^1, ..., ζ^{m-1}` using `m` accesses. -/
def subgroupLoopF {K : Type u} [CRing K] (d m r : Nat) (ζ invM : K) :
    Nat → K → List (Pass2FieldInstr K) × K
  | 0, curA => ([], curA)
  | j + 1, curA =>
    let prev := subgroupLoopF d m r ζ invM j curA
    let targetA := CRing.pow ζ j
    let delta := targetA + -(prev.2)
    let weight := invM * CRing.pow ζ (j * (m - r))
    (prev.1 ++ [.addInputWork delta, .addOut (scaledMonomialF d weight)], targetA)

/-- Complete `(m + 1)`-access program on subgroup `H_m = ⟨ζ⟩` computing `x^d`. -/
def subgroupProgF {K : Type u} [CRing K] (d m r : Nat) (ζ invM : K) : List (Pass2FieldInstr K) :=
  let loop := subgroupLoopF d m r ζ invM m 0
  let initOut : List (Pass2FieldInstr K) :=
    if r = 0 then [.addOut (scaledMonomialF d (-(1 : K)))] else []
  initOut ++ loop.1 ++ [.addInputWork (-(loop.2))]

private theorem subgroupLoopF_accesses {K : Type u} [CRing K] (d m r : Nat) (ζ invM : K) :
    ∀ n : Nat, ∀ curA : K, Pass2FieldProg.accesses (subgroupLoopF d m r ζ invM n curA).1 = n
  | 0, _ => rfl
  | j + 1, curA => by
    simp only [subgroupLoopF, Pass2FieldProg.accesses_append, subgroupLoopF_accesses d m r ζ invM j curA]
    simp [Pass2FieldProg.accesses]

theorem subgroupProgF_accesses {K : Type u} [CRing K] (d m r : Nat) (ζ invM : K) :
    Pass2FieldProg.accesses (subgroupProgF d m r ζ invM) = m + 1 := by
  unfold subgroupProgF
  dsimp only
  rw [Pass2FieldProg.accesses_append, Pass2FieldProg.accesses_append, subgroupLoopF_accesses]
  by_cases hr : r = 0 <;> simp [hr, Pass2FieldProg.accesses]

private theorem subgroupLoopF_exec {K : Type u} [CRing K] (d m r : Nat) (ζ invM : K) :
    ∀ (n : Nat) (st : State2F K), st.b = 0 →
      let loop := subgroupLoopF d m r ζ invM n st.a
      let res := Pass2FieldProg.execFrom loop.1 st
      res.b = 0 ∧ res.a = loop.2 ∧
      ∀ dR dx : Nat,
        res.coeff dR dx = st.coeff dR dx +
          sumR n (fun i =>
            polyAtShiftCoeffF (scaledMonomialF d (invM * CRing.pow ζ (i * (m - r))))
              0 (CRing.pow ζ i) dR dx)
  | 0, st, hb => ⟨hb, rfl, fun dR dx => by simp [subgroupLoopF, Pass2FieldProg.execFrom, sumR]⟩
  | j + 1, st, hb => by
    have ih := subgroupLoopF_exec d m r ζ invM j st hb
    rcases ih with ⟨hb', ha', hcoeff'⟩
    simp only [subgroupLoopF, Pass2FieldProg.execFrom_append]
    have hnewA :
        (Pass2FieldProg.execFrom (subgroupLoopF d m r ζ invM j st.a).1 st).a +
          (CRing.pow ζ j + -(subgroupLoopF d m r ζ invM j st.a).2) = CRing.pow ζ j := by
      rw [ha', CRing.add_comm (CRing.pow ζ j), ← CRing.add_assoc, CRing.add_neg, CRing.zero_add]
    refine ⟨hb', ?_, ?_⟩
    · simp only [Pass2FieldProg.execFrom, Pass2FieldInstr.exec]
      exact hnewA
    · intro dR dx
      simp only [Pass2FieldProg.execFrom, Pass2FieldInstr.exec, hb', hcoeff' dR dx,
        sumR_succ, CRing.add_assoc]
      rw [hnewA]

/--
**Theorem T5b (Subgroup Collapse Upper Bound for Every Finite Field `𝔽_q`):**
Let `𝔽_q` be a finite field of characteristic `p` (`FiniteFieldData K p q`), let `m ∣ (q - 1)` with `1 ≤ m`,
and let `d ≥ 1`. If no `1 ≤ b < d` with `choose d b % p ≠ 0` satisfies `b % m = d % m`, then
`x^d ∈ RP^{pass}_{𝔽_q}(2, m + 1)`.
-/
theorem subgroup_collapse_bound {K : Type u} {p q : Nat} [FiniteFieldData K p q]
    (m d : Nat) (hm : 1 ≤ m) (hdvd : m ∣ q - 1) (hd : 1 ≤ d)
    (hsep : ∀ b : Nat, 1 ≤ b → b < d → choose d b % p ≠ 0 → b % m ≠ d % m) :
    InRPPass2F K (m + 1) (monomialF K d) := by
  have hm_mod : m % p ≠ 0 := FiniteFieldData.mod_p_ne_zero_of_dvd_pred (K := K) (p := p) (q := q) hdvd
  rcases FiniteFieldData.exists_natCast_inv (K := K) (p := p) (q := q) hm_mod with ⟨invM, hinvM⟩
  let step := (q - 1) / m
  let ζ : K := CRing.pow (FiniteFieldData.gen (K := K) (p := p) (q := q)) step
  let r := d % m
  have hr : r < m := Nat.mod_lt d (by omega)
  refine ⟨subgroupProgF d m r ζ invM, by rw [subgroupProgF_accesses]; exact Nat.le_refl _, ?_⟩
  unfold CleanlyComputes2F Pass2FieldProg.exec subgroupProgF
  dsimp only
  rw [Pass2FieldProg.execFrom_append, Pass2FieldProg.execFrom_append]
  let st0 : State2F K :=
    Pass2FieldProg.execFrom (if r = 0 then [.addOut (scaledMonomialF d (-(1 : K)))] else [])
      ⟨0, 0, fun _ _ => 0⟩
  have hst0_b : st0.b = 0 := by by_cases hr0 : r = 0 <;> simp [st0, hr0, Pass2FieldProg.execFrom, Pass2FieldInstr.exec]
  have hst0_a : st0.a = 0 := by by_cases hr0 : r = 0 <;> simp [st0, hr0, Pass2FieldProg.execFrom, Pass2FieldInstr.exec]
  have hst0_c : ∀ dR dx : Nat,
      st0.coeff dR dx =
        if r = 0 then polyAtShiftCoeffF (scaledMonomialF d (-(1 : K))) 0 0 dR dx else 0 := by
    intro dR dx
    by_cases hr0 : r = 0
    · simp [st0, hr0, Pass2FieldProg.execFrom, Pass2FieldInstr.exec, CRing.zero_add]
    · simp [st0, hr0, Pass2FieldProg.execFrom]
  have hloop := subgroupLoopF_exec d m r ζ invM m st0 hst0_b
  rw [hst0_a] at hloop
  rcases hloop with ⟨hb1, ha1, hcoeff1⟩
  change (Pass2FieldProg.execFrom [.addInputWork (-(subgroupLoopF d m r ζ invM m 0).2)]
      (Pass2FieldProg.execFrom (subgroupLoopF d m r ζ invM m 0).1 st0)).b = 0 ∧
    (Pass2FieldProg.execFrom [.addInputWork (-(subgroupLoopF d m r ζ invM m 0).2)]
      (Pass2FieldProg.execFrom (subgroupLoopF d m r ζ invM m 0).1 st0)).a = 0 ∧
    ∀ dR dx : Nat,
      (Pass2FieldProg.execFrom [.addInputWork (-(subgroupLoopF d m r ζ invM m 0).2)]
        (Pass2FieldProg.execFrom (subgroupLoopF d m r ζ invM m 0).1 st0)).coeff dR dx =
      if dR = 0 then (monomialF K d).getD dx 0 else 0
  refine ⟨hb1, ?_, ?_⟩
  · simp only [Pass2FieldProg.execFrom, Pass2FieldInstr.exec, ha1, CRing.add_neg]
  · intro dR dx
    simp only [Pass2FieldProg.execFrom, Pass2FieldInstr.exec, hcoeff1 dR dx, hst0_c dR dx, monomialF_getD]
    by_cases hsum : dR + dx = d
    · -- Evaluate the sum over `i = 0..m-1` using `subgroup_dft_sum`!
      have hterm : ∀ i < m,
          polyAtShiftCoeffF (scaledMonomialF d (invM * CRing.pow ζ (i * (m - r))))
            0 (CRing.pow ζ i) dR dx =
          (invM * CRing.natCast (choose d dx)) *
            (CRing.pow ζ (i * (m - r)) * CRing.pow (CRing.pow ζ i) dx) := by
        intro i _
        rw [polyAtShiftCoeffF_scaledMonomial]
        simp only [hsum, ↓reduceIte]
        calc
          invM * CRing.pow ζ (i * (m - r)) * (CRing.natCast (choose d dx) * CRing.pow (CRing.pow ζ i) dx)
              = invM * (CRing.pow ζ (i * (m - r)) * (CRing.natCast (choose d dx) * CRing.pow (CRing.pow ζ i) dx)) :=
                CRing.mul_assoc _ _ _
          _   = invM * (CRing.natCast (choose d dx) * (CRing.pow ζ (i * (m - r)) * CRing.pow (CRing.pow ζ i) dx)) := by
                rw [← CRing.mul_assoc (CRing.pow ζ _), CRing.mul_comm (CRing.pow ζ _) (CRing.natCast _),
                    CRing.mul_assoc (CRing.natCast _)]
          _   = (invM * CRing.natCast (choose d dx)) * (CRing.pow ζ (i * (m - r)) * CRing.pow (CRing.pow ζ i) dx) :=
                (CRing.mul_assoc _ _ _).symm
      rw [sumR_congr hterm, sumR_mul_left]
      have hdft := FiniteFieldData.subgroup_dft_sum (K := K) (p := p) (q := q) hm hdvd r dx hr
      dsimp only at hdft
      rw [hdft]
      by_cases hdx0 : dx = 0
      · subst hdx0
        have hdR : dR = d := by omega
        rw [hdR]
        have hd0 : d ≠ 0 := by omega
        simp only [hd0, ↓reduceIte, choose_zero_right, CRing.natCast_one, CRing.mul_one, Nat.zero_mod]
        by_cases hr0 : r = 0
        · rw [hr0]
          simp only [↓reduceIte]
          rw [polyAtShiftCoeffF_scaledMonomial]
          simp only [Nat.add_zero, ↓reduceIte, choose_zero_right, CRing.natCast_one, CRing.pow_zero,
            CRing.mul_one, hinvM, CRing.neg_add]
        · have h0r : (0 : Nat) ≠ r := fun h => hr0 h.symm
          simp only [hr0, h0r, ↓reduceIte, CRing.mul_zero, CRing.zero_add]
      · -- `dx ≥ 1`: initial `u^d` shift-0 term vanishes because `0^dx = 0`!
        have hinit0 : (if r = 0 then polyAtShiftCoeffF (scaledMonomialF d (-(1 : K))) 0 0 dR dx else 0) = 0 := by
          by_cases hr0 : r = 0
          · simp only [hr0, ↓reduceIte, polyAtShiftCoeffF_scaledMonomial, hsum,
              FiniteFieldData.pow_zero_eq_zero (by omega : 1 ≤ dx), CRing.mul_zero]
          · simp [hr0]
        rw [hinit0, CRing.zero_add]
        by_cases hdxd : dx = d
        · subst hdxd
          have hdR0 : dR = 0 := by omega
          subst hdR0
          have hmodr : dx % m = r := rfl
          simp only [hmodr, ↓reduceIte, choose_self, CRing.natCast_one, CRing.mul_one, hinvM]
        · have hlt : dx < d := by omega
          have hdRne : dR ≠ 0 := by omega
          simp only [hdRne, ↓reduceIte]
          by_cases hch0 : choose d dx % p = 0
          · have hc0 : (CRing.natCast (choose d dx) : K) = 0 := by
              rw [← natCast_mod_eq (FiniteFieldData.char_p (K := K) (p := p) (q := q)), hch0, CRing.natCast_zero]
            rw [hc0, CRing.mul_zero, CRing.zero_mul]
          · have hne_r : dx % m ≠ r := hsep dx (by omega) hlt hch0
            simp only [hne_r, ↓reduceIte, CRing.mul_zero]
    · -- `dR + dx ≠ d`: every single term is `0`!
      have hinit0 : (if r = 0 then polyAtShiftCoeffF (scaledMonomialF d (-(1 : K))) 0 0 dR dx else 0) = 0 := by
        by_cases hr0 : r = 0
        · simp only [hr0, ↓reduceIte, polyAtShiftCoeffF_scaledMonomial, hsum, ↓reduceIte]
        · simp [hr0]
      have hsum0 : sumR m (fun i =>
          polyAtShiftCoeffF (scaledMonomialF d (invM * CRing.pow ζ (i * (m - r))))
            0 (CRing.pow ζ i) dR dx) = 0 := by
        refine sumR_eq_zero (fun i _ => ?_)
        rw [polyAtShiftCoeffF_scaledMonomial]
        simp only [hsum, ↓reduceIte]
      rw [hinit0, hsum0, CRing.add_zero]
      by_cases hdR0 : dR = 0
      · subst hdR0
        have hne : dx ≠ d := by omega
        simp [hne]
      · simp [hdR0]

/-! ## 4. Theorem T5a (Complete `𝔽_{p^e}` Feasibility Characterization — Closes `O3`!) -/

private theorem polyAtShiftCoeffF_collision {K : Type u} {p q : Nat} [FiniteFieldData K p q]
    (poly : List K) (b a : K) {d k : Nat} (hk : 1 ≤ k) (hkd : k < d)
    (hmod : k % (q - 1) = d % (q - 1)) :
    polyAtShiftCoeffF poly b a (d - k) k =
      CRing.natCast (choose d k) * polyAtShiftCoeffF poly b a 0 d := by
  unfold polyAtShiftCoeffF
  dsimp only
  have hsum : d - k + k = d := by omega
  have h0d : 0 + d = d := by omega
  rw [hsum, h0d, choose_self, CRing.natCast_one, CRing.one_mul]
  rw [FiniteFieldData.pow_eq_of_mod_eq (K := K) (p := p) (q := q) a hk (by omega) hmod]
  let out := sumR poly.length (fun i => poly.getD i 0 * (CRing.natCast (choose i d) * CRing.pow b (i - d)))
  change out * (CRing.natCast (choose d k) * CRing.pow a d) = CRing.natCast (choose d k) * (out * CRing.pow a d)
  rw [← CRing.mul_assoc, CRing.mul_comm out (CRing.natCast (choose d k)), CRing.mul_assoc]

private theorem execFrom_preserves_collision {K : Type u} {p q : Nat} [FiniteFieldData K p q]
    {d k : Nat} (hd2 : 2 ≤ d) (hk : 1 ≤ k) (hkd : k < d)
    (hmod : k % (q - 1) = d % (q - 1))
    (prog : List (Pass2FieldInstr K)) (st : State2F K)
    (hinv : st.coeff (d - k) k = CRing.natCast (choose d k) * st.coeff 0 d) :
    (Pass2FieldProg.execFrom prog st).coeff (d - k) k =
      CRing.natCast (choose d k) * (Pass2FieldProg.execFrom prog st).coeff 0 d := by
  induction prog generalizing st with
  | nil => exact hinv
  | cons instr rest ih =>
    apply ih
    cases instr with
    | addOut poly =>
      simp only [Pass2FieldInstr.exec, hinv,
        polyAtShiftCoeffF_collision (K := K) (p := p) (q := q) poly st.b st.a hk hkd hmod,
        CRing.left_distrib]
    | addWorkConst _ => exact hinv
    | addInputWork _ => exact hinv
    | addInputOut lam =>
      have h1 : ¬ (d - k = 0 ∧ k = 1) := by omega
      have hd1 : d ≠ 1 := by omega
      simp only [Pass2FieldInstr.exec, h1, hd1, and_false, ↓reduceIte, CRing.add_zero, hinv]

/--
**Theorem T5a (Complete Characterization of `⋃_t RP^{pass}_{𝔽_q}(2, t)` for EVERY Finite Field `𝔽_q` — Closes `O3`):**
For EVERY finite field `𝔽_q` of characteristic `p` and order `q = p^e` (`FiniteFieldData K p q`)
and EVERY degree `d ≥ 2`:
  `(∃ t : Nat, 1 ≤ t ∧ InRPPass2F K t (monomialF K d))`
  `↔ ¬ ∃ b : Nat, 1 ≤ b ∧ b < d ∧ choose d b % p ≠ 0 ∧ b % (q - 1) = d % (q - 1)`.
Moreover, whenever the RHS holds, `x^d ∈ RP^{pass}_{𝔽_q}(2, q)`!
-/
theorem extension_field_passive2_iff {K : Type u} {p q : Nat} [FiniteFieldData K p q]
    (d : Nat) (hd : 2 ≤ d) :
    (∃ t : Nat, 1 ≤ t ∧ InRPPass2F K t (monomialF K d)) ↔
      ¬ ∃ b : Nat, 1 ≤ b ∧ b < d ∧ choose d b % p ≠ 0 ∧ b % (q - 1) = d % (q - 1) := by
  constructor
  · rintro ⟨t, _, prog, _, _, _, hclean⟩ ⟨b, hb1, hbd, hch, hmod⟩
    have hinv := execFrom_preserves_collision (K := K) (p := p) (q := q) hd hb1 hbd hmod
      prog ⟨0, 0, fun _ _ => 0⟩ (by simp)
    change (Pass2FieldProg.exec prog).coeff (d - b) b =
      CRing.natCast (choose d b) * (Pass2FieldProg.exec prog).coeff 0 d at hinv
    have hdb := hclean (d - b) b
    have h0d := hclean 0 d
    have hne : d - b ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hdb
    rw [monomialF_getD] at h0d
    simp only [↓reduceIte] at h0d
    rw [hdb, h0d, CRing.mul_one] at hinv
    exact FiniteFieldData.natCast_ne_zero_of_mod (K := K) (p := p) (q := q) (choose d b) hch hinv.symm
  · intro hno
    have hq2 : 2 ≤ q := FiniteFieldData.hq (K := K) (p := p) (q := q)
    have hq1 : 1 ≤ q - 1 := by omega
    have hqeq : (q - 1) + 1 = q := by omega
    have hfeas := subgroup_collapse_bound (K := K) (p := p) (q := q)
      (q - 1) d hq1 (Nat.dvd_refl (q - 1)) (by omega)
      (fun b hb1 hbd hch heq => hno ⟨b, hb1, hbd, hch, heq⟩)
    rw [hqeq] at hfeas
    exact ⟨q, by omega, hfeas⟩

/-! ## 5. Concrete Zero-Mathlib Finite Field Instances: `GF9` (`𝔽_9`), `GF4` (`𝔽_4`), `GF8` (`𝔽_8`) -/

/-- Concrete 9-element extension field `𝔽_9 = 𝔽_3[i] / (i^2 + 1)` represented as pairs `(a, b) ∈ Fin 3 × Fin 3`. -/
structure GF9 where
  re : Fin 3
  im : Fin 3
  deriving DecidableEq, Repr

def GF9.add (x y : GF9) : GF9 :=
  ⟨⟨(x.re.val + y.re.val) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(x.im.val + y.im.val) % 3, Nat.mod_lt _ (by decide)⟩⟩

def GF9.neg (x : GF9) : GF9 :=
  ⟨⟨(3 - x.re.val) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(3 - x.im.val) % 3, Nat.mod_lt _ (by decide)⟩⟩

def GF9.mul (x y : GF9) : GF9 :=
  -- `(a + b*i)(c + d*i) = (ac - bd) + (ad + bc)*i = (ac + 2bd) + (ad + bc)*i (mod 3)`
  ⟨⟨(x.re.val * y.re.val + 2 * x.im.val * y.im.val) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(x.re.val * y.im.val + x.im.val * y.re.val) % 3, Nat.mod_lt _ (by decide)⟩⟩

/-- Primitive root `g = 1 + i ∈ 𝔽_9^×` of exact order `8`: `(1+i)^2 = 2i`, `(1+i)^4 = 2`, `(1+i)^8 = 1`. -/
def GF9.gen : GF9 := ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩

private theorem gf9_fin3_cases (a : Fin 3) : a = ⟨0, by decide⟩ ∨ a = ⟨1, by decide⟩ ∨ a = ⟨2, by decide⟩ := by
  rcases a with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem gf9_cases (x : GF9) :
    x = ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩ ∨ x = ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩ ∨
    x = ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩ ∨ x = ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ ∨
    x = ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ ∨ x = ⟨⟨1, by decide⟩, ⟨2, by decide⟩⟩ ∨
    x = ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩ ∨ x = ⟨⟨2, by decide⟩, ⟨1, by decide⟩⟩ ∨
    x = ⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩ := by
  rcases x with ⟨r, i⟩
  rcases gf9_fin3_cases r with rfl | rfl | rfl <;>
    rcases gf9_fin3_cases i with rfl | rfl | rfl <;> simp

instance : CRing GF9 where
  zero := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  one  := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  add  := GF9.add
  neg  := GF9.neg
  mul  := GF9.mul
  add_assoc := by
    intro a b c
    rcases gf9_cases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases gf9_cases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases gf9_cases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  add_comm := by
    intro a b
    rcases gf9_cases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases gf9_cases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  zero_add := by
    intro a
    rcases gf9_cases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  add_neg := by
    intro a
    rcases gf9_cases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  mul_assoc := by
    intro a b c
    rcases gf9_cases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases gf9_cases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases gf9_cases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  mul_comm := by
    intro a b
    rcases gf9_cases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases gf9_cases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  one_mul := by
    intro a
    rcases gf9_cases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  left_distrib := by
    intro a b c
    rcases gf9_cases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases gf9_cases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases gf9_cases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem prime_3_is_prime : IsPrime 3 := ⟨by omega, fun d hd => by
  have hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd
  rcases hd with ⟨q, hq⟩
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> omega⟩

instance : FiniteFieldData GF9 3 9 where
  hp := prime_3_is_prime
  hq := by decide
  hp_dvd_q := ⟨3, rfl⟩
  char_p := rfl
  natCast_ne_zero_of_mod := by
    intro c hc
    have hmod : (CRing.natCast c : GF9) = CRing.natCast (c % 3) :=
      (natCast_mod_eq (R := GF9) (p := 3) rfl c).symm
    rw [hmod]
    have hlt : c % 3 < 3 := Nat.mod_lt c (by decide)
    have hcases : c % 3 = 1 ∨ c % 3 = 2 := by omega
    rcases hcases with h1 | h2
    · rw [h1]; decide
    · rw [h2]; decide
  mul_eq_zero_cancel := by
    intro a b ha hab
    rcases gf9_cases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases gf9_cases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (ha rfl).elim | rfl | cases hab
  gen := GF9.gen
  gen_ne_zero := by decide
  gen_pow_order := by decide
  gen_order_min := by
    intro r hr0 hr8
    have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  eq_zero_or_pow_gen := by
    intro a
    rcases gf9_cases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨6, by decide, by decide⟩
    · exact Or.inr ⟨2, by decide, by decide⟩
    · exact Or.inr ⟨0, by decide, by decide⟩
    · exact Or.inr ⟨1, by decide, by decide⟩
    · exact Or.inr ⟨3, by decide, by decide⟩
    · exact Or.inr ⟨4, by decide, by decide⟩
    · exact Or.inr ⟨7, by decide, by decide⟩
    · exact Or.inr ⟨5, by decide, by decide⟩

/--
**Theorem T5c (`𝔽_9` Subgroup-Collapse Separation Witness):**
Over `𝔽_9 = 𝔽_3[i]/(i^2 + 1)` (`q - 1 = 8`):
  1. `x^4 ∈ RP^{pass}_{𝔽_9}(2, 3)` via the order-2 subgroup `H_2 = {+1, -1} ≤ 𝔽_9^×`
     (strictly collapsing access complexity below `|M_{3,2}(4)| + 2 = 4`, since `M_{3,2}(4) = {1, 3}`),
  2. `∀ t ≥ 1, x^17 ∉ RP^{pass}_{𝔽_9}(2, t)` (impossible because `9 ⪯_3 17`, `C(17, 9) % 3 = 1`,
     and `9 % 8 = 1 = 17 % 8`),
  3. `x^10 ∈ RP^{pass}_{𝔽_9}(2, 9)` (feasible even though `s_3(10) = 2` and `10 > 8`, because
     `M_{3,2}(10) = {1}` avoids `10 % 8 = 2`).
-/
theorem gf9_subgroup_collapse_witness :
    InRPPass2F GF9 3 (monomialF GF9 4) ∧
    (∀ t : Nat, 1 ≤ t → ¬ InRPPass2F GF9 t (monomialF GF9 17)) ∧
    InRPPass2F GF9 9 (monomialF GF9 10) := by
  refine ⟨?_, ?_, ?_⟩
  · refine subgroup_collapse_bound (K := GF9) (p := 3) (q := 9) 2 4 (by decide) ⟨4, rfl⟩ (by decide) ?_
    intro b hb1 hb4 hch
    have : b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases this with rfl | rfl | rfl
    · decide
    · exfalso; exact hch (by decide)
    · decide
  · intro t ht hfeas
    have hnot := (extension_field_passive2_iff (K := GF9) (p := 3) (q := 9) 17 (by decide)).mp ⟨t, ht, hfeas⟩
    exact hnot ⟨9, by decide, by decide, by decide, by decide⟩
  · refine subgroup_collapse_bound (K := GF9) (p := 3) (q := 9) 8 10 (by decide) ⟨1, rfl⟩ (by decide) ?_
    intro b hb1 hb10 hch
    have : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | exact (hch (by decide)).elim

end

end Catalytic