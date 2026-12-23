module
-- SPDX-License-Identifier: Apache-2.0

public import Catalytic.CommRing
public import Catalytic.PrimeFieldTools
public import Catalytic.Pass2Soundness
public import Catalytic.ThreeRegisterBreakthrough
public import Catalytic.Char0TwoRegister

/-!
# Theorem T11: Uniform All-`t` Three-Register Separation (`x^t ∈ RP^{pass}_K(3, t)` for ALL `t ≥ 5`)
# via Exact Bombieri–Weyl Harmonic-Number Apolarity

Partially resolves Open Problem `O1` (uniform infinite all-`t` characterization of `RP^{pass}_K(3, t)`)
by proving the first all-`t` infinite-family theorem at `r = 3` in characteristic `0`:

  * **Theorem `T11a` (`uniform_three_reg_all_t`):**
    For **EVERY characteristic-0 field `K`** and **EVERY access budget `t ≥ 5` to infinity**,
    there exists an explicit `t`-access passive 3-register program `uniformProg3 K t` (using pure
    quadratic shear `deg_w = 2`, 4 shear updates `lam = [1, -3, 3, -1]`, and linear-in-`v`
    Pascal-weighted output terms `μ_k = (-1)^k C(t - 1, k)`) cleanly computing `x^t`:
      `Pass3Prog.accesses (uniformProg3 K t) = t` and
      `∀ x o u v : K, Pass3Prog.exec x (uniformProg3 K t) (o, u, v) = (o + CRing.pow x t, u, v)`.
    The non-vanishing of the leading `x^t` coefficient `C_t` is proved uniformly for ALL `t ≥ 5`
    via the exact Bombieri–Weyl apolarity identity
      `C_t = (2 * (-1)^{t - 1} * (t - 2)! / t) * (5 / 2 - 2 * H_{t - 3} - 1 / (t - 2)) ≠ 0`,
    whose cleared integer numerator satisfies `4 * ∑_{j=1}^{t-3} ((t - 2)! / j) + 2 * (t - 3)! > 5 * (t - 2)!`
    (since `j = 1, 2` alone contribute `6 * (t - 2)!`).
  * **Theorem `T11b` (`three_beats_two_all_t`):**
    Combining `T11a` (`t ≥ 5`) with an explicit `D = 54 = 2 * 3^3` 4-access `x^5` certificate
    (`prog4_x5`) at `t = 4` and Theorem `T10a` (`D_{2, K}^{pass}(t) = t - 1`), proves that for
    **EVERY `Char0Field K`** and **EVERY `t ≥ 4` to infinity**, 3 passive registers strictly
    separate from 2 passive registers:
      `∃ d ≥ t`, `x^d` is cleanly computed in `t` accesses by a 3-register passive program, AND
      `¬ InRPPass2K K t (monomialK d)`.
-/

namespace Catalytic

@[expose] public section

universe u

/-! ## 1. Exact 4-Access `x^5` Certificate (`D = 54 = 2 * 3^3`, for `t = 4` Base Case) -/

/-- Explicit 4-access passive 3-register program computing `54 * x^5` (`deg_w = 2`, bad primes `{2, 3}`). -/
def prog4_x5 : List Pass3Instr :=
  [ .addOut [(5, 0, 39), (3, 1, 100), (1, 2, 60)],
    .addWorkV 1 2,
    .addInputU 1,
    .addOut [(5, 0, -621), (3, 1, 540), (1, 2, -180)],
    .addWorkV (-3) 2,
    .addInputU 1,
    .addOut [(5, 0, 621), (3, 1, 540), (1, 2, 180)],
    .addWorkV 3 2,
    .addInputU 1,
    .addOut [(5, 0, 1), (3, 1, 20), (1, 2, -60)],
    .addWorkV (-1) 2,
    .addInputU (-3) ]

theorem prog4_x5_accesses : Pass3Prog.accesses prog4_x5 = 4 := rfl

set_option maxRecDepth 4096 in
private theorem prog4_x5_cert :
    exec3Poly prog4_x5 = ([((5, 0, 0), 54)], [((0, 1, 0), 1)], [((0, 0, 1), 1)]) := rfl

theorem prog4_x5_char0 {K : Type u} [Char0Field K] :
    let inv54 : K := FieldK.inv (CRing.intCast 54)
    Pass3Prog.accesses (Pass3Prog.scaleOut inv54 prog4_x5) = 4 ∧
    ∀ x o u v : K,
      Pass3Prog.exec x (Pass3Prog.scaleOut inv54 prog4_x5) (o, u, v) =
        (o + CRing.pow x 5, u, v) := by
  have h54 : (CRing.intCast 54 : K) ≠ 0 := Char0Field.intCast_ne_zero (by decide)
  have hinv : FieldK.inv (CRing.intCast 54 : K) * CRing.intCast 54 = 1 := FieldK.inv_mul h54
  refine ⟨by rw [Pass3Prog.scaleOut_accesses]; exact prog4_x5_accesses, ?_⟩
  intro x o u v
  exact exec3Poly_certifies_monic prog4_x5 5 54 prog4_x5_cert (FieldK.inv (CRing.intCast 54)) hinv x o u v

/-! ## 2. Alternating Signs and Pascal Finite-Difference Vanishing -/

/-- Alternating sign `(-1)^k` in any `CRing R`. -/
def signR {R : Type u} [CRing R] (k : Nat) : R :=
  if k % 2 = 0 then 1 else -(1 : R)

theorem signR_zero {R : Type u} [CRing R] : (signR 0 : R) = 1 := rfl

theorem signR_succ {R : Type u} [CRing R] (k : Nat) :
    (signR (k + 1) : R) = -(signR k) := by
  unfold signR
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

theorem signR_add {R : Type u} [CRing R] (a b : Nat) :
    (signR (a + b) : R) = signR a * signR b := by
  induction b with
  | zero => simp [signR_zero]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1, signR_succ, signR_succ, ih, CRing.mul_neg]

theorem signR_sq {R : Type u} [CRing R] (k : Nat) :
    (signR k : R) * signR k = 1 := by
  unfold signR
  by_cases h : k % 2 = 0
  · simp [h]
  · simp [h, CRing.neg_mul_neg]

theorem signR_ne_zero {K : Type u} [FieldK K] (k : Nat) : (signR k : K) ≠ 0 := by
  unfold signR
  by_cases h : k % 2 = 0
  · simp only [h, ↓reduceIte]; exact fun h0 => FieldK.zero_ne_zero_impossible h0
  · simp only [h, ↓reduceIte]; exact FieldK.neg_ne_zero (fun h0 => FieldK.zero_ne_one h0.symm)
where
  FieldK.zero_ne_zero_impossible {K : Type u} [FieldK K] (h : (1 : K) = 0) : False :=
    FieldK.zero_ne_one h.symm

/-- Helper: `sumR` of negated summand equals negation of `sumR`. -/
private theorem sumR_neg {R : Type u} [CRing R] (n : Nat) (f : Nat → R) :
    sumR n (fun k => -(f k)) = -(sumR n f) := by
  induction n with
  | zero => simp [sumR]
  | succ m ih => rw [sumR_succ, sumR_succ, ih, CRing.neg_add_rev]

/-- Pascal shift identity for alternating binomial sums in any `CRing R`. -/
private theorem pascal_alt_sum {R : Type u} [CRing R] (n : Nat) (g : Nat → R) :
    sumR (n + 2) (fun k => signR k * CRing.natCast (choose (n + 1) k) * g k) =
      sumR (n + 1) (fun k => signR k * CRing.natCast (choose n k) * (g k + -(g (k + 1)))) := by
  have hL :
      sumR (n + 2) (fun k => signR k * CRing.natCast (choose (n + 1) k) * g k) =
        g 0 + sumR (n + 1) (fun j => signR (j + 1) * CRing.natCast (choose (n + 1) (j + 1)) * g (j + 1)) := by
    rw [sumR_succ_shift (n + 1)]
    simp [signR_zero, choose_zero_right, CRing.one_mul]
  have hsplit :
      sumR (n + 1) (fun j => signR (j + 1) * CRing.natCast (choose (n + 1) (j + 1)) * g (j + 1)) =
        sumR (n + 1) (fun j => -(signR j * CRing.natCast (choose n j) * g (j + 1))) +
        sumR (n + 1) (fun j => signR (j + 1) * CRing.natCast (choose n (j + 1)) * g (j + 1)) := by
    rw [← sumR_add]
    refine sumR_congr (fun j _ => ?_)
    rw [choose, CRing.natCast_add, CRing.left_distrib, CRing.right_distrib]
    congr 1
    rw [signR_succ, CRing.neg_mul, CRing.neg_mul]
  have htail :
      g 0 + sumR (n + 1) (fun j => signR (j + 1) * CRing.natCast (choose n (j + 1)) * g (j + 1)) =
        sumR (n + 1) (fun k => signR k * CRing.natCast (choose n k) * g k) := by
    rw [sumR_succ n (fun j => signR (j + 1) * CRing.natCast (choose n (j + 1)) * g (j + 1))]
    rw [choose_eq_zero_of_lt (Nat.lt_succ_self n), CRing.natCast_zero, CRing.mul_zero, CRing.zero_mul, CRing.add_zero]
    rw [sumR_succ_shift n (fun k => signR k * CRing.natCast (choose n k) * g k)]
    simp [signR_zero, choose_zero_right, CRing.one_mul]
  rw [hL, hsplit]
  have hre :
      g 0 + (sumR (n + 1) (fun j => -(signR j * CRing.natCast (choose n j) * g (j + 1))) +
             sumR (n + 1) (fun j => signR (j + 1) * CRing.natCast (choose n (j + 1)) * g (j + 1))) =
      (g 0 + sumR (n + 1) (fun j => signR (j + 1) * CRing.natCast (choose n (j + 1)) * g (j + 1))) +
        sumR (n + 1) (fun j => -(signR j * CRing.natCast (choose n j) * g (j + 1))) := by
    rw [CRing.add_comm (sumR (n + 1) (fun j => -(signR j * CRing.natCast (choose n j) * g (j + 1)))),
        ← CRing.add_assoc]
  rw [hre, htail, ← sumR_add]
  refine sumR_congr (fun k _ => ?_)
  rw [CRing.left_distrib, CRing.mul_neg]

/--
For ANY `CRing R`, `d < n`, and `u, x : R`, the `n`-th alternating binomial sum of `(u + k*x)^d`
vanishes identically: `∑_{k=0}^n (-1)^k C(n, k) (u + k*x)^d = 0`.
-/
theorem finDiff_pow_zero {R : Type u} [CRing R] :
    ∀ (n d : Nat), d < n → ∀ (u x : R),
      sumR (n + 1) (fun k => signR k * CRing.natCast (choose n k) *
        CRing.pow (u + CRing.natCast k * x) d) = 0 := by
  intro n
  induction n with
  | zero => intro d hd; omega
  | succ m ih =>
    intro d hd u x
    rw [pascal_alt_sum m (fun k => CRing.pow (u + CRing.natCast k * x) d)]
    cases d with
    | zero =>
      refine sumR_eq_zero (fun k _ => ?_)
      simp [CRing.add_neg]
    | succ d' =>
      have hdiff : ∀ k : Nat,
          CRing.pow (u + CRing.natCast k * x) (d' + 1) +
            -(CRing.pow (u + CRing.natCast (k + 1) * x) (d' + 1)) =
          -(sumR (d' + 1) (fun j =>
              (CRing.natCast (choose (d' + 1) j) * CRing.pow x (d' + 1 - j)) *
                CRing.pow (u + CRing.natCast k * x) j)) := by
        intro k
        have hshift : u + CRing.natCast (k + 1) * x = (u + CRing.natCast k * x) + x := by
          rw [CRing.natCast, CRing.right_distrib, CRing.one_mul, CRing.add_assoc]
        rw [hshift, CRing.add_pow (u + CRing.natCast k * x) x (d' + 1), sumR_succ (d' + 1)]
        simp only [choose_self, CRing.natCast_one, CRing.one_mul, Nat.sub_self,
                   CRing.pow_zero, CRing.mul_one]
        rw [CRing.neg_add_rev, CRing.add_comm (-(sumR (d' + 1) _)), ← CRing.add_assoc,
            CRing.add_neg, CRing.zero_add]
        congr 1
        refine sumR_congr (fun j _ => ?_)
        rw [CRing.mul_comm (CRing.pow (u + CRing.natCast k * x) j), ← CRing.mul_assoc]
      have hbody :
          sumR (m + 1) (fun k => signR k * CRing.natCast (choose m k) *
            (CRing.pow (u + CRing.natCast k * x) (d' + 1) +
             -(CRing.pow (u + CRing.natCast (k + 1) * x) (d' + 1)))) =
          -(sumR (m + 1) (fun k => sumR (d' + 1) (fun j =>
              (CRing.natCast (choose (d' + 1) j) * CRing.pow x (d' + 1 - j)) *
                (signR k * CRing.natCast (choose m k) * CRing.pow (u + CRing.natCast k * x) j)))) := by
        rw [← sumR_neg]
        refine sumR_congr (fun k _ => ?_)
        rw [hdiff k, CRing.mul_neg]
        congr 1
        rw [← sumR_mul_left]
        refine sumR_congr (fun j _ => ?_)
        let A : R := signR k * CRing.natCast (choose m k)
        let B : R := CRing.natCast (choose (d' + 1) j) * CRing.pow x (d' + 1 - j)
        let C : R := CRing.pow (u + CRing.natCast k * x) j
        change A * (B * C) = B * (A * C)
        rw [← CRing.mul_assoc, CRing.mul_comm A B, CRing.mul_assoc]
      rw [hbody, sumR_swap]
      have hzero : sumR (d' + 1) (fun j =>
          sumR (m + 1) (fun k =>
            (CRing.natCast (choose (d' + 1) j) * CRing.pow x (d' + 1 - j)) *
              (signR k * CRing.natCast (choose m k) * CRing.pow (u + CRing.natCast k * x) j))) = 0 := by
        refine sumR_eq_zero (fun j hj => ?_)
        rw [sumR_mul_left, ih j (by omega) u x, CRing.mul_zero]
      rw [hzero, CRing.neg_zero]

/-! ## 3. Formal Derivatives, Permutation Invariance, and Root-Counting for `List K` Polynomials -/

/-- First formal derivative of `P : List K` evaluated at `z : K`. -/
def evalDeriv1 {K : Type u} [CRing K] (P : List K) (z : K) : K :=
  sumR P.length (fun r => P.getD r 0 * CRing.natCast r * CRing.pow z (r - 1))

/-- Second formal derivative of `P : List K` evaluated at `z : K`. -/
def evalDeriv2 {K : Type u} [CRing K] (P : List K) (z : K) : K :=
  sumR P.length (fun r => P.getD r 0 * CRing.natCast (r * (r - 1)) * CRing.pow z (r - 2))

private theorem prodLinearK_getD {K : Type u} [CRing K] (a : K) (rest : List K) (r : Nat) :
    (prodLinearK (a :: rest)).getD r 0 =
      (if r = 0 then (0 : K) else (prodLinearK rest).getD (r - 1) 0) +
        -(a * (prodLinearK rest).getD r 0) := by
  let q := prodLinearK rest
  by_cases hr : r < q.length + 1
  · simp only [prodLinearK, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    rw [dite_eq_left_iff.mpr (fun h => absurd hr h)]
    rfl
  · have hge1 : q.length + 1 ≤ r := by omega
    have hge0 : q.length ≤ r := by omega
    have hge_prev : q.length ≤ r - 1 := by omega
    have hnoneL : (prodLinearK (a :: rest))[r]? = none := List.getElem?_eq_none (by simp [prodLinearK]; omega)
    have hnone0 : q[r]? = none := List.getElem?_eq_none hge0
    have hnoneP : q[r - 1]? = none := List.getElem?_eq_none hge_prev
    have hr0 : r ≠ 0 := by omega
    simp [List.getD_eq_getElem?_getD, hnoneL, hnone0, hnoneP, hr0, q]

/-- Product rule for `evalDeriv1` on `prodLinearK (a :: rest)`. -/
theorem evalDeriv1_prodLinearK_cons {K : Type u} [CRing K] (a : K) (rest : List K) (z : K) :
    evalDeriv1 (prodLinearK (a :: rest)) z =
      (z + -a) * evalDeriv1 (prodLinearK rest) z + evalPolyK (prodLinearK rest) z := by
  let q := prodLinearK rest
  unfold evalDeriv1 evalPolyK
  have hlen : (prodLinearK (a :: rest)).length = q.length + 1 := by simp [prodLinearK, q]
  rw [hlen, sumR_succ_shift q.length]
  simp only [CRing.natCast_zero, CRing.mul_zero, CRing.zero_mul, CRing.zero_add]
  have hterm : ∀ j < q.length,
      (prodLinearK (a :: rest)).getD (j + 1) 0 * CRing.natCast (j + 1) * CRing.pow z j =
        (q.getD j 0 * CRing.pow z j + z * (q.getD j 0 * CRing.natCast j * CRing.pow z (j - 1))) +
        -(a * (q.getD (j + 1) 0 * CRing.natCast (j + 1) * CRing.pow z j)) := by
    intro j _
    rw [prodLinearK_getD a rest (j + 1)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, CRing.right_distrib]
    congr 1
    · rw [CRing.natCast, CRing.left_distrib, CRing.mul_one, CRing.right_distrib, CRing.add_comm]
      congr 1
      cases j with
      | zero => simp
      | succ j' =>
        simp only [Nat.add_sub_cancel, CRing.pow]
        let A := q.getD (j' + 1) 0 * CRing.natCast (j' + 1)
        let B := CRing.pow z j'
        change A * (B * z) = z * (A * B)
        rw [CRing.mul_comm z (A * B), CRing.mul_assoc A B z]
    · rw [CRing.neg_mul, CRing.neg_mul, CRing.mul_assoc, CRing.mul_assoc,
          ← CRing.mul_assoc ((prodLinearK rest).getD (j + 1) 0)]
  have hsum :
      sumR q.length (fun j => (prodLinearK (a :: rest)).getD (j + 1) 0 * CRing.natCast (j + 1) * CRing.pow z (j + 1 - 1)) =
        sumR q.length (fun j => q.getD j 0 * CRing.pow z j) +
        z * sumR q.length (fun j => q.getD j 0 * CRing.natCast j * CRing.pow z (j - 1)) +
        -(a * sumR q.length (fun j => q.getD (j + 1) 0 * CRing.natCast (j + 1) * CRing.pow z j)) := by
    have h1 : sumR q.length (fun j => (prodLinearK (a :: rest)).getD (j + 1) 0 * CRing.natCast (j + 1) * CRing.pow z (j + 1 - 1)) =
        sumR q.length (fun j =>
          (q.getD j 0 * CRing.pow z j + z * (q.getD j 0 * CRing.natCast j * CRing.pow z (j - 1))) +
          -(a * (q.getD (j + 1) 0 * CRing.natCast (j + 1) * CRing.pow z j))) :=
      sumR_congr (fun j hj => by
        have hs : j + 1 - 1 = j := by omega
        rw [hs]
        exact hterm j hj)
    rw [h1, sumR_add, sumR_add, sumR_mul_left, sumR_neg, sumR_mul_left]
  rw [hsum]
  have hshiftA :
      sumR q.length (fun j => q.getD (j + 1) 0 * CRing.natCast (j + 1) * CRing.pow z j) =
        sumR q.length (fun r => q.getD r 0 * CRing.natCast r * CRing.pow z (r - 1)) := by
    have hqlen : q.length = rest.length + 1 := prodLinearK_length rest
    rw [hqlen, sumR_succ rest.length (fun j => q.getD (j + 1) 0 * CRing.natCast (j + 1) * CRing.pow z j),
        sumR_succ_shift rest.length (fun r => q.getD r 0 * CRing.natCast r * CRing.pow z (r - 1))]
    have hnone : q.getD (rest.length + 1) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    simp only [hnone, CRing.zero_mul, CRing.add_zero, CRing.natCast_zero, CRing.mul_zero, CRing.zero_add]
    refine sumR_congr (fun j _ => by
      have hs : j + 1 - 1 = j := by omega
      rw [hs])
  rw [hshiftA]
  let P0 := sumR q.length (fun j => q.getD j 0 * CRing.pow z j)
  let P1 := sumR q.length (fun r => q.getD r 0 * CRing.natCast r * CRing.pow z (r - 1))
  change P0 + z * P1 + -(a * P1) = (z + -a) * P1 + P0
  rw [CRing.right_distrib, CRing.neg_mul, CRing.add_comm (z * P1 + -(a * P1)) P0, CRing.add_assoc]

/-- Product rule for `evalDeriv2` on `prodLinearK (a :: rest)`. -/
theorem evalDeriv2_prodLinearK_cons {K : Type u} [CRing K] (a : K) (rest : List K) (z : K) :
    evalDeriv2 (prodLinearK (a :: rest)) z =
      (z + -a) * evalDeriv2 (prodLinearK rest) z + CRing.natCast 2 * evalDeriv1 (prodLinearK rest) z := by
  let q := prodLinearK rest
  unfold evalDeriv2 evalDeriv1
  have hlen : (prodLinearK (a :: rest)).length = q.length + 1 := by simp [prodLinearK, q]
  rw [hlen, sumR_succ_shift q.length]
  simp only [Nat.zero_mul, CRing.natCast_zero, CRing.mul_zero, CRing.zero_mul, CRing.zero_add]
  have hterm : ∀ j < q.length,
      (prodLinearK (a :: rest)).getD (j + 1) 0 * CRing.natCast ((j + 1) * j) * CRing.pow z (j - 1) =
        (CRing.natCast 2 * (q.getD j 0 * CRing.natCast j * CRing.pow z (j - 1)) +
         z * (q.getD j 0 * CRing.natCast (j * (j - 1)) * CRing.pow z (j - 2))) +
        -(a * (q.getD (j + 1) 0 * CRing.natCast ((j + 1) * j) * CRing.pow z (j - 1))) := by
    intro j _
    rw [prodLinearK_getD a rest (j + 1)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, CRing.right_distrib]
    congr 1
    · cases j with
      | zero => simp
      | succ j' =>
        have hident : (j' + 2) * (j' + 1) = 2 * (j' + 1) + (j' + 1) * j' := by
          have : (j' + 2) * (j' + 1) = (2 + j') * (j' + 1) := by congr 1; omega
          rw [this, Nat.add_mul, Nat.mul_comm j' (j' + 1)]
        have hsub1 : j' + 1 - 1 = j' := by omega
        have hsub2 : j' + 1 - 2 = j' - 1 := by omega
        rw [hsub1, hsub2, hident, CRing.natCast_add, CRing.left_distrib, CRing.right_distrib]
        congr 1
        · rw [CRing.natCast_mul, ← CRing.mul_assoc, CRing.mul_comm (q.getD (j' + 1) 0) (CRing.natCast 2),
              CRing.mul_assoc, CRing.mul_assoc, ← CRing.mul_assoc (q.getD (j' + 1) 0)]
        · cases j' with
          | zero => simp
          | succ j'' =>
            have hs : j'' + 1 - 1 = j'' := by omega
            rw [hs, CRing.pow]
            let A := q.getD (j'' + 2) 0 * CRing.natCast ((j'' + 2) * (j'' + 1))
            let B := CRing.pow z j''
            change A * (B * z) = z * (A * B)
            rw [CRing.mul_comm z (A * B), CRing.mul_assoc A B z]
    · rw [CRing.neg_mul, CRing.neg_mul, CRing.mul_assoc, CRing.mul_assoc,
          ← CRing.mul_assoc ((prodLinearK rest).getD (j + 1) 0)]
  have hsum :
      sumR q.length (fun j => (prodLinearK (a :: rest)).getD (j + 1) 0 *
          CRing.natCast ((j + 1) * (j + 1 - 1)) * CRing.pow z (j + 1 - 2)) =
        CRing.natCast 2 * sumR q.length (fun j => q.getD j 0 * CRing.natCast j * CRing.pow z (j - 1)) +
        z * sumR q.length (fun j => q.getD j 0 * CRing.natCast (j * (j - 1)) * CRing.pow z (j - 2)) +
        -(a * sumR q.length (fun j => q.getD (j + 1) 0 * CRing.natCast ((j + 1) * j) * CRing.pow z (j - 1))) := by
    have h1 : sumR q.length (fun j => (prodLinearK (a :: rest)).getD (j + 1) 0 *
          CRing.natCast ((j + 1) * (j + 1 - 1)) * CRing.pow z (j + 1 - 2)) =
        sumR q.length (fun j =>
          (CRing.natCast 2 * (q.getD j 0 * CRing.natCast j * CRing.pow z (j - 1)) +
           z * (q.getD j 0 * CRing.natCast (j * (j - 1)) * CRing.pow z (j - 2))) +
          -(a * (q.getD (j + 1) 0 * CRing.natCast ((j + 1) * j) * CRing.pow z (j - 1)))) :=
      sumR_congr (fun j hj => by
        have hs1 : j + 1 - 1 = j := by omega
        have hs2 : j + 1 - 2 = j - 1 := by omega
        rw [hs1, hs2]
        exact hterm j hj)
    rw [h1, sumR_add, sumR_add, sumR_mul_left, sumR_mul_left, sumR_neg, sumR_mul_left]
  rw [hsum]
  have hshiftA :
      sumR q.length (fun j => q.getD (j + 1) 0 * CRing.natCast ((j + 1) * j) * CRing.pow z (j - 1)) =
        sumR q.length (fun r => q.getD r 0 * CRing.natCast (r * (r - 1)) * CRing.pow z (r - 2)) := by
    have hqlen : q.length = rest.length + 1 := prodLinearK_length rest
    rw [hqlen, sumR_succ rest.length (fun j => q.getD (j + 1) 0 * CRing.natCast ((j + 1) * j) * CRing.pow z (j - 1)),
        sumR_succ_shift rest.length (fun r => q.getD r 0 * CRing.natCast (r * (r - 1)) * CRing.pow z (r - 2))]
    have hnone : q.getD (rest.length + 1) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    simp only [hnone, CRing.zero_mul, CRing.add_zero, Nat.zero_mul, CRing.natCast_zero, CRing.mul_zero, CRing.zero_add]
    refine sumR_congr (fun j _ => by
      have hs1 : j + 1 - 1 = j := by omega
      have hs2 : j + 1 - 2 = j - 1 := by omega
      rw [hs1, hs2])
  rw [hshiftA]
  let P1 := sumR q.length (fun j => q.getD j 0 * CRing.natCast j * CRing.pow z (j - 1))
  let P2 := sumR q.length (fun r => q.getD r 0 * CRing.natCast (r * (r - 1)) * CRing.pow z (r - 2))
  change CRing.natCast 2 * P1 + z * P2 + -(a * P2) = (z + -a) * P2 + CRing.natCast 2 * P1
  rw [CRing.right_distrib, CRing.neg_mul, CRing.add_comm (z * P2 + -(a * P2)), CRing.add_assoc]

/-- Swapping two adjacent roots does not change `prodLinearK`. -/
theorem prodLinearK_swap {K : Type u} [CRing K] (a b : K) (rest : List K) :
    prodLinearK (a :: b :: rest) = prodLinearK (b :: a :: rest) := by
  apply List.ext_getElem
  · simp [prodLinearK_length]
  · intro r hr1 hr2
    have h1 : (prodLinearK (a :: b :: rest))[r] = (prodLinearK (a :: b :: rest)).getD r 0 := by
      simp [List.getD_eq_getElem?_getD, hr1]
    have h2 : (prodLinearK (b :: a :: rest))[r] = (prodLinearK (b :: a :: rest)).getD r 0 := by
      simp [List.getD_eq_getElem?_getD, hr2]
    rw [h1, h2, prodLinearK_getD a (b :: rest) r, prodLinearK_getD b (a :: rest) r]
    cases r with
    | zero =>
      simp only [↓reduceIte, CRing.zero_add, prodLinearK_getD b rest 0, prodLinearK_getD a rest 0]
      rw [CRing.mul_neg, CRing.mul_neg, CRing.neg_neg, CRing.neg_neg,
          ← CRing.mul_assoc, ← CRing.mul_assoc, CRing.mul_comm a b]
    | succ r' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
                 prodLinearK_getD b rest r', prodLinearK_getD a rest r',
                 prodLinearK_getD b rest (r' + 1), prodLinearK_getD a rest (r' + 1)]
      let P0 := if r' = 0 then (0 : K) else (prodLinearK rest).getD (r' - 1) 0
      let P1 := (prodLinearK rest).getD r' 0
      let P2 := (prodLinearK rest).getD (r' + 1) 0
      change (P0 + -(b * P1)) + -(a * (P1 + -(b * P2))) =
             (P0 + -(a * P1)) + -(b * (P1 + -(a * P2)))
      rw [CRing.left_distrib a, CRing.left_distrib b, CRing.mul_neg, CRing.mul_neg,
          CRing.neg_add_rev, CRing.neg_add_rev, CRing.neg_neg, CRing.neg_neg,
          ← CRing.mul_assoc a b P2, ← CRing.mul_assoc b a P2, CRing.mul_comm b a]
      rw [CRing.add_assoc P0, CRing.add_assoc P0,
          ← CRing.add_assoc (-(b * P1)), ← CRing.add_assoc (-(a * P1)),
          CRing.add_comm (-(b * P1)) (-(a * P1))]

/-- Moving element `x` from anywhere in `l1 ++ x :: l2` to the head preserves `prodLinearK`. -/
theorem prodLinearK_move_head {K : Type u} [CRing K] (l1 : List K) (x : K) (l2 : List K) :
    prodLinearK (l1 ++ x :: l2) = prodLinearK (x :: (l1 ++ l2)) := by
  induction l1 with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append]
    have hstep : prodLinearK (a :: (rest ++ x :: l2)) = prodLinearK (a :: x :: (rest ++ l2)) := by
      have : prodLinearK (rest ++ x :: l2) = prodLinearK (x :: (rest ++ l2)) := ih
      unfold prodLinearK
      rw [this]
    rw [hstep, prodLinearK_swap]

/-- Helper sum over a list in any `CRing K`. -/
def sumListK {α : Type _} {K : Type u} [CRing K] (f : α → K) : List α → K
  | [] => 0
  | x :: rest => f x + sumListK f rest

theorem sumListK_append {α : Type _} {K : Type u} [CRing K] (f : α → K) (xs ys : List α) :
    sumListK f (xs ++ ys) = sumListK f xs + sumListK f ys := by
  induction xs with
  | nil => simp [sumListK, CRing.zero_add]
  | cons x rest ih => simp [sumListK, ih, CRing.add_assoc]

/-- Product over a list in any `CRing K`. -/
def prodListK {α : Type _} {K : Type u} [CRing K] (f : α → K) : List α → K
  | [] => 1
  | x :: rest => f x * prodListK f rest

theorem prodListK_append {α : Type _} {K : Type u} [CRing K] (f : α → K) (xs ys : List α) :
    prodListK f (xs ++ ys) = prodListK f xs * prodListK f ys := by
  induction xs with
  | nil => simp [prodListK, CRing.one_mul]
  | cons x rest ih => simp [prodListK, ih, CRing.mul_assoc]

theorem evalPolyK_prodLinearK_eq_prodListK {K : Type u} [CRing K] (A : List K) (z : K) :
    evalPolyK (prodLinearK A) z = prodListK (fun a => z + -a) A := by
  induction A with
  | nil => simp [prodListK, prodLinearK, evalPolyK, sumR, CRing.zero_add]
  | cons a rest ih => rw [evalPolyK_prodLinearK]; dsimp only; rw [ih, prodListK]

/-- Logarithmic derivative identity for `prodLinearK`: `Q'(z) = Q(z) * ∑_{b ∈ Q} (z - b)^{-1}`. -/
theorem evalDeriv1_prodLinearK_log {K : Type u} [FieldK K] (Q : List K) (z : K)
    (hne : ∀ b ∈ Q, z + -b ≠ 0) :
    evalDeriv1 (prodLinearK Q) z =
      evalPolyK (prodLinearK Q) z * sumListK (fun b => FieldK.inv (z + -b)) Q := by
  induction Q with
  | nil =>
    simp [prodLinearK, evalDeriv1, sumR, sumListK]
  | cons b rest ih =>
    have hb : z + -b ≠ 0 := hne b (List.mem_cons_self ..)
    have hrest : ∀ c ∈ rest, z + -c ≠ 0 := fun c hc => hne c (List.mem_cons_of_mem _ hc)
    rw [evalDeriv1_prodLinearK_cons, ih hrest, evalPolyK_prodLinearK (b :: rest)]
    dsimp only
    rw [sumListK, CRing.left_distrib, CRing.mul_assoc (z + -b)]
    have h1 : (z + -b) * evalPolyK (prodLinearK rest) z * FieldK.inv (z + -b) =
        evalPolyK (prodLinearK rest) z := by
      rw [CRing.mul_comm (z + -b), CRing.mul_assoc, FieldK.mul_inv (z + -b) hb, CRing.mul_one]
    rw [CRing.add_comm ((z + -b) * _),
        ← CRing.mul_assoc (z + -b) (evalPolyK (prodLinearK rest) z) (FieldK.inv (z + -b)), h1,
        CRing.mul_assoc (z + -b)]

/-! ### Root-Counting Uniqueness Lemma (Zero Mathlib) -/

/-- Horner quotient `Q` satisfying `P(Z) - P(a) = (Z - a) * Q(Z)` for `P` of length `n + 1`. -/
def hornerQuot {K : Type u} [CRing K] (P : List K) (a : K) : List K :=
  List.ofFn (fun i : Fin (P.length - 1) =>
    sumR (P.length - 1 - i.val) (fun s => P.getD (i.val + 1 + s) 0 * CRing.pow a s))

private theorem hornerQuot_length {K : Type u} [CRing K] (P : List K) (a : K) :
    (hornerQuot P a).length = P.length - 1 := by
  simp [hornerQuot]

private theorem hornerQuot_rec {K : Type u} [CRing K] (P : List K) (a : K) (i : Nat) (hi : i < P.length - 1) :
    (hornerQuot P a).getD i 0 =
      P.getD (i + 1) 0 + a * (hornerQuot P a).getD (i + 1) 0 := by
  have hget : (hornerQuot P a).getD i 0 =
      sumR (P.length - 1 - i) (fun s => P.getD (i + 1 + s) 0 * CRing.pow a s) := by
    simp [hornerQuot, List.getD_eq_getElem?_getD, hi]
  rw [hget]
  have hpos : P.length - 1 - i = (P.length - 1 - (i + 1)) + 1 := by omega
  rw [hpos, sumR_succ_shift]
  simp only [Nat.add_zero, CRing.pow_zero, CRing.mul_one]
  congr 1
  by_cases hi1 : i + 1 < P.length - 1
  · have hget1 : (hornerQuot P a).getD (i + 1) 0 =
        sumR (P.length - 1 - (i + 1)) (fun s => P.getD (i + 1 + 1 + s) 0 * CRing.pow a s) := by
      simp [hornerQuot, List.getD_eq_getElem?_getD, hi1]
    rw [hget1, ← sumR_mul_left]
    refine sumR_congr (fun s _ => ?_)
    have hidx : i + 1 + (s + 1) = i + 1 + 1 + s := by omega
    rw [hidx, CRing.pow, CRing.mul_comm a, CRing.mul_assoc]
  · have hz : P.length - 1 - (i + 1) = 0 := by omega
    have hnone : (hornerQuot P a)[i + 1]? = none := List.getElem?_eq_none (by rw [hornerQuot_length]; omega)
    simp [hz, List.getD_eq_getElem?_getD, hnone]

private theorem hornerQuot_eval {K : Type u} [CRing K] (P : List K) (hP : 0 < P.length) (a z : K) :
    evalPolyK P z + -(evalPolyK P a) = (z + -a) * evalPolyK (hornerQuot P a) z := by
  let Q := hornerQuot P a
  have hQlen : Q.length = P.length - 1 := hornerQuot_length P a
  have hP0 : evalPolyK P a = P.getD 0 0 + a * Q.getD 0 0 := by
    unfold evalPolyK
    have hp1 : P.length = (P.length - 1) + 1 := by omega
    rw [hp1, sumR_succ_shift]
    simp only [CRing.pow_zero, CRing.mul_one]
    congr 1
    by_cases h0 : 0 < P.length - 1
    · have hq0 : Q.getD 0 0 = sumR (P.length - 1) (fun s => P.getD (1 + s) 0 * CRing.pow a s) := by
        simp [Q, hornerQuot, List.getD_eq_getElem?_getD, h0]
      rw [hq0, ← sumR_mul_left]
      refine sumR_congr (fun s _ => ?_)
      have h1s : 1 + s = s + 1 := by omega
      rw [h1s, CRing.pow, CRing.mul_comm a, CRing.mul_assoc]
    · have hz : P.length - 1 = 0 := by omega
      have hnone : Q[0]? = none := List.getElem?_eq_none (by omega)
      simp [hz, List.getD_eq_getElem?_getD, hnone]
  have hPz : evalPolyK P z = P.getD 0 0 + sumR (P.length - 1) (fun i => P.getD (i + 1) 0 * CRing.pow z (i + 1)) := by
    unfold evalPolyK
    have hp1 : P.length = (P.length - 1) + 1 := by omega
    rw [hp1, sumR_succ_shift]; simp
  rw [hPz, hP0]
  have hsub : ∀ i < P.length - 1,
      P.getD (i + 1) 0 * CRing.pow z (i + 1) =
        (z * (Q.getD i 0 * CRing.pow z i)) + -(a * (Q.getD (i + 1) 0 * CRing.pow z (i + 1))) := by
    intro i hi
    have hr := hornerQuot_rec P a i hi
    have hPi : P.getD (i + 1) 0 = Q.getD i 0 + -(a * Q.getD (i + 1) 0) := by
      rw [hr, CRing.add_assoc, CRing.add_neg, CRing.add_zero]
    rw [hPi, CRing.right_distrib, CRing.neg_mul, CRing.pow]
    congr 1
    · rw [CRing.mul_comm z, CRing.mul_assoc]
    · rw [CRing.mul_assoc]
  rw [sumR_congr hsub, sumR_add, sumR_neg, sumR_mul_left, sumR_mul_left]
  -- Telescope `a * Q[0] + a * ∑_{i=0}^{n-2} Q[i+1] z^{i+1} = a * ∑_{i=0}^{n-1} Q[i] z^i`
  have htele :
      a * Q.getD 0 0 + a * sumR (P.length - 1) (fun i => Q.getD (i + 1) 0 * CRing.pow z (i + 1)) =
        a * sumR (P.length - 1) (fun i => Q.getD i 0 * CRing.pow z i) := by
    rw [← CRing.left_distrib]
    congr 1
    cases hn : P.length - 1 with
    | zero =>
      have hQ0 : Q.length = 0 := by rw [hQlen, hn]
      have hnone : Q[0]? = none := List.getElem?_eq_none (by rw [hQ0]; exact Nat.le_refl 0)
      simp [sumR, List.getD_eq_getElem?_getD, hnone]
    | succ m =>
      have hQm : Q.length = m + 1 := by rw [hQlen, hn]
      rw [sumR_succ m (fun i => Q.getD (i + 1) 0 * CRing.pow z (i + 1))]
      have hnone : Q.getD (m + 1) 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hQm]; exact Nat.le_refl (m + 1))]; rfl
      rw [hnone, CRing.zero_mul, CRing.add_zero, sumR_succ_shift m (fun i => Q.getD i 0 * CRing.pow z i)]
      simp
  unfold evalPolyK
  rw [hQlen]
  let S := sumR (P.length - 1) (fun i => Q.getD i 0 * CRing.pow z i)
  let T := sumR (P.length - 1) (fun i => Q.getD (i + 1) 0 * CRing.pow z (i + 1))
  change P.getD 0 0 + (z * S + -(a * T)) + -(P.getD 0 0 + a * Q.getD 0 0) = (z + -a) * S
  rw [CRing.neg_add_rev, CRing.right_distrib, CRing.neg_mul]
  calc
    P.getD 0 0 + (z * S + -(a * T)) + (-(P.getD 0 0) + -(a * Q.getD 0 0))
        = (P.getD 0 0 + -(P.getD 0 0)) + (z * S + -(a * Q.getD 0 0 + a * T)) := by
          rw [CRing.neg_add_rev, CRing.add_assoc (P.getD 0 0),
              ← CRing.add_assoc (z * S + -(a * T)) (-(P.getD 0 0)),
              CRing.add_comm (z * S + -(a * T)) (-(P.getD 0 0)),
              CRing.add_assoc (-(P.getD 0 0)) (z * S + -(a * T)),
              ← CRing.add_assoc (P.getD 0 0) (-(P.getD 0 0))]
          congr 1
          rw [CRing.add_assoc (z * S), CRing.add_comm (-(a * T)) (-(a * Q.getD 0 0))]
    _   = z * S + -(a * S) := by rw [CRing.add_neg, CRing.zero_add, htele]

/-- Root-counting uniqueness: a polynomial over `FieldK K` of length `≤ A.length` vanishing on
pairwise distinct roots `A` is identically zero. -/
theorem poly_zero_of_roots {K : Type u} [FieldK K] :
    ∀ (A : List K) (P : List K),
      P.length ≤ A.length →
      (∀ (i j : Nat) (hi : i < A.length) (hj : j < A.length), i ≠ j → A[i] ≠ A[j]) →
      (∀ a ∈ A, evalPolyK P a = 0) →
      ∀ r : Nat, P.getD r 0 = 0 := by
  intro A
  induction A with
  | nil =>
    intro P hlen _ _ r
    have hz : P.length = 0 := by simp at hlen; simp [hlen]
    have hnone : P[r]? = none := List.getElem?_eq_none (by rw [hz]; exact Nat.zero_le r)
    simp [List.getD_eq_getElem?_getD, hnone]
  | cons a rest ih =>
    intro P hlen hnd hroots r
    by_cases hP0 : P.length = 0
    · have hnone : P[r]? = none := List.getElem?_eq_none (by omega)
      simp [List.getD_eq_getElem?_getD, hnone]
    · have hPpos : 0 < P.length := by omega
      have hPa : evalPolyK P a = 0 := hroots a (List.mem_cons_self ..)
      let Q := hornerQuot P a
      have hQlen : Q.length ≤ rest.length := by rw [hornerQuot_length]; simp at hlen; omega
      have hQnd : ∀ (i j : Nat) (hi : i < rest.length) (hj : j < rest.length), i ≠ j → rest[i] ≠ rest[j] :=
        fun i j hi hj hne => hnd (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
      have hQroots : ∀ b ∈ rest, evalPolyK Q b = 0 := by
        intro b hb
        have hPb : evalPolyK P b = 0 := hroots b (List.mem_cons_of_mem _ hb)
        have hba : b + -a ≠ 0 := by
          intro h0
          have hbeq : b = a := by
            have := CRing.add_right_cancel (a := -a) (b := b) (c := a) (by rw [h0, CRing.add_neg])
            exact this
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
          exact hnd 0 (j + 1) (by simp) (by simp; omega) (by omega) hbeq.symm
        have hfact := hornerQuot_eval P hPpos a b
        rw [hPb, hPa, CRing.neg_zero, CRing.add_zero] at hfact
        exact FieldK.eq_zero_of_mul_eq_zero_left hba hfact.symm
      have hQ0 : ∀ k : Nat, Q.getD k 0 = 0 := ih Q hQlen hQnd hQroots
      cases r with
      | zero =>
        have hP0_eq : evalPolyK P a = P.getD 0 0 + a * Q.getD 0 0 := by
          unfold evalPolyK
          have hp1 : P.length = (P.length - 1) + 1 := by omega
          rw [hp1, sumR_succ_shift]; simp only [CRing.pow_zero, CRing.mul_one]
          congr 1
          by_cases h0 : 0 < P.length - 1
          · have hq0 : Q.getD 0 0 = sumR (P.length - 1) (fun s => P.getD (1 + s) 0 * CRing.pow a s) := by
              simp [Q, hornerQuot, List.getD_eq_getElem?_getD, h0]
            rw [hq0, ← sumR_mul_left]
            refine sumR_congr (fun s _ => ?_)
            have h1s : 1 + s = s + 1 := by omega
            rw [h1s, CRing.pow, CRing.mul_comm a, CRing.mul_assoc]
          · have hz : P.length - 1 = 0 := by omega
            have hnone : Q[0]? = none := List.getElem?_eq_none (by rw [hornerQuot_length]; omega)
            simp [hz, List.getD_eq_getElem?_getD, hnone]
        rw [hPa, hQ0 0, CRing.mul_zero, CRing.add_zero] at hP0_eq
        exact hP0_eq.symm
      | succ r' =>
        by_cases hrlt : r' < P.length - 1
        · have hrec := hornerQuot_rec P a r' hrlt
          rw [hQ0 r', hQ0 (r' + 1), CRing.mul_zero, CRing.add_zero] at hrec
          exact hrec.symm
        · have hnone : P[r' + 1]? = none := List.getElem?_eq_none (by omega)
          simp [List.getD_eq_getElem?_getD, hnone]

/-! ## 4. Explicit Lagrange Interpolation & Bombieri–Weyl Apolarity Functional on `{0, ..., t - 1}` -/

/-- Node list `[0, 1, ..., t - 1]` in `K`. -/
def intNodes (K : Type u) [CRing K] (t : Nat) : List K :=
  (List.range t).map CRing.natCast

/-- Node list `[0, ..., k - 1, k + 1, ..., t - 1]` omitting `k` (for `k < t`). -/
def otherNodes (K : Type u) [CRing K] (t k : Nat) : List K :=
  (List.range k).map CRing.natCast ++ ((List.range (t - 1 - k)).map (fun j => CRing.natCast (k + 1 + j)))

private theorem range_split_k (t k : Nat) (hk : k < t) :
    List.range t = List.range k ++ k :: (List.range (t - 1 - k)).map (fun j => k + 1 + j) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    rw [List.getElem_range]
    by_cases hlt : i < k
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_range]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_range]
      by_cases heq : i = k
      · subst heq; simp
      · have hget_pos : ∀ (x : Nat) (xs : List Nat) (n : Nat) (hn : n < (x :: xs).length) (h0 : 0 < n),
            (x :: xs)[n] = xs[n - 1]'(by simp only [List.length_cons] at hn; omega) := by
          intro x xs n hn h0
          cases n with
          | zero => omega
          | succ m => rfl
        have hlt_tail : i - k < (k :: (List.range (t - 1 - k)).map (fun j => k + 1 + j)).length := by
          simp only [List.length_cons, List.length_map, List.length_range]
          simp only [List.length_range] at hi1
          omega
        rw [hget_pos k _ (i - k) hlt_tail (by omega), List.getElem_map, List.getElem_range]
        omega

theorem prodLinearK_intNodes_split {K : Type u} [CRing K] (t k : Nat) (hk : k < t) :
    prodLinearK (intNodes K t) = prodLinearK (CRing.natCast k :: otherNodes K t k) := by
  unfold intNodes otherNodes
  rw [range_split_k t k hk, List.map_append, List.map_cons, List.map_map, prodLinearK_move_head]
  rfl

/-- `P_t(Z) = ∏_{m=0}^{t-1} (Z - m)`. -/
def fallPoly (K : Type u) [CRing K] (t : Nat) : List K :=
  prodLinearK (intNodes K t)

/-- `Q_{t, k}(Z) = ∏_{m ≠ k, m < t} (Z - m)`. -/
def lagNumPoly (K : Type u) [CRing K] (t k : Nat) : List K :=
  prodLinearK (otherNodes K t k)

private theorem otherNodes_length {K : Type u} [CRing K] (t k : Nat) (hk : k < t) :
    (otherNodes K t k).length = t - 1 := by
  unfold otherNodes; simp; omega

/-- Exact formula `Q_{t, k}(k) = (-1)^{t - 1 - k} * k! * (t - 1 - k)!`. -/
theorem evalPolyK_lagNumPoly_at_k {K : Type u} [CRing K] (t k : Nat) (_hk : k < t) :
    evalPolyK (lagNumPoly K t k) (CRing.natCast k) =
      signR (t - 1 - k) * CRing.natCast (fact k) * CRing.natCast (fact (t - 1 - k)) := by
  unfold lagNumPoly otherNodes
  rw [evalPolyK_prodLinearK_eq_prodListK, prodListK_append]
  have hL : prodListK (fun a => (CRing.natCast k : K) + -a) ((List.range k).map CRing.natCast) =
      CRing.natCast (fact k) := by
    have hgo : ∀ m : Nat, m ≤ k →
        prodListK (fun a => (CRing.natCast k : K) + -a) ((List.range m).map CRing.natCast) =
          CRing.natCast (fact k / fact (k - m)) := by
      intro m hm
      induction m with
      | zero =>
        simp only [List.range_zero, List.map_nil, prodListK, Nat.sub_zero]
        rw [Nat.div_self (fact_pos k), CRing.natCast_one]
      | succ m' ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, prodListK_append, ih (by omega)]
        simp only [prodListK, CRing.mul_one]
        have hsub : (CRing.natCast k : K) + -(CRing.natCast m') = CRing.natCast (k - m') := by
          have hk_eq : k = (k - m') + m' := by omega
          conv => lhs; arg 1; rw [hk_eq]
          rw [CRing.natCast_add, CRing.add_assoc, CRing.add_neg, CRing.add_zero]
        rw [hsub, ← CRing.natCast_mul]
        congr 1
        have hkm : k - m' = (k - (m' + 1)) + 1 := by omega
        have hd1 : fact (k - m') ∣ fact k := fact_dvd_fact (by omega)
        have hd2 : fact (k - (m' + 1)) ∣ fact k := fact_dvd_fact (by omega)
        have hfac : fact (k - m') = (k - m') * fact (k - (m' + 1)) := by
          conv => lhs; rw [hkm]
          simp only [fact]; rw [← hkm]
        have h1 : fact k / fact (k - m') * (k - m') * fact (k - (m' + 1)) = fact k := by
          rw [Nat.mul_assoc, ← hfac, Nat.div_mul_cancel hd1]
        have h2 : fact k / fact (k - (m' + 1)) * fact (k - (m' + 1)) = fact k :=
          Nat.div_mul_cancel hd2
        exact Nat.eq_of_mul_eq_mul_right (fact_pos (k - (m' + 1))) (h1.trans h2.symm)
    have hfinal := hgo k (Nat.le_refl k)
    simp only [Nat.sub_self, fact, Nat.div_one] at hfinal
    exact hfinal
  have hR : prodListK (fun a => (CRing.natCast k : K) + -a)
        ((List.range (t - 1 - k)).map (fun j => CRing.natCast (k + 1 + j))) =
      signR (t - 1 - k) * CRing.natCast (fact (t - 1 - k)) := by
    have hgo : ∀ m : Nat,
        prodListK (fun a => (CRing.natCast k : K) + -a)
          ((List.range m).map (fun j => CRing.natCast (k + 1 + j))) =
        signR m * CRing.natCast (fact m) := by
      intro m
      induction m with
      | zero => simp [prodListK, signR_zero, fact]
      | succ m' ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, prodListK_append, ih]
        simp only [prodListK, CRing.mul_one]
        have hsub : (CRing.natCast k : K) + -(CRing.natCast (k + 1 + m')) = -(CRing.natCast (m' + 1)) := by
          have heq : k + 1 + m' = k + (m' + 1) := by omega
          rw [heq, CRing.natCast_add, CRing.neg_add_rev, ← CRing.add_assoc, CRing.add_neg, CRing.zero_add]
        rw [hsub, CRing.mul_neg, CRing.mul_assoc, ← CRing.neg_mul (signR m'), ← signR_succ,
            ← CRing.natCast_mul, Nat.mul_comm (fact m') (m' + 1)]
        rfl
    exact hgo (t - 1 - k)
  rw [hL, hR]
  rw [← CRing.mul_assoc, CRing.mul_comm (CRing.natCast (fact k)) (signR (t - 1 - k)), CRing.mul_assoc]
where
  fact_dvd_fact {a b : Nat} (h : a ≤ b) : fact a ∣ fact b := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero => exact Nat.dvd_refl _
    | succ d' ih =>
      have : a + (d' + 1) = (a + d') + 1 := by omega
      rw [this, fact]
      exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

/-- Exact Lagrange basis coefficient `[Z^j] L_{t, k}(Z)` for `k < t`. -/
def lagCoeff {K : Type u} [FieldK K] (t k j : Nat) : K :=
  FieldK.inv (evalPolyK (lagNumPoly K t k) (CRing.natCast k)) * (lagNumPoly K t k).getD j 0

private theorem evalPolyK_lagNumPoly_at_other {K : Type u} [CRing K] (t k m : Nat)
    (hk : k < t) (hm : m < t) (hmk : m ≠ k) :
    evalPolyK (lagNumPoly K t k) (CRing.natCast m) = 0 := by
  have hmem : (CRing.natCast m : K) ∈ otherNodes K t k := by
    unfold otherNodes
    rw [List.mem_append, List.mem_map, List.mem_map]
    by_cases hlt : m < k
    · left; exact ⟨m, List.mem_range.mpr hlt, rfl⟩
    · right; exact ⟨m - k - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩
  have hzero : ∀ (A : List K) (z : K), z ∈ A → evalPolyK (prodLinearK A) z = 0 := by
    intro A z hz
    induction A with
    | nil => cases hz
    | cons a rest ih =>
      rw [evalPolyK_prodLinearK]
      dsimp only
      rcases List.mem_cons.mp hz with rfl | hrest
      · rw [CRing.add_neg, CRing.zero_mul]
      · rw [ih hrest, CRing.mul_zero]
  exact hzero (otherNodes K t k) (CRing.natCast m) hmem

/-- Exact Lagrange-Vandermonde duality: `∑_{k < t} lagCoeff t k j * k^r = δ_{j, r}` for ALL `r < t`! -/
theorem lagCoeff_vandermonde {K : Type u} [Char0Field K] (t r j : Nat) (hr : r < t) :
    sumR t (fun k => lagCoeff (K := K) t k j * CRing.pow (CRing.natCast k) r) =
      if j = r then 1 else 0 := by
  let H : List K :=
    List.ofFn (fun idx : Fin t =>
      sumR t (fun k => lagCoeff (K := K) t k idx.val * CRing.pow (CRing.natCast k) r) +
      -(if idx.val = r then (1 : K) else 0))
  have hH_len : H.length ≤ (intNodes K t).length := by simp [H, intNodes]
  have hH_nd : ∀ (a b : Nat) (ha : a < (intNodes K t).length) (hb : b < (intNodes K t).length),
      a ≠ b → (intNodes K t)[a] ≠ (intNodes K t)[b] := by
    intro a b ha hb hne heq
    simp only [intNodes, List.getElem_map, List.getElem_range] at heq
    by_cases hlt : a < b
    · have hdiff : (CRing.natCast (b - a) : K) = 0 := by
        have hb_eq : b = a + (b - a) := by omega
        rw [hb_eq, CRing.natCast_add] at heq
        exact (CRing.add_left_cancel (a := (CRing.natCast a : K)) (b := 0) (c := CRing.natCast (b - a))
          (by rw [CRing.add_zero]; exact heq)).symm
      exact Char0Field.char_zero (b - a) (by omega) hdiff
    · have hgt : b < a := by omega
      have hdiff : (CRing.natCast (a - b) : K) = 0 := by
        have ha_eq : a = b + (a - b) := by omega
        rw [ha_eq, CRing.natCast_add] at heq
        exact CRing.add_left_cancel (a := (CRing.natCast b : K)) (b := CRing.natCast (a - b)) (c := 0)
          (by rw [CRing.add_zero]; exact heq)
      exact Char0Field.char_zero (a - b) (by omega) hdiff
  have hH_roots : ∀ z ∈ intNodes K t, evalPolyK H z = 0 := by
    intro z hz
    unfold intNodes at hz
    rcases List.mem_map.mp hz with ⟨m, hm, rfl⟩
    have hmt : m < t := List.mem_range.mp hm
    unfold evalPolyK
    have hlen : H.length = t := by simp [H]
    rw [hlen]
    have hbody : ∀ i < t,
        H.getD i 0 * CRing.pow (CRing.natCast m) i =
          sumR t (fun k => (lagCoeff (K := K) t k i * CRing.pow (CRing.natCast m) i) *
            CRing.pow (CRing.natCast k) r) +
          -(if i = r then CRing.pow (CRing.natCast m) r else 0) := by
      intro i hi
      have hget : H.getD i 0 =
          sumR t (fun k => lagCoeff (K := K) t k i * CRing.pow (CRing.natCast k) r) +
          -(if i = r then (1 : K) else 0) := by
        simp [H, List.getD_eq_getElem?_getD, hi]
      rw [hget, CRing.right_distrib, CRing.neg_mul, ← sumR_mul_right]
      congr 1
      · refine sumR_congr (fun k _ => ?_)
        rw [CRing.mul_assoc, CRing.mul_comm (CRing.pow (CRing.natCast k) r), ← CRing.mul_assoc]
      · by_cases hir : i = r
        · subst hir; simp [CRing.one_mul]
        · simp [hir]
    rw [sumR_congr hbody, sumR_add, sumR_neg, sumR_swap, sumR_single hr]
    have hinner : ∀ k < t,
        sumR t (fun i => (lagCoeff (K := K) t k i * CRing.pow (CRing.natCast m) i) *
          CRing.pow (CRing.natCast k) r) =
        if k = m then CRing.pow (CRing.natCast m) r else 0 := by
      intro k hk
      rw [sumR_mul_right]
      have heval : sumR t (fun i => lagCoeff (K := K) t k i * CRing.pow (CRing.natCast m) i) =
          FieldK.inv (evalPolyK (lagNumPoly K t k) (CRing.natCast k)) *
            evalPolyK (lagNumPoly K t k) (CRing.natCast m) := by
        unfold lagCoeff
        conv => rhs; arg 2; unfold evalPolyK
        have hqlen : (lagNumPoly K t k).length = t := by
          unfold lagNumPoly; rw [prodLinearK_length, otherNodes_length t k hk]; omega
        rw [hqlen, ← sumR_mul_left]
        refine sumR_congr (fun i _ => by rw [CRing.mul_assoc])
      rw [heval]
      by_cases hkm : k = m
      · subst hkm
        have hne : evalPolyK (lagNumPoly K t k) (CRing.natCast k) ≠ 0 := by
          rw [evalPolyK_lagNumPoly_at_k t k hk]
          exact FieldK.mul_ne_zero
            (FieldK.mul_ne_zero (signR_ne_zero _) (Char0Field.fact_ne_zero k))
            (Char0Field.fact_ne_zero (t - 1 - k))
        rw [FieldK.inv_mul hne, CRing.one_mul]; simp
      · rw [evalPolyK_lagNumPoly_at_other t k m hk hmt (Ne.symm hkm), CRing.mul_zero, CRing.zero_mul]
        simp [hkm]
    rw [sumR_congr hinner, sumR_single hmt, CRing.add_neg]
  have hH0 := poly_zero_of_roots (intNodes K t) H hH_len hH_nd hH_roots
  by_cases hj : j < t
  · have h0 := hH0 j
    have hget : H.getD j 0 =
        sumR t (fun k => lagCoeff (K := K) t k j * CRing.pow (CRing.natCast k) r) +
        -(if j = r then (1 : K) else 0) := by
      simp [H, List.getD_eq_getElem?_getD, hj]
    rw [hget] at h0
    have := CRing.neg_eq_of_add_eq_zero (a := -(if j = r then (1 : K) else 0))
      (b := sumR t (fun k => lagCoeff (K := K) t k j * CRing.pow (CRing.natCast k) r))
      (by rw [CRing.add_comm]; exact h0)
    rw [CRing.neg_neg] at this
    exact this.symm
  · have hne : j ≠ r := by omega
    simp only [hne, ↓reduceIte]
    refine sumR_eq_zero (fun k hk => ?_)
    have hqlen : (lagNumPoly K t k).length = t := by
      unfold lagNumPoly; rw [prodLinearK_length, otherNodes_length t k hk]; omega
    have hnone : (lagNumPoly K t k)[j]? = none := List.getElem?_eq_none (by omega)
    simp [lagCoeff, List.getD_eq_getElem?_getD, hnone]

/-! ## 5. Harmonic Positivity & Bombieri–Weyl Evaluation of `C_t ≠ 0` for ALL `t ≥ 5` -/

/-- Exact Pascal weight `μ_k = (-1)^k * C(t - 1, k)`. -/
def muWeight (K : Type u) [CRing K] (t k : Nat) : K :=
  signR k * CRing.natCast (choose (t - 1) k)

/-- Universal relation `μ_k * P_t'(k) = (-1)^{t - 1} * (t - 1)!` (independent of `k < t`!). -/
theorem muWeight_mul_deriv1 {K : Type u} [CRing K] (t k : Nat) (hk : k < t) :
    muWeight K t k * evalDeriv1 (fallPoly K t) (CRing.natCast k) =
      signR (t - 1) * CRing.natCast (fact (t - 1)) := by
  unfold fallPoly muWeight
  rw [prodLinearK_intNodes_split t k hk, evalDeriv1_prodLinearK_cons, CRing.add_neg,
      CRing.zero_mul, CRing.zero_add]
  change (signR k * CRing.natCast (choose (t - 1) k)) * evalPolyK (lagNumPoly K t k) (CRing.natCast k) = _
  rw [evalPolyK_lagNumPoly_at_k t k hk]
  have hsign : (signR k : K) * signR (t - 1 - k) = signR (t - 1) := by
    rw [← signR_add]; congr 1; omega
  have hch : choose (t - 1) k * fact k * fact (t - 1 - k) = fact (t - 1) :=
    choose_mul_fact (t - 1) k (by omega)
  calc
    (signR k * CRing.natCast (choose (t - 1) k)) *
        (signR (t - 1 - k) * CRing.natCast (fact k) * CRing.natCast (fact (t - 1 - k)))
        = (signR k * signR (t - 1 - k)) *
            (CRing.natCast (choose (t - 1) k) * CRing.natCast (fact k) * CRing.natCast (fact (t - 1 - k))) := by
          let s1 : K := signR k; let s2 : K := signR (t - 1 - k)
          let c1 : K := CRing.natCast (choose (t - 1) k)
          let f1 : K := CRing.natCast (fact k); let f2 : K := CRing.natCast (fact (t - 1 - k))
          change (s1 * c1) * (s2 * f1 * f2) = (s1 * s2) * (c1 * f1 * f2)
          rw [CRing.mul_assoc s1 c1, ← CRing.mul_assoc c1 (s2 * f1) f2,
              ← CRing.mul_assoc c1 s2 f1, CRing.mul_comm c1 s2,
              CRing.mul_assoc s2 c1 f1, CRing.mul_assoc s2 (c1 * f1) f2, ← CRing.mul_assoc s1 s2]
    _   = signR (t - 1) * CRing.natCast (fact (t - 1)) := by
          rw [hsign, ← CRing.natCast_mul, ← CRing.natCast_mul, hch]

/-- Exact sum of reciprocals `∑_{m ≠ k, m < t} (k - m)^{-1}` for `k = 1` and `k = 2`. -/
def invHarmSum (K : Type u) [FieldK K] (n : Nat) : K :=
  sumR n (fun j => FieldK.inv (CRing.natCast (j + 1)))

private theorem otherNodes_log_sum_k1 {K : Type u} [Char0Field K] (t : Nat) (ht : 5 ≤ t) :
    sumListK (fun b => FieldK.inv ((CRing.natCast 1 : K) + -b)) (otherNodes K t 1) =
      1 + -(invHarmSum K (t - 2)) := by
  unfold otherNodes
  rw [sumListK_append]
  have hL : sumListK (fun b => FieldK.inv ((CRing.natCast 1 : K) + -b)) ((List.range 1).map CRing.natCast) = 1 := by
    simp only [List.range_one, List.map_singleton, sumListK, CRing.natCast_zero, CRing.neg_zero,
               CRing.add_zero, CRing.natCast_one]
    have h1 : (1 : K) ≠ 0 := fun h => FieldK.zero_ne_one h.symm
    have hinv1 : FieldK.inv (1 : K) = 1 := by
      have := FieldK.mul_inv (1 : K) h1
      rw [CRing.one_mul] at this; exact this
    exact hinv1
  have hR : ∀ m : Nat,
      sumListK (fun b => FieldK.inv ((CRing.natCast 1 : K) + -b))
        ((List.range m).map (fun j => CRing.natCast (1 + 1 + j))) = -(invHarmSum K m) := by
    intro m
    induction m with
    | zero => simp [sumListK, invHarmSum, sumR]
    | succ m' ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, sumListK_append, ih]
      simp only [sumListK, CRing.add_zero]
      unfold invHarmSum
      rw [sumR_succ, CRing.neg_add_rev]
      congr 1
      have hsub : (CRing.natCast 1 : K) + -(CRing.natCast (1 + 1 + m')) = -(CRing.natCast (m' + 1)) := by
        have : 1 + 1 + m' = 1 + (m' + 1) := by omega
        rw [this, CRing.natCast_add, CRing.neg_add_rev, ← CRing.add_assoc, CRing.add_neg, CRing.zero_add]
      rw [hsub]
      have hne : (CRing.natCast (m' + 1) : K) ≠ 0 := Char0Field.char_zero (m' + 1) (Nat.succ_ne_zero m')
      have hneg_ne : -(CRing.natCast (m' + 1) : K) ≠ 0 := FieldK.neg_ne_zero hne
      have hmul : -(CRing.natCast (m' + 1) : K) * (FieldK.inv (-(CRing.natCast (m' + 1) : K)) +
          FieldK.inv (CRing.natCast (m' + 1) : K)) = 0 := by
        rw [CRing.left_distrib, FieldK.mul_inv _ hneg_ne, CRing.neg_mul, FieldK.mul_inv _ hne, CRing.add_neg]
      have h0 := FieldK.eq_zero_of_mul_eq_zero_left hneg_ne hmul
      exact (CRing.neg_eq_of_add_eq_zero (by rw [CRing.add_comm]; exact h0)).symm
  have hs : t - 1 - 1 = t - 2 := by omega
  rw [hL, hs, hR (t - 2)]

private theorem otherNodes_log_sum_k2 {K : Type u} [Char0Field K] (t : Nat) (ht : 5 ≤ t) :
    sumListK (fun b => FieldK.inv ((CRing.natCast 2 : K) + -b)) (otherNodes K t 2) =
      FieldK.inv (CRing.natCast 2) + 1 + -(invHarmSum K (t - 3)) := by
  unfold otherNodes
  rw [sumListK_append]
  have hL : sumListK (fun b => FieldK.inv ((CRing.natCast 2 : K) + -b)) ((List.range 2).map CRing.natCast) =
      FieldK.inv (CRing.natCast 2) + 1 := by
    have hr2 : List.range 2 = [0, 1] := rfl
    rw [hr2]
    simp only [List.map_cons, List.map_nil, sumListK, CRing.natCast_zero, CRing.neg_zero,
               CRing.add_zero, CRing.natCast_one]
    congr 1
    have h21 : (CRing.natCast 2 : K) + -(1 : K) = 1 := by
      have : (CRing.natCast 2 : K) = 1 + 1 := by simp [CRing.natCast, CRing.zero_add]
      rw [this, CRing.add_assoc, CRing.add_neg, CRing.add_zero]
    rw [h21]
    have h1 : (1 : K) ≠ 0 := fun h => FieldK.zero_ne_one h.symm
    have hinv1 := FieldK.mul_inv (1 : K) h1
    rw [CRing.one_mul] at hinv1
    exact hinv1
  have hR : ∀ m : Nat,
      sumListK (fun b => FieldK.inv ((CRing.natCast 2 : K) + -b))
        ((List.range m).map (fun j => CRing.natCast (2 + 1 + j))) = -(invHarmSum K m) := by
    intro m
    induction m with
    | zero => simp [sumListK, invHarmSum, sumR]
    | succ m' ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, sumListK_append, ih]
      simp only [sumListK, CRing.add_zero]
      unfold invHarmSum
      rw [sumR_succ, CRing.neg_add_rev]
      congr 1
      have hsub : (CRing.natCast 2 : K) + -(CRing.natCast (2 + 1 + m')) = -(CRing.natCast (m' + 1)) := by
        have : 2 + 1 + m' = 2 + (m' + 1) := by omega
        rw [this, CRing.natCast_add, CRing.neg_add_rev, ← CRing.add_assoc, CRing.add_neg, CRing.zero_add]
      rw [hsub]
      have hne : (CRing.natCast (m' + 1) : K) ≠ 0 := Char0Field.char_zero (m' + 1) (Nat.succ_ne_zero m')
      have hneg_ne : -(CRing.natCast (m' + 1) : K) ≠ 0 := FieldK.neg_ne_zero hne
      have hmul : -(CRing.natCast (m' + 1) : K) * (FieldK.inv (-(CRing.natCast (m' + 1) : K)) +
          FieldK.inv (CRing.natCast (m' + 1) : K)) = 0 := by
        rw [CRing.left_distrib, FieldK.mul_inv _ hneg_ne, CRing.neg_mul, FieldK.mul_inv _ hne, CRing.add_neg]
      have h0 := FieldK.eq_zero_of_mul_eq_zero_left hneg_ne hmul
      exact (CRing.neg_eq_of_add_eq_zero (by rw [CRing.add_comm]; exact h0)).symm
  have hs : t - 1 - 2 = t - 3 := by omega
  rw [hL, hs, hR (t - 3)]

/-- Strict positivity of the cleared harmonic numerator `2 * (t - 2)! * (H_{t-2} + H_{t-3} - 5/2)` for ALL `t ≥ 5`! -/
theorem harmonic_gap_ne_zero {K : Type u} [Char0Field K] (t : Nat) (ht : 5 ≤ t) :
    (1 + -(invHarmSum K (t - 2))) + (FieldK.inv (CRing.natCast 2) + 1 + -(invHarmSum K (t - 3))) ≠ 0 := by
  intro hzero
  -- Multiply by `2 * (t - 2)!` (nonzero in char 0): every `1/(j+1)` clears to `(t - 2)! / (j + 1) : Nat`!
  have hclear : ∀ m : Nat, m ≤ t - 2 →
      CRing.natCast (fact (t - 2)) * invHarmSum K m =
        CRing.natCast (sumNat m (fun j => fact (t - 2) / (j + 1))) := by
    intro m hm
    unfold invHarmSum
    rw [← sumR_mul_left, natCast_sumNat]
    refine sumR_congr (fun j hj => ?_)
    have hj_le : j + 1 ≤ t - 2 := by omega
    have hdvd : j + 1 ∣ fact (t - 2) := by
      have hstep : ∀ n a : Nat, 1 ≤ a → a ≤ n → a ∣ fact n := by
        intro n
        induction n with
        | zero => intro a ha hle; omega
        | succ n' ih =>
          intro a ha hle
          by_cases heq : a = n' + 1
          · subst heq; exact Nat.dvd_mul_right _ _
          · exact Nat.dvd_trans (ih a ha (by omega)) (Nat.dvd_mul_left _ _)
      exact hstep (t - 2) (j + 1) (by omega) hj_le
    have hne : (CRing.natCast (j + 1) : K) ≠ 0 := Char0Field.char_zero (j + 1) (Nat.succ_ne_zero j)
    have hmul : CRing.natCast (fact (t - 2)) =
        (CRing.natCast (fact (t - 2) / (j + 1)) : K) * CRing.natCast (j + 1) := by
      rw [← CRing.natCast_mul, Nat.div_mul_cancel hdvd]
    rw [hmul, CRing.mul_assoc, FieldK.mul_inv _ hne, CRing.mul_one]
  -- Multiply `hzero` by `2 * (t - 2)!`
  have hmul0 : (CRing.natCast 2 * CRing.natCast (fact (t - 2)) : K) *
      ((1 + -(invHarmSum K (t - 2))) + (FieldK.inv (CRing.natCast 2) + 1 + -(invHarmSum K (t - 3)))) = 0 := by
    rw [hzero, CRing.mul_zero]
  have h2ne : (CRing.natCast 2 : K) ≠ 0 := Char0Field.char_zero 2 (by decide)
  have hinv2 : (CRing.natCast 2 : K) * FieldK.inv (CRing.natCast 2) = 1 := FieldK.mul_inv _ h2ne
  let F := fact (t - 2)
  let S1 := sumNat (t - 2) (fun j => F / (j + 1))
  let S2 := sumNat (t - 3) (fun j => F / (j + 1))
  have hexpand :
      (CRing.natCast 2 * CRing.natCast F : K) *
        ((1 + -(invHarmSum K (t - 2))) + (FieldK.inv (CRing.natCast 2) + 1 + -(invHarmSum K (t - 3)))) =
      CRing.natCast (5 * F) + -(CRing.natCast (2 * S1 + 2 * S2)) := by
    have hc1 := hclear (t - 2) (Nat.le_refl _)
    have hc2 := hclear (t - 3) (by omega)
    have hA : (CRing.natCast 2 * CRing.natCast F : K) * (1 + -(invHarmSum K (t - 2))) =
        CRing.natCast (2 * F) + -(CRing.natCast (2 * S1)) := by
      rw [CRing.left_distrib, CRing.mul_one, CRing.mul_neg, CRing.mul_assoc, hc1,
          ← CRing.natCast_mul, ← CRing.natCast_mul]
    have hB : (CRing.natCast 2 * CRing.natCast F : K) *
          (FieldK.inv (CRing.natCast 2) + 1 + -(invHarmSum K (t - 3))) =
        CRing.natCast (3 * F) + -(CRing.natCast (2 * S2)) := by
      rw [CRing.left_distrib, CRing.left_distrib, CRing.mul_one, CRing.mul_neg,
          CRing.mul_assoc (CRing.natCast 2) (CRing.natCast F) (invHarmSum K (t - 3)), hc2,
          ← CRing.natCast_mul 2 S2]
      have hterm1 : (CRing.natCast 2 * CRing.natCast F : K) * FieldK.inv (CRing.natCast 2) = CRing.natCast F := by
        rw [CRing.mul_comm (CRing.natCast 2), CRing.mul_assoc, hinv2, CRing.mul_one]
      rw [hterm1, ← CRing.natCast_mul 2 F, ← CRing.natCast_add F (2 * F)]
      have h3 : F + 2 * F = 3 * F := by omega
      rw [h3]
    rw [CRing.left_distrib, hA, hB]
    have h5 : 2 * F + 3 * F = 5 * F := by omega
    rw [CRing.natCast_add (2 * S1) (2 * S2), CRing.neg_add_rev, ← h5, CRing.natCast_add (2 * F) (3 * F)]
    let X1 : K := CRing.natCast (2 * F); let X2 : K := CRing.natCast (3 * F)
    let Y1 : K := -(CRing.natCast (2 * S1)); let Y2 : K := -(CRing.natCast (2 * S2))
    change (X1 + Y1) + (X2 + Y2) = (X1 + X2) + (Y1 + Y2)
    rw [CRing.add_assoc, ← CRing.add_assoc Y1 X2 Y2, CRing.add_comm Y1 X2,
        CRing.add_assoc X2 Y1 Y2, ← CRing.add_assoc]
  rw [hexpand] at hmul0
  -- Prove strictly `5 * F < 2 * S1 + 2 * S2` in `Nat`!
  -- Since `t ≥ 5`, `t - 3 ≥ 2`, so BOTH `S1` and `S2` include `j = 0` (`F / 1 = F`) and `j = 1` (`F / 2`)!
  have hge2 : ∀ m : Nat, 2 ≤ m → F + F / 2 ≤ sumNat m (fun j => F / (j + 1)) := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero =>
      simp only [sumNat]
      have h1 : F / 1 = F := Nat.div_one F
      rw [h1]; omega
    | succ d' ih =>
      have : 2 + (d' + 1) = (2 + d') + 1 := by omega
      rw [this, sumNat_succ]
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
  have h2dvdF : 2 ∣ F := by
    have h2fact : ∀ d : Nat, 2 ∣ fact (3 + d) := by
      intro d
      induction d with
      | zero => decide
      | succ d' ih =>
        have : 3 + (d' + 1) = (3 + d') + 1 := by omega
        rw [this, fact]
        exact Nat.dvd_mul_left_of_dvd ih _
    have ht3 : 3 ≤ t - 2 := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht3
    change 2 ∣ fact (t - 2)
    rw [hd]
    exact h2fact d
  have h2Fhalf : 2 * (F / 2) = F := Nat.mul_div_cancel' h2dvdF
  have hS1 : F + F / 2 ≤ S1 := hge2 (t - 2) (by omega)
  have hS2 : F + F / 2 ≤ S2 := hge2 (t - 3) (by omega)
  have hFpos : 0 < F := fact_pos (t - 2)
  have h3S1 : 3 * F ≤ 2 * S1 := by
    have h := Nat.mul_le_mul_left 2 hS1
    rw [Nat.mul_add, h2Fhalf] at h; omega
  have h3S2 : 3 * F ≤ 2 * S2 := by
    have h := Nat.mul_le_mul_left 2 hS2
    rw [Nat.mul_add, h2Fhalf] at h; omega
  have hstrict : 5 * F < 2 * S1 + 2 * S2 := by omega
  have hdiff0 : (CRing.natCast (2 * S1 + 2 * S2 - 5 * F) : K) = 0 := by
    have heq : 2 * S1 + 2 * S2 = 5 * F + (2 * S1 + 2 * S2 - 5 * F) := by omega
    rw [heq, CRing.natCast_add, CRing.neg_add_rev, ← CRing.add_assoc, CRing.add_neg, CRing.zero_add] at hmul0
    have := congrArg Neg.neg hmul0
    rw [CRing.neg_neg, CRing.neg_zero] at this
    exact this
  exact Char0Field.char_zero (2 * S1 + 2 * S2 - 5 * F) (by omega) hdiff0

/-! ## 6. Uniform All-`t` Program `uniformProg3 K t` and Main Theorems `T11a` & `T11b` -/

/-- The 4-step quadratic-shear coefficient sequence `[1, -3, 3, -1, 0, 0, ...]`. -/
def quadLam (K : Type u) [CRing K] : Nat → K
  | 0 => 1
  | 1 => -(CRing.natCast 3)
  | 2 => CRing.natCast 3
  | 3 => -(1 : K)
  | _ => 0

/-- Accumulated shift `Δv_k` in register `v` before step `k`. -/
def deltaV {K : Type u} [CRing K] (u x : K) : Nat → K
  | 0 => 0
  | k + 1 => deltaV u x k + quadLam K k * CRing.pow (u + CRing.natCast k * x) 2

private theorem quad_diff_zero {K : Type u} [CRing K] (u x : K) :
    CRing.pow u 2 + -(CRing.natCast 3) * CRing.pow (u + x) 2 +
      CRing.natCast 3 * CRing.pow (u + CRing.natCast 2 * x) 2 +
      -(1 : K) * CRing.pow (u + CRing.natCast 3 * x) 2 = 0 := by
  have hfin := finDiff_pow_zero 3 2 (by decide) u x
  have h4 : sumR 4 (fun k => signR k * CRing.natCast (choose 3 k) *
      CRing.pow (u + CRing.natCast k * x) 2) = 0 := hfin
  simp only [sumR, signR, choose, CRing.natCast_zero, CRing.natCast_one, CRing.zero_mul,
             CRing.one_mul, CRing.add_zero, CRing.zero_add] at h4
  have hc3 : (CRing.natCast (1 + (1 + (0 + 1))) : K) = CRing.natCast 3 := rfl
  have h1 : (1 : K) * CRing.pow u 2 = CRing.pow u 2 := CRing.one_mul _
  have h2 : (-(1 : K) * CRing.natCast 3) * CRing.pow (u + x) 2 = -(CRing.natCast 3) * CRing.pow (u + x) 2 := by
    rw [CRing.neg_mul, CRing.one_mul]
  have h3 : ((1 : K) * CRing.natCast 3) * CRing.pow (u + CRing.natCast 2 * x) 2 =
      CRing.natCast 3 * CRing.pow (u + CRing.natCast 2 * x) 2 := by
    rw [CRing.one_mul]
  have h4' : (-(1 : K) * 1) * CRing.pow (u + CRing.natCast 3 * x) 2 =
      -(1 : K) * CRing.pow (u + CRing.natCast 3 * x) 2 := by
    rw [CRing.mul_one]
  have hnorm :
      (1 : K) * 1 * CRing.pow u 2 +
      -(1 : K) * CRing.natCast 3 * CRing.pow (u + x) 2 +
      1 * CRing.natCast 3 * CRing.pow (u + CRing.natCast 2 * x) 2 +
      -(1 : K) * 1 * CRing.pow (u + CRing.natCast 3 * x) 2 = 0 := by
    simpa [CRing.one_mul] using h4
  rw [CRing.one_mul, h1, h2, h3, h4'] at hnorm
  exact hnorm

private theorem deltaV_eq_zero_of_ge4 {K : Type u} [CRing K] (u x : K) :
    ∀ k : Nat, 4 ≤ k → deltaV u x k = 0 := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    simp only [deltaV, quadLam, CRing.natCast_zero, CRing.natCast_one,
               CRing.zero_mul, CRing.one_mul, CRing.add_zero, CRing.zero_add]
    exact quad_diff_zero u x
  | succ d' ih =>
    have hstep : 4 + (d' + 1) = (4 + d') + 1 := by omega
    rw [hstep, deltaV, ih (by omega)]
    have hlam : quadLam K (4 + d') = 0 := by
      have hcomm : 4 + d' = d' + 4 := by omega
      rw [hcomm]; rfl
    rw [hlam, CRing.zero_mul, CRing.add_zero]

/-- Key residual polynomial `R_r / C(t, r)` for `0 ≤ r ≤ t`! -/
def residNormCoeff {K : Type u} [FieldK K] (t r : Nat) : K :=
  let μ1 := muWeight K t 1
  let μ2 := muWeight K t 2
  FieldK.inv (CRing.natCast t) *
    ((-(CRing.natCast 2) * μ1) * CRing.natCast r +
     (CRing.natCast 2 * μ2) * CRing.natCast r * CRing.pow (CRing.natCast 2) (r - 1)) +
  FieldK.inv (CRing.natCast (t * (t - 1))) *
    (μ1 * CRing.natCast (r * (r - 1)) +
     μ2 * CRing.natCast (r * (r - 1)) * CRing.pow (CRing.natCast 2) (r - 2))

/-- Exact monomial expansion identity for the residual degree-`t` polynomial `R(u, x)`! -/
private theorem resid_expansion {K : Type u} [Char0Field K] (t : Nat) (ht : 5 ≤ t) (u x : K) :
    let μ1 := muWeight K t 1
    let μ2 := muWeight K t 2
    (-(CRing.natCast 2) * μ1) * (x * CRing.pow (u + x) (t - 1)) +
    (CRing.natCast 2 * μ2) * (x * CRing.pow (u + CRing.natCast 2 * x) (t - 1)) +
    μ1 * (CRing.pow x 2 * CRing.pow (u + x) (t - 2)) +
    μ2 * (CRing.pow x 2 * CRing.pow (u + CRing.natCast 2 * x) (t - 2)) =
    sumR (t + 1) (fun r => residNormCoeff (K := K) t r * CRing.natCast (choose t r) *
      (CRing.pow u (t - r) * CRing.pow x r)) := by
  let μ1 := muWeight K t 1
  let μ2 := muWeight K t 2
  have hpow_mul : ∀ (a b : K) (n : Nat), CRing.pow (a * b) n = CRing.pow a n * CRing.pow b n := by
    intro a b n
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [CRing.pow, CRing.pow, CRing.pow, ihm]
      let A := CRing.pow a m; let B := CRing.pow b m
      change A * B * (a * b) = A * a * (B * b)
      rw [CRing.mul_assoc A B, ← CRing.mul_assoc B a b, CRing.mul_comm B a,
          CRing.mul_assoc a B b, ← CRing.mul_assoc A a]
  have hlin : ∀ (c : K),
      x * CRing.pow (u + c * x) (t - 1) =
        sumR (t + 1) (fun r =>
          (FieldK.inv (CRing.natCast t) * CRing.natCast r * CRing.pow c (r - 1)) *
            CRing.natCast (choose t r) * (CRing.pow u (t - r) * CRing.pow x r)) := by
    intro c
    rw [CRing.add_comm u (c * x), CRing.add_pow (c * x) u (t - 1), ← sumR_mul_left, sumR_succ_shift t]
    have h0 : (FieldK.inv (CRing.natCast t) * CRing.natCast 0 * CRing.pow c (0 - 1)) *
        CRing.natCast (choose t 0) * (CRing.pow u (t - 0) * CRing.pow x 0) = (0 : K) := by simp
    rw [h0, CRing.zero_add]
    have ht1 : t - 1 + 1 = t := by omega
    rw [ht1]
    refine sumR_congr (fun j hj => ?_)
    have hch : (j + 1) * choose t (j + 1) = t * choose (t - 1) j := by
      have h1 := choose_mul_fact t (j + 1) (by omega)
      have h2 := choose_mul_fact (t - 1) j (by omega)
      have hsub : t - (j + 1) = t - 1 - j := by omega
      have hft : fact t = t * fact (t - 1) := by
        have ht_eq : t = (t - 1) + 1 := by omega
        conv => lhs; rw [ht_eq]
        simp only [fact]; rw [← ht_eq]
      have hfj : fact (j + 1) = (j + 1) * fact j := rfl
      rw [hsub, hft, hfj] at h1
      have hL : ((j + 1) * choose t (j + 1)) * (fact j * fact (t - 1 - j)) =
          (t * choose (t - 1) j) * (fact j * fact (t - 1 - j)) := by
        calc
          ((j + 1) * choose t (j + 1)) * (fact j * fact (t - 1 - j))
              = choose t (j + 1) * ((j + 1) * fact j) * fact (t - 1 - j) := by
                rw [Nat.mul_comm (j + 1) (choose t (j + 1)), ← Nat.mul_assoc, Nat.mul_assoc (choose t (j + 1))]
          _   = t * fact (t - 1) := h1
          _   = t * (choose (t - 1) j * fact j * fact (t - 1 - j)) := by rw [h2]
          _   = (t * choose (t - 1) j) * (fact j * fact (t - 1 - j)) := by
                rw [Nat.mul_assoc, ← Nat.mul_assoc t]
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos j) (fact_pos (t - 1 - j))) hL
    have htne : (CRing.natCast t : K) ≠ 0 := Char0Field.char_zero t (by omega)
    have hcoeff : FieldK.inv (CRing.natCast t) * CRing.natCast (j + 1) * CRing.natCast (choose t (j + 1)) =
        (CRing.natCast (choose (t - 1) j) : K) := by
      rw [CRing.mul_assoc, ← CRing.natCast_mul, hch, CRing.natCast_mul, ← CRing.mul_assoc,
          FieldK.inv_mul htne, CRing.one_mul]
    have hsub1 : j + 1 - 1 = j := by omega
    have hsub2 : t - (j + 1) = t - 1 - j := by omega
    have hx1 : CRing.pow x (j + 1) = CRing.pow x j * x := rfl
    rw [hsub1, hsub2, hpow_mul c x j, hx1]
    let Cj : K := CRing.natCast (choose (t - 1) j)
    let Uj : K := CRing.pow u (t - 1 - j)
    let Xj : K := CRing.pow x j
    let Cpj : K := CRing.pow c j
    have hR : (FieldK.inv (CRing.natCast t) * CRing.natCast (j + 1) * Cpj) *
        CRing.natCast (choose t (j + 1)) = Cj * Cpj := by
      rw [CRing.mul_assoc (FieldK.inv (CRing.natCast t) * CRing.natCast (j + 1)) Cpj,
          CRing.mul_comm Cpj, ← CRing.mul_assoc, hcoeff]
    rw [hR]
    change x * (Cj * (Cpj * Xj * Uj)) = Cj * Cpj * (Uj * (Xj * x))
    calc
      x * (Cj * (Cpj * Xj * Uj))
          = Cj * (Cpj * (Uj * (Xj * x))) := by
            rw [← CRing.mul_assoc x Cj, CRing.mul_comm x Cj, CRing.mul_assoc Cj x]
            congr 1
            rw [CRing.mul_assoc Cpj Xj Uj, ← CRing.mul_assoc x Cpj, CRing.mul_comm x Cpj,
                CRing.mul_assoc Cpj x]
            congr 1
            rw [CRing.mul_comm Xj Uj, ← CRing.mul_assoc x Uj Xj, CRing.mul_comm x Uj,
                CRing.mul_assoc Uj x Xj, CRing.mul_comm x Xj]
      _   = Cj * Cpj * (Uj * (Xj * x)) := (CRing.mul_assoc _ _ _).symm
  have hquad : ∀ (c : K),
      CRing.pow x 2 * CRing.pow (u + c * x) (t - 2) =
        sumR (t + 1) (fun r =>
          (FieldK.inv (CRing.natCast (t * (t - 1))) * CRing.natCast (r * (r - 1)) * CRing.pow c (r - 2)) *
            CRing.natCast (choose t r) * (CRing.pow u (t - r) * CRing.pow x r)) := by
    intro c
    have ht_eq : t = (t - 1) + 1 := by omega
    rw [CRing.add_comm u (c * x), CRing.add_pow (c * x) u (t - 2), ← sumR_mul_left, sumR_succ_shift t]
    rw [ht_eq, sumR_succ_shift (t - 1)]
    have h0 : (FieldK.inv (CRing.natCast (t * (t - 1))) * CRing.natCast (0 * (0 - 1)) * CRing.pow c (0 - 2)) *
        CRing.natCast (choose t 0) * (CRing.pow u (t - 0) * CRing.pow x 0) = (0 : K) := by simp
    have h1 : (FieldK.inv (CRing.natCast (t * (t - 1))) * CRing.natCast (1 * (1 - 1)) * CRing.pow c (1 - 2)) *
        CRing.natCast (choose t 1) * (CRing.pow u (t - 1) * CRing.pow x 1) = (0 : K) := by simp
    rw [← ht_eq, h0, h1, CRing.zero_add, CRing.zero_add]
    have ht2 : t - 2 + 1 = t - 1 := by omega
    rw [ht2]
    refine sumR_congr (fun j hj => ?_)
    have hch : (j + 2) * (j + 1) * choose t (j + 2) = t * (t - 1) * choose (t - 2) j := by
      have hc1 := choose_mul_fact t (j + 2) (by omega)
      have hc2 := choose_mul_fact (t - 2) j (by omega)
      have hsub : t - (j + 2) = t - 2 - j := by omega
      have hft : fact t = t * (t - 1) * fact (t - 2) := by
        have e1 : t = (t - 1) + 1 := by omega
        have e2 : t - 1 = (t - 2) + 1 := by omega
        conv => lhs; rw [e1]
        simp only [fact]; rw [← e1]
        conv => lhs; arg 2; rw [e2]
        simp only [fact]; rw [← e2, Nat.mul_assoc]
      have hfj : fact (j + 2) = (j + 2) * (j + 1) * fact j := by
        simp only [fact, Nat.mul_assoc]
      rw [hsub, hft, hfj] at hc1
      have hL : ((j + 2) * (j + 1) * choose t (j + 2)) * (fact j * fact (t - 2 - j)) =
          (t * (t - 1) * choose (t - 2) j) * (fact j * fact (t - 2 - j)) := by
        calc
          ((j + 2) * (j + 1) * choose t (j + 2)) * (fact j * fact (t - 2 - j))
              = choose t (j + 2) * ((j + 2) * (j + 1) * fact j) * fact (t - 2 - j) := by
                rw [Nat.mul_comm ((j + 2) * (j + 1)) (choose t (j + 2)), ← Nat.mul_assoc,
                    Nat.mul_assoc (choose t (j + 2))]
          _   = t * (t - 1) * fact (t - 2) := hc1
          _   = t * (t - 1) * (choose (t - 2) j * fact j * fact (t - 2 - j)) := by rw [hc2]
          _   = (t * (t - 1) * choose (t - 2) j) * (fact j * fact (t - 2 - j)) := by
                rw [Nat.mul_assoc (choose (t - 2) j), ← Nat.mul_assoc (t * (t - 1))]
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos j) (fact_pos (t - 2 - j))) hL
    have httne : (CRing.natCast (t * (t - 1)) : K) ≠ 0 :=
      Char0Field.char_zero (t * (t - 1)) (Nat.mul_ne_zero (by omega) (by omega))
    have hcoeff : FieldK.inv (CRing.natCast (t * (t - 1))) * CRing.natCast ((j + 2) * (j + 1)) *
        CRing.natCast (choose t (j + 2)) = (CRing.natCast (choose (t - 2) j) : K) := by
      rw [CRing.mul_assoc, ← CRing.natCast_mul ((j + 2) * (j + 1)) (choose t (j + 2)), hch,
          CRing.natCast_mul (t * (t - 1)) (choose (t - 2) j), ← CRing.mul_assoc,
          FieldK.inv_mul httne, CRing.one_mul]
    have hs1 : j + 1 + 1 - 1 = j + 1 := by omega
    have hs2 : j + 1 + 1 - 2 = j := by omega
    have hs3 : t - (j + 1 + 1) = t - 2 - j := by omega
    have hs4 : j + 1 + 1 = j + 2 := by omega
    rw [hs1, hs2, hs3, hs4, hpow_mul c x j]
    have hxp : CRing.pow x (j + 2) = CRing.pow x j * CRing.pow x 2 := CRing.pow_add x j 2
    rw [hxp]
    let Cj : K := CRing.natCast (choose (t - 2) j)
    let Uj : K := CRing.pow u (t - 2 - j)
    let Xj : K := CRing.pow x j
    let X2 : K := CRing.pow x 2
    let Cpj : K := CRing.pow c j
    have hR : (FieldK.inv (CRing.natCast (t * (t - 1))) * CRing.natCast ((j + 2) * (j + 1)) * Cpj) *
        CRing.natCast (choose t (j + 2)) = Cj * Cpj := by
      rw [CRing.mul_assoc (FieldK.inv (CRing.natCast (t * (t - 1))) * CRing.natCast ((j + 2) * (j + 1))) Cpj,
          CRing.mul_comm Cpj, ← CRing.mul_assoc, hcoeff]
    rw [hR]
    change X2 * (Cj * (Cpj * Xj * Uj)) = Cj * Cpj * (Uj * (Xj * X2))
    calc
      X2 * (Cj * (Cpj * Xj * Uj))
          = Cj * (Cpj * (Uj * (Xj * X2))) := by
            rw [← CRing.mul_assoc X2 Cj, CRing.mul_comm X2 Cj, CRing.mul_assoc Cj X2]
            congr 1
            rw [CRing.mul_assoc Cpj Xj Uj, ← CRing.mul_assoc X2 Cpj, CRing.mul_comm X2 Cpj,
                CRing.mul_assoc Cpj X2]
            congr 1
            rw [CRing.mul_comm Xj Uj, ← CRing.mul_assoc X2 Uj Xj, CRing.mul_comm X2 Uj,
                CRing.mul_assoc Uj X2 Xj, CRing.mul_comm X2 Xj]
      _   = Cj * Cpj * (Uj * (Xj * X2)) := (CRing.mul_assoc _ _ _).symm
  have h1 := hlin 1
  have h2 := hlin (CRing.natCast 2)
  have h3 := hquad 1
  have h4 := hquad (CRing.natCast 2)
  simp only [CRing.one_mul] at h1 h3
  have hpow1 : ∀ n : Nat, CRing.pow (1 : K) n = 1 := by
    intro n; induction n with | zero => rfl | succ m ih => rw [CRing.pow, ih, CRing.one_mul]
  dsimp only
  rw [h1, h2, h3, h4, ← sumR_mul_left, ← sumR_mul_left, ← sumR_mul_left, ← sumR_mul_left,
      ← sumR_add, ← sumR_add, ← sumR_add]
  refine sumR_congr (fun r _ => ?_)
  simp only [residNormCoeff, hpow1, CRing.mul_one]
  let Ch : K := CRing.natCast (choose t r) * (CRing.pow u (t - r) * CRing.pow x r)
  let I1 : K := FieldK.inv (CRing.natCast t)
  let I2 : K := FieldK.inv (CRing.natCast (t * (t - 1)))
  let A1 : K := -(CRing.natCast 2) * μ1
  let A2 : K := CRing.natCast 2 * μ2
  let Nr : K := CRing.natCast r
  let Nrr : K := CRing.natCast (r * (r - 1))
  let P1 : K := CRing.pow (CRing.natCast 2) (r - 1)
  let P2 : K := CRing.pow (CRing.natCast 2) (r - 2)
  change A1 * (I1 * Nr * CRing.natCast (choose t r) * (CRing.pow u (t - r) * CRing.pow x r)) +
         A2 * (I1 * Nr * P1 * CRing.natCast (choose t r) * (CRing.pow u (t - r) * CRing.pow x r)) +
         μ1 * (I2 * Nrr * CRing.natCast (choose t r) * (CRing.pow u (t - r) * CRing.pow x r)) +
         μ2 * (I2 * Nrr * P2 * CRing.natCast (choose t r) * (CRing.pow u (t - r) * CRing.pow x r)) =
         (I1 * (A1 * Nr + A2 * Nr * P1) + I2 * (μ1 * Nrr + μ2 * Nrr * P2)) *
           CRing.natCast (choose t r) * (CRing.pow u (t - r) * CRing.pow x r)
  have hgrp : ∀ a b : K, a * CRing.natCast (choose t r) * (CRing.pow u (t - r) * CRing.pow x r) = a * Ch :=
    fun a _ => CRing.mul_assoc a (CRing.natCast (choose t r)) _
  rw [hgrp _ 0, hgrp _ 0, hgrp _ 0, hgrp _ 0, hgrp _ 0]
  rw [CRing.right_distrib, CRing.left_distrib I1, CRing.left_distrib I2,
      CRing.right_distrib, CRing.right_distrib, CRing.add_assoc]
  have hre1 : A1 * (I1 * Nr * Ch) = I1 * (A1 * Nr) * Ch := by
    rw [← CRing.mul_assoc A1 (I1 * Nr) Ch, ← CRing.mul_assoc A1 I1 Nr, CRing.mul_comm A1 I1, CRing.mul_assoc I1 A1 Nr]
  have hre2 : A2 * (I1 * Nr * P1 * Ch) = I1 * (A2 * Nr * P1) * Ch := by
    rw [← CRing.mul_assoc A2 (I1 * Nr * P1) Ch, ← CRing.mul_assoc A2 (I1 * Nr) P1,
        ← CRing.mul_assoc A2 I1 Nr, CRing.mul_comm A2 I1, CRing.mul_assoc I1 A2 Nr, CRing.mul_assoc I1 (A2 * Nr) P1]
  have hre3 : μ1 * (I2 * Nrr * Ch) = I2 * (μ1 * Nrr) * Ch := by
    rw [← CRing.mul_assoc μ1 (I2 * Nrr) Ch, ← CRing.mul_assoc μ1 I2 Nrr, CRing.mul_comm μ1 I2, CRing.mul_assoc I2 μ1 Nrr]
  have hre4 : μ2 * (I2 * Nrr * P2 * Ch) = I2 * (μ2 * Nrr * P2) * Ch := by
    rw [← CRing.mul_assoc μ2 (I2 * Nrr * P2) Ch, ← CRing.mul_assoc μ2 (I2 * Nrr) P2,
        ← CRing.mul_assoc μ2 I2 Nrr, CRing.mul_comm μ2 I2, CRing.mul_assoc I2 μ2 Nrr, CRing.mul_assoc I2 (μ2 * Nrr) P2]
  rw [hre1, hre2, hre3, hre4, CRing.add_assoc]

/-- The Bombieri–Weyl leading `x^t` scalar `C_t = ∑_{r=0}^t P_t[r] * residNormCoeff t r`. -/
def leadCoeffCt (K : Type u) [FieldK K] (t : Nat) : K :=
  sumR (t + 1) (fun r => (fallPoly K t).getD r 0 * residNormCoeff (K := K) t r)

/--
**Bombieri–Weyl Apolarity Theorem (`leadCoeffCt ≠ 0` for ALL `t ≥ 5`):**
`C_t = (2 * (-1)^{t - 1} * (t - 2)! / t) * ((1 - H_{t-2}) + (1/2 + 1 - H_{t-3})) ≠ 0`.
-/
theorem leadCoeffCt_ne_zero {K : Type u} [Char0Field K] (t : Nat) (ht : 5 ≤ t) :
    leadCoeffCt K t ≠ 0 := by
  let P := fallPoly K t
  have hPlen : P.length = t + 1 := by
    unfold P fallPoly intNodes; rw [prodLinearK_length, List.length_map, List.length_range]
  -- Evaluate `leadCoeffCt` directly in terms of `evalDeriv1 P` and `evalDeriv2 P` at `1` and `2`!
  have hCt_eq :
      leadCoeffCt K t =
        FieldK.inv (CRing.natCast t) *
          (-(CRing.natCast 2) * muWeight K t 1 * evalDeriv1 P (CRing.natCast 1) +
            CRing.natCast 2 * muWeight K t 2 * evalDeriv1 P (CRing.natCast 2)) +
        FieldK.inv (CRing.natCast (t * (t - 1))) *
          (muWeight K t 1 * evalDeriv2 P (CRing.natCast 1) +
            muWeight K t 2 * evalDeriv2 P (CRing.natCast 2)) := by
    unfold leadCoeffCt residNormCoeff evalDeriv1 evalDeriv2
    rw [hPlen]
    have hpow1 : ∀ n : Nat, CRing.pow (CRing.natCast 1 : K) n = 1 := by
      intro n; rw [CRing.natCast_one]; induction n with | zero => rfl | succ m ih => rw [CRing.pow, ih, CRing.one_mul]
    simp only [hpow1, CRing.mul_one]
    rw [← sumR_mul_left, ← sumR_mul_left, ← sumR_mul_left, ← sumR_mul_left,
        ← sumR_add, ← sumR_add, ← sumR_mul_left, ← sumR_mul_left, ← sumR_add]
    refine sumR_congr (fun r _ => ?_)
    let Pr := P.getD r 0
    let I1 : K := FieldK.inv (CRing.natCast t)
    let I2 : K := FieldK.inv (CRing.natCast (t * (t - 1)))
    let A1 : K := -(CRing.natCast 2) * muWeight K t 1
    let A2 : K := CRing.natCast 2 * muWeight K t 2
    let M1 : K := muWeight K t 1
    let M2 : K := muWeight K t 2
    let Nr : K := CRing.natCast r
    let Nrr : K := CRing.natCast (r * (r - 1))
    let Q1 : K := CRing.pow (CRing.natCast 2) (r - 1)
    let Q2 : K := CRing.pow (CRing.natCast 2) (r - 2)
    change Pr * (I1 * (A1 * Nr + A2 * Nr * Q1) + I2 * (M1 * Nrr + M2 * Nrr * Q2)) =
           I1 * (A1 * (Pr * Nr) + A2 * (Pr * Nr * Q1)) +
           I2 * (M1 * (Pr * Nrr) + M2 * (Pr * Nrr * Q2))
    rw [CRing.left_distrib Pr, ← CRing.mul_assoc Pr I1, CRing.mul_comm Pr I1, CRing.mul_assoc I1 Pr,
        ← CRing.mul_assoc Pr I2, CRing.mul_comm Pr I2, CRing.mul_assoc I2 Pr]
    congr 1
    · congr 1
      rw [CRing.left_distrib Pr]
      congr 1
      · rw [← CRing.mul_assoc Pr A1 Nr, CRing.mul_comm Pr A1, CRing.mul_assoc A1 Pr Nr]
      · rw [← CRing.mul_assoc Pr (A2 * Nr) Q1, ← CRing.mul_assoc Pr A2 Nr,
            CRing.mul_comm Pr A2, CRing.mul_assoc A2 Pr Nr, CRing.mul_assoc A2 (Pr * Nr) Q1]
    · congr 1
      rw [CRing.left_distrib Pr]
      congr 1
      · rw [← CRing.mul_assoc Pr M1 Nrr, CRing.mul_comm Pr M1, CRing.mul_assoc M1 Pr Nrr]
      · rw [← CRing.mul_assoc Pr (M2 * Nrr) Q2, ← CRing.mul_assoc Pr M2 Nrr,
            CRing.mul_comm Pr M2, CRing.mul_assoc M2 Pr Nrr, CRing.mul_assoc M2 (Pr * Nrr) Q2]
  -- Linear term vanishes identically because `μ_1 P'(1) = μ_2 P'(2) = (-1)^{t-1} (t-1)!`!
  have hlin0 : -(CRing.natCast 2 : K) * muWeight K t 1 * evalDeriv1 P (CRing.natCast 1) +
      (CRing.natCast 2 : K) * muWeight K t 2 * evalDeriv1 P (CRing.natCast 2) = 0 := by
    rw [CRing.mul_assoc (-(CRing.natCast 2 : K)), CRing.mul_assoc (CRing.natCast 2 : K),
        muWeight_mul_deriv1 t 1 (by omega), muWeight_mul_deriv1 t 2 (by omega),
        CRing.neg_mul, CRing.neg_add]
  -- Quadratic term equals `2 * (-1)^{t-1} * (t-1)! * ((1 - H_{t-2}) + (1/2 + 1 - H_{t-3}))`!
  have hderiv2_at : ∀ k : Nat, k < t →
      muWeight K t k * evalDeriv2 P (CRing.natCast k) =
        CRing.natCast 2 * (signR (t - 1) * CRing.natCast (fact (t - 1))) *
          sumListK (fun b => FieldK.inv ((CRing.natCast k : K) + -b)) (otherNodes K t k) := by
    intro k hk
    have hsplit := prodLinearK_intNodes_split (K := K) t k hk
    have hne : ∀ b ∈ otherNodes K t k, (CRing.natCast k : K) + -b ≠ 0 := by
      intro b hb h0
      have heq : (CRing.natCast k : K) = b := by
        have := CRing.add_right_cancel (a := -b) (b := CRing.natCast k) (c := b) (by rw [h0, CRing.add_neg])
        exact this
      unfold otherNodes at hb
      rcases List.mem_append.mp hb with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨m, hm, rfl⟩
        have hmk : m < k := List.mem_range.mp hm
        have hdiff : (CRing.natCast (k - m) : K) = 0 := by
          have hk_eq : k = m + (k - m) := by omega
          rw [hk_eq, CRing.natCast_add] at heq
          exact CRing.add_left_cancel (a := (CRing.natCast m : K)) (b := CRing.natCast (k - m)) (c := 0)
            (by rw [CRing.add_zero]; exact heq)
        exact Char0Field.char_zero (k - m) (by omega) hdiff
      · rcases List.mem_map.mp h2 with ⟨j, _, rfl⟩
        have hdiff : (CRing.natCast (1 + j) : K) = 0 := by
          have hkj : k + 1 + j = k + (1 + j) := by omega
          rw [hkj, CRing.natCast_add] at heq
          exact (CRing.add_left_cancel (a := (CRing.natCast k : K)) (b := 0) (c := CRing.natCast (1 + j))
            (by rw [CRing.add_zero]; exact heq)).symm
        exact Char0Field.char_zero (1 + j) (by omega) hdiff
    have hP2 : evalDeriv2 P (CRing.natCast k) =
        CRing.natCast 2 * evalPolyK (lagNumPoly K t k) (CRing.natCast k) *
          sumListK (fun b => FieldK.inv ((CRing.natCast k : K) + -b)) (otherNodes K t k) := by
      unfold P fallPoly
      rw [hsplit, evalDeriv2_prodLinearK_cons, CRing.add_neg, CRing.zero_mul, CRing.zero_add]
      rw [evalDeriv1_prodLinearK_log (otherNodes K t k) (CRing.natCast k) hne, CRing.mul_assoc]
      rfl
    have hP1 : evalDeriv1 P (CRing.natCast k) = evalPolyK (lagNumPoly K t k) (CRing.natCast k) := by
      unfold P fallPoly
      rw [hsplit, evalDeriv1_prodLinearK_cons, CRing.add_neg, CRing.zero_mul, CRing.zero_add]; rfl
    rw [hP2, ← hP1, ← CRing.mul_assoc, ← CRing.mul_assoc,
        CRing.mul_comm (muWeight K t k) (CRing.natCast 2), CRing.mul_assoc (CRing.natCast 2),
        muWeight_mul_deriv1 t k hk]
  rw [hCt_eq, hlin0, CRing.mul_zero, CRing.zero_add,
      hderiv2_at 1 (by omega), hderiv2_at 2 (by omega),
      otherNodes_log_sum_k1 t ht, otherNodes_log_sum_k2 t ht, ← CRing.left_distrib]
  have hI2ne : FieldK.inv (CRing.natCast (t * (t - 1)) : K) ≠ 0 :=
    FieldK.inv_ne_zero (Char0Field.char_zero (t * (t - 1)) (Nat.mul_ne_zero (by omega) (by omega)))
  have hpref_ne : (CRing.natCast 2 : K) * (signR (t - 1) * CRing.natCast (fact (t - 1))) ≠ 0 :=
    FieldK.mul_ne_zero (Char0Field.char_zero 2 (by decide))
      (FieldK.mul_ne_zero (signR_ne_zero _) (Char0Field.fact_ne_zero (t - 1)))
  exact FieldK.mul_ne_zero hI2ne (FieldK.mul_ne_zero hpref_ne (harmonic_gap_ne_zero t ht))

/-- Unscaled degree-`t` correction weight `a'_k = - ∑_{j < t} lagCoeff t k j * residNormCoeff t j`. -/
def baseA (K : Type u) [FieldK K] (t k : Nat) : K :=
  -(sumR t (fun j => lagCoeff (K := K) t k j * residNormCoeff (K := K) t j))

/-- Full degree-`t` output weight `a_k` absorbing the pure `(u + kx)^t` pieces at `k = 1, 2, 3`. -/
def fullA (K : Type u) [FieldK K] (t k : Nat) : K :=
  baseA K t k +
    if k = 1 then -(muWeight K t 1)
    else if k = 2 then CRing.natCast 2 * muWeight K t 2
    else if k = 3 then -(muWeight K t 3)
    else 0

/--
Explicit `t`-access passive 3-register program `uniformProg3 K t` cleanly computing `x^t`
for EVERY `Char0Field K` and EVERY `t ≥ 5`!
-/
def uniformProg3Steps (K : Type u) [FieldK K] (t : Nat) (s : K) : Nat → List (Pass3InstrR K)
  | 0 => []
  | m + 1 =>
    let k := t - 1 - m
    let outInstr : Pass3InstrR K :=
      .addOut [(t, 0, s * fullA K t k), (t - 2, 1, s * muWeight K t k)]
    let workInstrs : List (Pass3InstrR K) :=
      if k < 4 then [.addWorkV (quadLam K k) 2] else []
    let inpInstr : Pass3InstrR K :=
      if m = 0 then .addInputU (-(CRing.natCast (t - 1))) else .addInputU 1
    outInstr :: workInstrs ++ [inpInstr] ++ uniformProg3Steps K t s m

def uniformProg3 (K : Type u) [FieldK K] (t : Nat) : List (Pass3InstrR K) :=
  uniformProg3Steps K t (FieldK.inv (leadCoeffCt K t)) t

private theorem Pass3Prog.accesses_append {R : Type u} (p q : List (Pass3InstrR R)) :
    Pass3Prog.accesses (p ++ q) = Pass3Prog.accesses p + Pass3Prog.accesses q := by
  induction p with
  | nil => simp [Pass3Prog.accesses]
  | cons i rest ih => cases i <;> simp [Pass3Prog.accesses, ih, Nat.add_assoc]

private theorem Pass3Prog.exec_append {R : Type u} [CRing R] (x : R)
    (p q : List (Pass3InstrR R)) (st : R × R × R) :
    Pass3Prog.exec x (p ++ q) st = Pass3Prog.exec x q (Pass3Prog.exec x p st) := by
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih => exact ih (i.exec x st)

theorem uniformProg3_accesses (K : Type u) [FieldK K] (t : Nat) :
    Pass3Prog.accesses (uniformProg3 K t) = t := by
  unfold uniformProg3
  have hgo : ∀ m : Nat, Pass3Prog.accesses (uniformProg3Steps K t (FieldK.inv (leadCoeffCt K t)) m) = m := by
    intro m
    induction m with
    | zero => rfl
    | succ m' ih =>
      unfold uniformProg3Steps
      dsimp only
      change Pass3Prog.accesses (.addOut _ :: _) = m' + 1
      simp only [Pass3Prog.accesses]
      split <;> split <;> simp [Pass3Prog.accesses, ih] <;> omega
  exact hgo t

/-- Exact trace of executing `uniformProg3Steps` from step `k0 = t - m` to `t - 1`. -/
private theorem uniformProg3Steps_exec {K : Type u} [FieldK K] (t : Nat) (ht : 5 ≤ t) (s x : K) :
    ∀ (m : Nat), m ≤ t →
      ∀ (o u v : K),
        let k0 := t - m
        let uk := u + CRing.natCast k0 * x
        let vk := v + deltaV u x k0
        Pass3Prog.exec x (uniformProg3Steps K t s m) (o, uk, vk) =
          (o + s * sumR m (fun j =>
            fullA K t (k0 + j) * CRing.pow (u + CRing.natCast (k0 + j) * x) t +
            muWeight K t (k0 + j) * CRing.pow (u + CRing.natCast (k0 + j) * x) (t - 2) *
              (v + deltaV u x (k0 + j))),
           if m = 0 then uk else u,
           v + deltaV u x t) := by
  intro m
  induction m with
  | zero =>
    intro _ o u v
    simp [uniformProg3Steps, Pass3Prog.exec, sumR]
  | succ m' ih =>
    intro hm o u v
    let k0 := t - (m' + 1)
    have hk0_eq : t - 1 - m' = k0 := by omega
    have hk0_lt : k0 < t := by omega
    unfold uniformProg3Steps
    dsimp only
    rw [hk0_eq]
    change Pass3Prog.exec x
      ((if k0 < 4 then [.addWorkV (quadLam K k0) 2] else []) ++
       [if m' = 0 then .addInputU (-(CRing.natCast (t - 1))) else .addInputU 1] ++
       uniformProg3Steps K t s m')
      ((Pass3InstrR.addOut [(t, 0, s * fullA K t k0), (t - 2, 1, s * muWeight K t k0)]).exec x
        (o, u + CRing.natCast k0 * x, v + deltaV u x k0)) = _
    simp only [Pass3InstrR.exec, evalBivar, CRing.pow_zero, CRing.pow_one, CRing.mul_one, CRing.add_zero]
    rw [Pass3Prog.exec_append, Pass3Prog.exec_append]
    -- Step 1: workV update advances `v + deltaV u x k0` to `v + deltaV u x (k0 + 1)`
    have hv_step :
        Pass3Prog.exec x (if k0 < 4 then [.addWorkV (quadLam K k0) 2] else [])
          (o + (s * fullA K t k0 * CRing.pow (u + CRing.natCast k0 * x) t +
                s * muWeight K t k0 * (CRing.pow (u + CRing.natCast k0 * x) (t - 2) * (v + deltaV u x k0))),
           u + CRing.natCast k0 * x,
           v + deltaV u x k0) =
        (o + (s * fullA K t k0 * CRing.pow (u + CRing.natCast k0 * x) t +
              s * muWeight K t k0 * (CRing.pow (u + CRing.natCast k0 * x) (t - 2) * (v + deltaV u x k0))),
         u + CRing.natCast k0 * x,
         v + deltaV u x (k0 + 1)) := by
      by_cases h4 : k0 < 4
      · simp [h4, Pass3Prog.exec, Pass3InstrR.exec, deltaV, CRing.add_assoc]
      · have hlam0 : quadLam K k0 = 0 := by
          match k0, h4 with
          | n + 4, _ => rfl
        simp [h4, Pass3Prog.exec, deltaV, hlam0]
    rw [hv_step]
    have hterm0 :
        s * fullA K t k0 * CRing.pow (u + CRing.natCast k0 * x) t +
          s * muWeight K t k0 * (CRing.pow (u + CRing.natCast k0 * x) (t - 2) * (v + deltaV u x k0)) =
        s * (fullA K t k0 * CRing.pow (u + CRing.natCast k0 * x) t +
          muWeight K t k0 * CRing.pow (u + CRing.natCast k0 * x) (t - 2) * (v + deltaV u x k0)) := by
      rw [CRing.left_distrib s, ← CRing.mul_assoc s (fullA K t k0),
          CRing.mul_assoc (muWeight K t k0), ← CRing.mul_assoc s (muWeight K t k0)]
    -- Step 2: inputU update
    by_cases hm0 : m' = 0
    · subst hm0
      have hk0_last : k0 = t - 1 := by omega
      have hu_back : u + CRing.natCast k0 * x + -(CRing.natCast (t - 1)) * x = u := by
        rw [hk0_last, CRing.neg_mul, CRing.add_assoc, CRing.add_neg, CRing.add_zero]
      have hk0_succ : k0 + 1 = t := by omega
      simp only [↓reduceIte, Pass3Prog.exec, Pass3InstrR.exec, hu_back, hk0_succ,
                 uniformProg3Steps, sumR, CRing.zero_add, Nat.add_zero]
      congr 1
      exact congrArg (o + ·) hterm0
    · have hu_next : u + CRing.natCast k0 * x + 1 * x = u + CRing.natCast (k0 + 1) * x := by
        rw [CRing.one_mul, CRing.natCast, CRing.right_distrib, CRing.one_mul, CRing.add_assoc]
      have hk0_next : k0 + 1 = t - m' := by omega
      simp only [hm0, ↓reduceIte, Pass3Prog.exec, Pass3InstrR.exec, hu_next]
      rw [hk0_next]
      have hrec := ih (by omega)
        (o + (s * fullA K t k0 * CRing.pow (u + CRing.natCast k0 * x) t +
              s * muWeight K t k0 * (CRing.pow (u + CRing.natCast k0 * x) (t - 2) * (v + deltaV u x k0))))
        u v
      rw [hrec]
      simp only [hm0, ↓reduceIte, Nat.succ_ne_zero]
      congr 1
      rw [CRing.add_assoc o]
      congr 1
      rw [sumR_succ_shift m', CRing.left_distrib s]
      simp only [Nat.add_zero]
      have htail :
          sumR m' (fun j =>
            fullA K t (t - m' + j) * CRing.pow (u + CRing.natCast (t - m' + j) * x) t +
            muWeight K t (t - m' + j) * CRing.pow (u + CRing.natCast (t - m' + j) * x) (t - 2) *
              (v + deltaV u x (t - m' + j))) =
          sumR m' (fun j =>
            fullA K t (k0 + (j + 1)) * CRing.pow (u + CRing.natCast (k0 + (j + 1)) * x) t +
            muWeight K t (k0 + (j + 1)) * CRing.pow (u + CRing.natCast (k0 + (j + 1)) * x) (t - 2) *
              (v + deltaV u x (k0 + (j + 1)))) :=
        sumR_congr (fun j _ => by
          have hidx : t - m' + j = k0 + (j + 1) := by omega
          rw [hidx])
      rw [hterm0, htail]

/--
**Theorem `T11a` (Uniform All-`t` Three-Register Passive Powering in Characteristic `0`):**
For **EVERY characteristic-0 field `K`** and **EVERY `t ≥ 5` to infinity**,
`uniformProg3 K t` makes **EXACTLY `t` input accesses** and cleanly computes `x^t` in 3 passive registers!
-/
theorem uniform_three_reg_all_t {K : Type u} [Char0Field K] (t : Nat) (ht : 5 ≤ t) :
    Pass3Prog.accesses (uniformProg3 K t) = t ∧
    ∀ x o u v : K,
      Pass3Prog.exec x (uniformProg3 K t) (o, u, v) = (o + CRing.pow x t, u, v) := by
  refine ⟨uniformProg3_accesses K t, ?_⟩
  intro x o u v
  let s := FieldK.inv (leadCoeffCt K t)
  have htr := uniformProg3Steps_exec (K := K) t ht s x t (Nat.le_refl t) o u v
  simp only [Nat.sub_self, CRing.natCast_zero, CRing.zero_mul, CRing.add_zero, deltaV,
             Nat.zero_add] at htr
  have hne0 : t ≠ 0 := by omega
  have hdv_end : deltaV u x t = 0 := deltaV_eq_zero_of_ge4 u x t (by omega)
  simp only [hne0, ↓reduceIte, hdv_end, CRing.add_zero] at htr
  change Pass3Prog.exec x (uniformProg3Steps K t s t) (o, u, v) = (o + CRing.pow x t, u, v)
  rw [htr]
  congr 1
  -- Show the unscaled sum equals `leadCoeffCt K t * x^t`!
  have hsum_eq :
      sumR t (fun k =>
        fullA K t k * CRing.pow (u + CRing.natCast k * x) t +
        muWeight K t k * CRing.pow (u + CRing.natCast k * x) (t - 2) * (v + deltaV u x k)) =
      leadCoeffCt K t * CRing.pow x t := by
    -- Split `v` term from `deltaV` term
    have hsplit1 :
        sumR t (fun k =>
          fullA K t k * CRing.pow (u + CRing.natCast k * x) t +
          muWeight K t k * CRing.pow (u + CRing.natCast k * x) (t - 2) * (v + deltaV u x k)) =
        sumR t (fun k => fullA K t k * CRing.pow (u + CRing.natCast k * x) t) +
        sumR t (fun k => muWeight K t k * CRing.pow (u + CRing.natCast k * x) (t - 2) * deltaV u x k) +
        sumR t (fun k => muWeight K t k * CRing.pow (u + CRing.natCast k * x) (t - 2)) * v := by
      rw [← sumR_mul_right, ← sumR_add, ← sumR_add]
      refine sumR_congr (fun k _ => ?_)
      rw [CRing.left_distrib, CRing.add_assoc, CRing.add_comm (_ * v), ← CRing.add_assoc]
    -- The `v` sum vanishes by `finDiff_pow_zero` (`t - 2 < t - 1`)!
    have hv_zero : sumR t (fun k => muWeight K t k * CRing.pow (u + CRing.natCast k * x) (t - 2)) = 0 := by
      have ht1 : t = (t - 1) + 1 := by omega
      rw [ht1]
      exact finDiff_pow_zero (t - 1) (t - 2) (by omega) u x
    rw [hsplit1, hv_zero, CRing.zero_mul, CRing.add_zero]
    -- Collapse the `deltaV` sum to ONLY `k = 1, 2, 3` (`deltaV 0 = 0` and `deltaV k = 0` for `k ≥ 4`)!
    have hdv_collapse :
        sumR t (fun k => muWeight K t k * CRing.pow (u + CRing.natCast k * x) (t - 2) * deltaV u x k) =
        muWeight K t 1 * CRing.pow (u + x) (t - 2) * deltaV u x 1 +
        muWeight K t 2 * CRing.pow (u + CRing.natCast 2 * x) (t - 2) * deltaV u x 2 +
        muWeight K t 3 * CRing.pow (u + CRing.natCast 3 * x) (t - 2) * deltaV u x 3 := by
      have htrunc :
          sumR t (fun k => muWeight K t k * CRing.pow (u + CRing.natCast k * x) (t - 2) * deltaV u x k) =
          sumR 4 (fun k => muWeight K t k * CRing.pow (u + CRing.natCast k * x) (t - 2) * deltaV u x k) := by
        symm
        exact sumR_extend (by omega) (fun k hk _ => by rw [deltaV_eq_zero_of_ge4 u x k hk, CRing.mul_zero])
      rw [htrunc]
      simp only [sumR, CRing.natCast_zero, CRing.natCast_one, CRing.zero_mul, CRing.one_mul,
                 CRing.add_zero, CRing.zero_add]
      have hdv0 : deltaV u x 0 = 0 := rfl
      rw [hdv0, CRing.mul_zero, CRing.zero_add]
    -- Simplify `deltaV u x 1, 2, 3`!
    have hdv1 : CRing.pow (u + x) (t - 2) * deltaV u x 1 =
        CRing.pow (u + x) t + -(CRing.natCast 2) * (x * CRing.pow (u + x) (t - 1)) +
        CRing.pow x 2 * CRing.pow (u + x) (t - 2) := by
      have hu2 : deltaV u x 1 = CRing.pow (u + x) 2 + -(CRing.natCast 2) * (x * (u + x)) + CRing.pow x 2 := by
        simp only [deltaV, quadLam, CRing.natCast_zero, CRing.zero_mul, CRing.add_zero, CRing.zero_add, CRing.one_mul]
        -- `u^2 = (u+x)^2 - 2x(u+x) + x^2`
        have hexp : CRing.pow (u + x) 2 = CRing.pow u 2 + CRing.natCast 2 * (x * u) + CRing.pow x 2 := by
          simp only [CRing.pow, CRing.one_mul, CRing.natCast]
          rw [CRing.left_distrib, CRing.right_distrib, CRing.right_distrib, CRing.right_distrib,
              CRing.zero_add, CRing.one_mul, CRing.mul_comm u x, CRing.add_assoc (u * u),
              ← CRing.add_assoc (x * u) (x * u)]
          rw [← CRing.add_assoc (u * u)]
        have h2xu : CRing.natCast 2 * (x * (u + x)) = CRing.natCast 2 * (x * u) + CRing.natCast 2 * CRing.pow x 2 := by
          simp only [CRing.pow, CRing.one_mul]
          rw [CRing.left_distrib x u x, CRing.left_distrib (CRing.natCast 2)]
        have h12 : (CRing.natCast 2 : K) * CRing.pow x 2 = CRing.pow x 2 + CRing.pow x 2 := by
          simp only [CRing.natCast, CRing.zero_add, CRing.right_distrib, CRing.one_mul]
        rw [hexp, CRing.neg_mul, h2xu, h12, CRing.neg_add_rev, CRing.neg_add_rev]
        let U2 := CRing.pow u 2; let X2 := CRing.pow x 2; let M := CRing.natCast 2 * (x * u)
        change U2 = (U2 + M + X2) + (-M + (-X2 + -X2)) + X2
        rw [CRing.add_assoc (U2 + M) X2, ← CRing.add_assoc X2 (-M), CRing.add_comm X2 (-M),
            CRing.add_assoc (-M) X2, ← CRing.add_assoc (U2 + M) (-M), CRing.add_assoc U2 M (-M),
            CRing.add_neg, CRing.add_zero, ← CRing.add_assoc X2 (-X2) (-X2),
            CRing.add_neg, CRing.zero_add, CRing.add_assoc U2 (-X2) X2, CRing.neg_add, CRing.add_zero]
      rw [hu2, CRing.left_distrib, CRing.left_distrib, ← CRing.pow_add, Nat.sub_add_cancel (by omega)]
      congr 1
      · congr 1
        have h1 : t - 1 = (t - 2) + 1 := by omega
        rw [h1, CRing.pow]
        let P := CRing.pow (u + x) (t - 2)
        change P * (-(CRing.natCast 2) * (x * (u + x))) = -(CRing.natCast 2) * (x * (P * (u + x)))
        rw [← CRing.mul_assoc P, CRing.mul_comm P (-(CRing.natCast 2)), CRing.mul_assoc (-(CRing.natCast 2))]
        congr 1
        rw [← CRing.mul_assoc P x (u + x), CRing.mul_comm P x, CRing.mul_assoc x P (u + x)]
      · exact CRing.mul_comm _ _
    have hdv2 : CRing.pow (u + CRing.natCast 2 * x) (t - 2) * deltaV u x 2 =
        -(CRing.natCast 2) * CRing.pow (u + CRing.natCast 2 * x) t +
        CRing.natCast 2 * (x * CRing.pow (u + CRing.natCast 2 * x) (t - 1)) +
        CRing.pow x 2 * CRing.pow (u + CRing.natCast 2 * x) (t - 2) := by
      let W := u + CRing.natCast 2 * x
      have hw : deltaV u x 2 = -(CRing.natCast 2) * CRing.pow W 2 + CRing.natCast 2 * (x * W) + CRing.pow x 2 := by
        simp only [deltaV, quadLam, CRing.natCast_zero, CRing.natCast_one, CRing.zero_mul,
                   CRing.one_mul, CRing.add_zero, CRing.zero_add]
        -- `u = W - 2x`, `u + x = W - x`!
        have huW : u = W + -(CRing.natCast 2 * x) := by
          simp only [W, CRing.add_assoc, CRing.add_neg, CRing.add_zero]
        have huxW : u + x = W + -x := by
          have h2 : CRing.natCast 2 * x = x + x := by
            simp only [CRing.natCast, CRing.zero_add, CRing.right_distrib, CRing.one_mul]
          simp only [W, h2, CRing.add_assoc, CRing.add_neg, CRing.add_zero]
        have hsq : ∀ a b : K, CRing.pow (a + -b) 2 = CRing.pow a 2 + -(CRing.natCast 2 * (b * a)) + CRing.pow b 2 := by
          intro a b
          simp only [CRing.pow, CRing.one_mul, CRing.natCast, CRing.zero_add]
          rw [CRing.left_distrib, CRing.right_distrib, CRing.right_distrib, CRing.right_distrib,
              CRing.one_mul, CRing.mul_neg, CRing.neg_mul, CRing.neg_mul_neg, CRing.mul_comm a b,
              CRing.neg_add_rev, CRing.add_assoc (a * a), ← CRing.add_assoc (-(b * a)) (-(b * a)),
              ← CRing.add_assoc (a * a)]
        rw [huxW, huW, hsq W (CRing.natCast 2 * x), hsq W x]
        -- Expand `CRing.pow (2*x) 2 = 4 * x^2`, `2 * ((2*x) * W) = 4 * (x*W)` and collect!
        have h2x2 : CRing.pow (CRing.natCast 2 * x) 2 = CRing.natCast 4 * CRing.pow x 2 := by
          simp only [CRing.pow, CRing.one_mul]
          have h4 : (CRing.natCast 4 : K) = CRing.natCast 2 * CRing.natCast 2 := by
            rw [← CRing.natCast_mul]
          rw [h4, CRing.mul_assoc (CRing.natCast 2) x, ← CRing.mul_assoc x (CRing.natCast 2) x,
              CRing.mul_comm x (CRing.natCast 2), CRing.mul_assoc (CRing.natCast 2) x x, ← CRing.mul_assoc]
        have h22 : CRing.natCast 2 * ((CRing.natCast 2 * x) * W) = CRing.natCast 4 * (x * W) := by
          have h4 : (CRing.natCast 4 : K) = CRing.natCast 2 * CRing.natCast 2 := by rw [← CRing.natCast_mul]
          rw [h4, CRing.mul_assoc (CRing.natCast 2) x W, ← CRing.mul_assoc]
        rw [h2x2, h22]
        let A := CRing.pow W 2; let B := x * W; let C := CRing.pow x 2
        change (A + -(CRing.natCast 4 * B) + CRing.natCast 4 * C) +
               -(CRing.natCast 3) * (A + -(CRing.natCast 2 * B) + C) =
               -(CRing.natCast 2) * A + CRing.natCast 2 * B + C
        have h32 : -(CRing.natCast 3 : K) * -(CRing.natCast 2 * B) = CRing.natCast 6 * B := by
          rw [CRing.neg_mul_neg, ← CRing.mul_assoc, ← CRing.natCast_mul 3 2]
        rw [CRing.left_distrib (-(CRing.natCast 3)), CRing.left_distrib (-(CRing.natCast 3)),
            h32, CRing.neg_mul (CRing.natCast 3) A, CRing.neg_mul (CRing.natCast 3) C]
        have hcA : A + -(CRing.natCast 3 * A) = -(CRing.natCast 2) * A := by
          have h3 : (CRing.natCast 3 : K) = 1 + CRing.natCast 2 := by simp [CRing.natCast, CRing.add_comm]
          rw [h3, CRing.right_distrib, CRing.one_mul, CRing.neg_add_rev, ← CRing.add_assoc,
              CRing.add_neg, CRing.zero_add, CRing.neg_mul]
        have hcB : -(CRing.natCast 4 * B) + CRing.natCast 6 * B = CRing.natCast 2 * B := by
          have h6 : (CRing.natCast 6 : K) = CRing.natCast 4 + CRing.natCast 2 := by rw [← CRing.natCast_add]
          rw [h6, CRing.right_distrib, ← CRing.add_assoc, CRing.neg_add, CRing.zero_add]
        have hcC : CRing.natCast 4 * C + -(CRing.natCast 3 * C) = C := by
          have h4 : (CRing.natCast 4 : K) = CRing.natCast 3 + 1 := by simp [CRing.natCast]
          rw [h4, CRing.right_distrib, CRing.one_mul, CRing.add_comm (CRing.natCast 3 * C) C,
              CRing.add_assoc, CRing.add_neg, CRing.add_zero]
        have hre :
            (A + -(CRing.natCast 4 * B) + CRing.natCast 4 * C) +
            (-(CRing.natCast 3 * A) + CRing.natCast 6 * B + -(CRing.natCast 3 * C)) =
            (A + -(CRing.natCast 3 * A)) + (-(CRing.natCast 4 * B) + CRing.natCast 6 * B) +
            (CRing.natCast 4 * C + -(CRing.natCast 3 * C)) := by
          let X1 := A; let Y1 := -(CRing.natCast 4 * B); let Z1 := CRing.natCast 4 * C
          let X2 := -(CRing.natCast 3 * A); let Y2 := CRing.natCast 6 * B; let Z2 := -(CRing.natCast 3 * C)
          change (X1 + Y1 + Z1) + (X2 + Y2 + Z2) = (X1 + X2) + (Y1 + Y2) + (Z1 + Z2)
          calc
            (X1 + Y1 + Z1) + (X2 + Y2 + Z2)
                = ((X1 + Y1) + (X2 + Y2)) + (Z1 + Z2) := by
                  rw [CRing.add_assoc (X1 + Y1) Z1, ← CRing.add_assoc Z1 (X2 + Y2) Z2,
                      CRing.add_comm Z1 (X2 + Y2), CRing.add_assoc (X2 + Y2) Z1 Z2, ← CRing.add_assoc]
            _   = (X1 + X2) + (Y1 + Y2) + (Z1 + Z2) := by
                  congr 1
                  rw [CRing.add_assoc X1 Y1, ← CRing.add_assoc Y1 X2 Y2, CRing.add_comm Y1 X2,
                      CRing.add_assoc X2 Y1 Y2, ← CRing.add_assoc]
        rw [hre, hcA, hcB, hcC]
      change CRing.pow W (t - 2) * deltaV u x 2 = _
      rw [hw, CRing.left_distrib, CRing.left_distrib]
      congr 1
      · congr 1
        · rw [← CRing.mul_assoc, CRing.mul_comm (CRing.pow W (t - 2)), CRing.mul_assoc,
              ← CRing.pow_add, Nat.sub_add_cancel (by omega)]
        · have h1 : t - 1 = (t - 2) + 1 := by omega
          rw [h1, CRing.pow]
          let P := CRing.pow W (t - 2)
          change P * (CRing.natCast 2 * (x * W)) = CRing.natCast 2 * (x * (P * W))
          rw [← CRing.mul_assoc P, CRing.mul_comm P (CRing.natCast 2), CRing.mul_assoc (CRing.natCast 2)]
          congr 1
          rw [← CRing.mul_assoc P x W, CRing.mul_comm P x, CRing.mul_assoc x P W]
      · exact CRing.mul_comm _ _
    have hdv3 : CRing.pow (u + CRing.natCast 3 * x) (t - 2) * deltaV u x 3 =
        CRing.pow (u + CRing.natCast 3 * x) t := by
      have h3 : deltaV u x 3 = CRing.pow (u + CRing.natCast 3 * x) 2 := by
        have h4 := deltaV_eq_zero_of_ge4 u x 4 (Nat.le_refl 4)
        change deltaV u x 3 + quadLam K 3 * CRing.pow (u + CRing.natCast 3 * x) 2 = 0 at h4
        change deltaV u x 3 + -(1 : K) * CRing.pow (u + CRing.natCast 3 * x) 2 = 0 at h4
        rw [CRing.neg_mul, CRing.one_mul] at h4
        have := CRing.neg_eq_of_add_eq_zero (a := -(CRing.pow (u + CRing.natCast 3 * x) 2))
          (b := deltaV u x 3) (by rw [CRing.add_comm]; exact h4)
        rw [CRing.neg_neg] at this
        exact this.symm
      rw [h3, ← CRing.pow_add, Nat.sub_add_cancel (by omega)]
    -- Combine `fullA` sum with `hdv_collapse`!
    have hfull_split :
        sumR t (fun k => fullA K t k * CRing.pow (u + CRing.natCast k * x) t) =
        sumR t (fun k => baseA K t k * CRing.pow (u + CRing.natCast k * x) t) +
        -(muWeight K t 1 * CRing.pow (u + x) t) +
        CRing.natCast 2 * muWeight K t 2 * CRing.pow (u + CRing.natCast 2 * x) t +
        -(muWeight K t 3 * CRing.pow (u + CRing.natCast 3 * x) t) := by
      have hstep :
          sumR t (fun k => fullA K t k * CRing.pow (u + CRing.natCast k * x) t) =
          sumR t (fun k => baseA K t k * CRing.pow (u + CRing.natCast k * x) t) +
          sumR t (fun k => (if k = 1 then -(muWeight K t 1)
                            else if k = 2 then CRing.natCast 2 * muWeight K t 2
                            else if k = 3 then -(muWeight K t 3)
                            else 0) * CRing.pow (u + CRing.natCast k * x) t) := by
        rw [← sumR_add]
        refine sumR_congr (fun k _ => by unfold fullA; rw [CRing.right_distrib])
      rw [hstep]
      have hcorr :
          sumR t (fun k => (if k = 1 then -(muWeight K t 1)
                            else if k = 2 then CRing.natCast 2 * muWeight K t 2
                            else if k = 3 then -(muWeight K t 3)
                            else 0) * CRing.pow (u + CRing.natCast k * x) t) =
          sumR 4 (fun k => (if k = 1 then -(muWeight K t 1)
                            else if k = 2 then CRing.natCast 2 * muWeight K t 2
                            else if k = 3 then -(muWeight K t 3)
                            else 0) * CRing.pow (u + CRing.natCast k * x) t) := by
        symm
        exact sumR_extend (by omega) (fun k hk _ => by
          have h1 : k ≠ 1 := by omega
          have h2 : k ≠ 2 := by omega
          have h3 : k ≠ 3 := by omega
          simp [h1, h2, h3])
      rw [hcorr]
      simp [sumR, CRing.natCast_one, CRing.one_mul, CRing.neg_mul, CRing.add_assoc, CRing.zero_add]
    rw [hfull_split, hdv_collapse]
    rw [CRing.mul_assoc (muWeight K t 1), hdv1,
        CRing.mul_assoc (muWeight K t 2), hdv2,
        CRing.mul_assoc (muWeight K t 3), hdv3]
    -- Cancel the 3 matched `(u + k*x)^t` pairs leaving `∑ baseA_k (u+kx)^t + R(u, x)`!
    have hcancel_pairs :
        (sumR t (fun k => baseA K t k * CRing.pow (u + CRing.natCast k * x) t) +
          -(muWeight K t 1 * CRing.pow (u + x) t) +
          CRing.natCast 2 * muWeight K t 2 * CRing.pow (u + CRing.natCast 2 * x) t +
          -(muWeight K t 3 * CRing.pow (u + CRing.natCast 3 * x) t)) +
        (muWeight K t 1 * (CRing.pow (u + x) t + -(CRing.natCast 2) * (x * CRing.pow (u + x) (t - 1)) +
            CRing.pow x 2 * CRing.pow (u + x) (t - 2)) +
          muWeight K t 2 * (-(CRing.natCast 2) * CRing.pow (u + CRing.natCast 2 * x) t +
            CRing.natCast 2 * (x * CRing.pow (u + CRing.natCast 2 * x) (t - 1)) +
            CRing.pow x 2 * CRing.pow (u + CRing.natCast 2 * x) (t - 2)) +
          muWeight K t 3 * CRing.pow (u + CRing.natCast 3 * x) t) =
        sumR t (fun k => baseA K t k * CRing.pow (u + CRing.natCast k * x) t) +
        ((-(CRing.natCast 2) * muWeight K t 1) * (x * CRing.pow (u + x) (t - 1)) +
          (CRing.natCast 2 * muWeight K t 2) * (x * CRing.pow (u + CRing.natCast 2 * x) (t - 1)) +
          muWeight K t 1 * (CRing.pow x 2 * CRing.pow (u + x) (t - 2)) +
          muWeight K t 2 * (CRing.pow x 2 * CRing.pow (u + CRing.natCast 2 * x) (t - 2))) := by
      let B0 := sumR t (fun k => baseA K t k * CRing.pow (u + CRing.natCast k * x) t)
      let T1 := muWeight K t 1 * CRing.pow (u + x) t
      let T2 := CRing.natCast 2 * muWeight K t 2 * CRing.pow (u + CRing.natCast 2 * x) t
      let T3 := muWeight K t 3 * CRing.pow (u + CRing.natCast 3 * x) t
      let L1 := (-(CRing.natCast 2) * muWeight K t 1) * (x * CRing.pow (u + x) (t - 1))
      let L2 := (CRing.natCast 2 * muWeight K t 2) * (x * CRing.pow (u + CRing.natCast 2 * x) (t - 1))
      let Q1 := muWeight K t 1 * (CRing.pow x 2 * CRing.pow (u + x) (t - 2))
      let Q2 := muWeight K t 2 * (CRing.pow x 2 * CRing.pow (u + CRing.natCast 2 * x) (t - 2))
      have he1 : muWeight K t 1 * (CRing.pow (u + x) t + -(CRing.natCast 2) * (x * CRing.pow (u + x) (t - 1)) +
            CRing.pow x 2 * CRing.pow (u + x) (t - 2)) = T1 + L1 + Q1 := by
        rw [CRing.left_distrib, CRing.left_distrib]
        congr 1; congr 1
        rw [← CRing.mul_assoc, CRing.mul_comm (muWeight K t 1) (-(CRing.natCast 2))]
      have he2 : muWeight K t 2 * (-(CRing.natCast 2) * CRing.pow (u + CRing.natCast 2 * x) t +
            CRing.natCast 2 * (x * CRing.pow (u + CRing.natCast 2 * x) (t - 1)) +
            CRing.pow x 2 * CRing.pow (u + CRing.natCast 2 * x) (t - 2)) = -T2 + L2 + Q2 := by
        rw [CRing.left_distrib, CRing.left_distrib]
        congr 1; congr 1
        · rw [← CRing.mul_assoc, CRing.mul_comm (muWeight K t 2) (-(CRing.natCast 2)),
              CRing.neg_mul, CRing.neg_mul]
        · rw [← CRing.mul_assoc, CRing.mul_comm (muWeight K t 2) (CRing.natCast 2)]
      rw [he1, he2]
      change (B0 + -T1 + T2 + -T3) + ((T1 + L1 + Q1) + (-T2 + L2 + Q2) + T3) = B0 + (L1 + L2 + Q1 + Q2)
      -- Pure abelian group cancellation of `T1, T2, T3`!
      have hc3 : (B0 + -T1 + T2 + -T3) + ((T1 + L1 + Q1) + (-T2 + L2 + Q2) + T3) =
          (B0 + -T1 + T2) + ((T1 + L1 + Q1) + (-T2 + L2 + Q2)) := by
        rw [CRing.add_comm ((T1 + L1 + Q1) + (-T2 + L2 + Q2)) T3, ← CRing.add_assoc (B0 + -T1 + T2 + -T3) T3,
            CRing.add_assoc (B0 + -T1 + T2) (-T3) T3, CRing.neg_add, CRing.add_zero]
      rw [hc3]
      have hc2 : (B0 + -T1 + T2) + ((T1 + L1 + Q1) + (-T2 + L2 + Q2)) =
          (B0 + -T1) + ((T1 + L1 + Q1) + (L2 + Q2)) := by
        rw [CRing.add_assoc (-T2) L2 Q2, ← CRing.add_assoc (T1 + L1 + Q1) (-T2) (L2 + Q2),
            CRing.add_comm (T1 + L1 + Q1) (-T2), CRing.add_assoc (-T2) (T1 + L1 + Q1) (L2 + Q2),
            ← CRing.add_assoc (B0 + -T1 + T2) (-T2), CRing.add_assoc (B0 + -T1) T2 (-T2),
            CRing.add_neg, CRing.add_zero]
      rw [hc2]
      have hc1 : (B0 + -T1) + ((T1 + L1 + Q1) + (L2 + Q2)) = B0 + ((L1 + Q1) + (L2 + Q2)) := by
        rw [CRing.add_assoc T1 L1 Q1, CRing.add_assoc T1 (L1 + Q1) (L2 + Q2),
            ← CRing.add_assoc (B0 + -T1) T1, CRing.add_assoc B0 (-T1) T1, CRing.neg_add, CRing.add_zero]
      rw [hc1]
      congr 1
      rw [CRing.add_assoc L1 Q1, ← CRing.add_assoc Q1 L2 Q2, CRing.add_comm Q1 L2,
          CRing.add_assoc L2 Q1 Q2, ← CRing.add_assoc L1 L2, ← CRing.add_assoc (L1 + L2) Q1 Q2]
    rw [hcancel_pairs, resid_expansion t ht u x]
    -- Expand `∑ baseA_k (u + k*x)^t` by binomial theorem and combine with `resid_expansion`!
    have hbin :
        sumR t (fun k => baseA K t k * CRing.pow (u + CRing.natCast k * x) t) =
        sumR (t + 1) (fun r =>
          (sumR t (fun k => baseA K t k * CRing.pow (CRing.natCast k) r)) *
            CRing.natCast (choose t r) * (CRing.pow u (t - r) * CRing.pow x r)) := by
      have hterm : ∀ k < t,
          baseA K t k * CRing.pow (u + CRing.natCast k * x) t =
          sumR (t + 1) (fun r =>
            (baseA K t k * CRing.pow (CRing.natCast k) r) *
              CRing.natCast (choose t r) * (CRing.pow u (t - r) * CRing.pow x r)) := by
        intro k _
        rw [CRing.add_comm u (CRing.natCast k * x), CRing.add_pow (CRing.natCast k * x) u t, ← sumR_mul_left]
        refine sumR_congr (fun r _ => ?_)
        have hpow_kx : ∀ m : Nat, CRing.pow (CRing.natCast k * x) m = CRing.pow (CRing.natCast k) m * CRing.pow x m := by
          intro m
          induction m with
          | zero => simp
          | succ m' ihm =>
            rw [CRing.pow, CRing.pow, CRing.pow, ihm]
            let A : K := CRing.pow (CRing.natCast k) m'; let B : K := CRing.pow x m'
            let Kk : K := CRing.natCast k
            change A * B * (Kk * x) = A * Kk * (B * x)
            rw [CRing.mul_assoc A B, ← CRing.mul_assoc B Kk x,
                CRing.mul_comm B Kk, CRing.mul_assoc Kk B x,
                ← CRing.mul_assoc A Kk]
        rw [hpow_kx r]
        let A : K := baseA K t k; let C : K := CRing.natCast (choose t r)
        let U : K := CRing.pow u (t - r); let Kpow : K := CRing.pow (CRing.natCast k) r; let X : K := CRing.pow x r
        change A * (C * (Kpow * X * U)) = A * Kpow * C * (U * X)
        rw [CRing.mul_assoc Kpow X U, CRing.mul_comm X U,
            ← CRing.mul_assoc C Kpow, CRing.mul_comm C Kpow, CRing.mul_assoc Kpow C,
            ← CRing.mul_assoc A Kpow, ← CRing.mul_assoc (A * Kpow) C]
      rw [sumR_congr hterm, sumR_swap]
      refine sumR_congr (fun r _ => by rw [sumR_mul_right, sumR_mul_right])
    rw [hbin, ← sumR_add, sumR_succ t]
    -- Every `r < t` cancels identically by `lagCoeff_vandermonde`!
    have hlow :
        sumR t (fun r =>
          (sumR t (fun k => baseA K t k * CRing.pow (CRing.natCast k) r)) *
            CRing.natCast (choose t r) * (CRing.pow u (t - r) * CRing.pow x r) +
          residNormCoeff (K := K) t r * CRing.natCast (choose t r) * (CRing.pow u (t - r) * CRing.pow x r)) = 0 := by
      refine sumR_eq_zero (fun r hr => ?_)
      have hbase_r : sumR t (fun k => baseA K t k * CRing.pow (CRing.natCast k) r) =
          -(residNormCoeff (K := K) t r) := by
        unfold baseA
        have h1 : sumR t (fun k => -(sumR t (fun j => lagCoeff (K := K) t k j * residNormCoeff (K := K) t j)) *
            CRing.pow (CRing.natCast k) r) =
          -(sumR t (fun j => residNormCoeff (K := K) t j *
              sumR t (fun k => lagCoeff (K := K) t k j * CRing.pow (CRing.natCast k) r))) := by
          have hswap :
              sumR t (fun k => -(sumR t (fun j => lagCoeff (K := K) t k j * residNormCoeff (K := K) t j)) *
                CRing.pow (CRing.natCast k) r) =
              -(sumR t (fun k => sumR t (fun j =>
                residNormCoeff (K := K) t j * (lagCoeff (K := K) t k j * CRing.pow (CRing.natCast k) r)))) := by
            rw [← sumR_neg]
            refine sumR_congr (fun k _ => ?_)
            rw [CRing.neg_mul]
            congr 1
            rw [← sumR_mul_right]
            refine sumR_congr (fun j _ => ?_)
            rw [CRing.mul_comm (lagCoeff (K := K) t k j) (residNormCoeff (K := K) t j), CRing.mul_assoc]
          rw [hswap, sumR_swap]
          congr 1
          refine sumR_congr (fun j _ => by rw [sumR_mul_left])
        rw [h1]
        congr 1
        have hterm : ∀ j < t,
            residNormCoeff (K := K) t j *
              sumR t (fun k => lagCoeff (K := K) t k j * CRing.pow (CRing.natCast k) r) =
            if j = r then residNormCoeff (K := K) t r else 0 := by
          intro j _
          rw [lagCoeff_vandermonde t r j hr]
          by_cases hjr : j = r
          · subst hjr; simp
          · simp [hjr]
        rw [sumR_congr hterm, sumR_single hr]
      rw [hbase_r, CRing.neg_mul, CRing.neg_mul, CRing.neg_add]
    rw [hlow, CRing.zero_add]
    simp only [choose_self, CRing.natCast_one, CRing.mul_one, Nat.sub_self, CRing.pow_zero, CRing.one_mul]
    rw [← CRing.right_distrib]
    congr 1
    -- Finally, `r = t`: `k^t = - ∑_{j < t} P_t[j] * k^j` gives `∑ baseA_k * k^t + residNormCoeff t t = leadCoeffCt K t`!
    have hkt : ∀ k < t,
        CRing.pow (CRing.natCast k : K) t =
          -(sumR t (fun j => (fallPoly K t).getD j 0 * CRing.pow (CRing.natCast k) j)) := by
      intro k hk
      have hroot : evalPolyK (fallPoly K t) (CRing.natCast k) = 0 := by
        unfold fallPoly
        rw [prodLinearK_intNodes_split t k hk, evalPolyK_prodLinearK]
        dsimp only
        rw [CRing.add_neg, CRing.zero_mul]
      unfold evalPolyK at hroot
      have hlen : (fallPoly K t).length = t + 1 := by
        unfold fallPoly intNodes; rw [prodLinearK_length, List.length_map, List.length_range]
      have hlead : (fallPoly K t).getD t 0 = 1 := by
        unfold fallPoly intNodes
        have h := prodLinearK_leading ((List.range t).map (CRing.natCast (R := K)))
        simpa using h
      rw [hlen, sumR_succ t, hlead, CRing.one_mul] at hroot
      exact CRing.neg_eq_of_add_eq_zero hroot |>.symm
    have hbase_t :
        sumR t (fun k => baseA K t k * CRing.pow (CRing.natCast k) t) =
        sumR t (fun r => (fallPoly K t).getD r 0 * residNormCoeff (K := K) t r) := by
      have h1 : sumR t (fun k => baseA K t k * CRing.pow (CRing.natCast k) t) =
          sumR t (fun r => (fallPoly K t).getD r 0 *
            -(sumR t (fun k => baseA K t k * CRing.pow (CRing.natCast k) r))) := by
        have hsub : ∀ k < t,
            baseA K t k * CRing.pow (CRing.natCast k) t =
            sumR t (fun r => (fallPoly K t).getD r 0 * -(baseA K t k * CRing.pow (CRing.natCast k) r)) := by
          intro k hk
          rw [hkt k hk, CRing.mul_neg, ← sumR_mul_left, ← sumR_neg]
          refine sumR_congr (fun r _ => ?_)
          rw [CRing.mul_neg, ← CRing.mul_assoc, CRing.mul_comm (baseA K t k) ((fallPoly K t).getD r 0),
              CRing.mul_assoc]
        rw [sumR_congr hsub, sumR_swap]
        refine sumR_congr (fun r _ => by rw [← sumR_neg, sumR_mul_left])
      rw [h1]
      refine sumR_congr (fun r hr => ?_)
      -- Reuse `hbase_r`: `∑ baseA_k k^r = - residNormCoeff t r`!
      have hbase_r : sumR t (fun k => baseA K t k * CRing.pow (CRing.natCast k) r) =
          -(residNormCoeff (K := K) t r) := by
        unfold baseA
        have hs :
            sumR t (fun k => -(sumR t (fun j => lagCoeff (K := K) t k j * residNormCoeff (K := K) t j)) *
              CRing.pow (CRing.natCast k) r) =
            -(sumR t (fun j => residNormCoeff (K := K) t j *
              sumR t (fun k => lagCoeff (K := K) t k j * CRing.pow (CRing.natCast k) r))) := by
          have hsw :
              sumR t (fun k => -(sumR t (fun j => lagCoeff (K := K) t k j * residNormCoeff (K := K) t j)) *
                CRing.pow (CRing.natCast k) r) =
              -(sumR t (fun k => sumR t (fun j =>
                residNormCoeff (K := K) t j * (lagCoeff (K := K) t k j * CRing.pow (CRing.natCast k) r)))) := by
            rw [← sumR_neg]
            refine sumR_congr (fun k _ => ?_)
            rw [CRing.neg_mul]; congr 1; rw [← sumR_mul_right]
            refine sumR_congr (fun j _ => by
              rw [CRing.mul_comm (lagCoeff (K := K) t k j) (residNormCoeff (K := K) t j), CRing.mul_assoc])
          rw [hsw, sumR_swap]
          congr 1
          refine sumR_congr (fun j _ => by rw [sumR_mul_left])
        rw [hs]; congr 1
        have ht0 : ∀ j < t,
            residNormCoeff (K := K) t j *
              sumR t (fun k => lagCoeff (K := K) t k j * CRing.pow (CRing.natCast k) r) =
            if j = r then residNormCoeff (K := K) t r else 0 := by
          intro j _
          rw [lagCoeff_vandermonde t r j hr]
          by_cases hjr : j = r
          · subst hjr; simp
          · simp [hjr]
        rw [sumR_congr ht0, sumR_single hr]
      rw [hbase_r, CRing.neg_neg]
    rw [hbase_t]
    unfold leadCoeffCt
    rw [sumR_succ t]
    have hlead : (fallPoly K t).getD t 0 = 1 := by
      unfold fallPoly intNodes
      have h := prodLinearK_leading ((List.range t).map (CRing.natCast (R := K)))
      simpa using h
    rw [hlead, CRing.one_mul]
  rw [hsum_eq, ← CRing.mul_assoc, FieldK.inv_mul (leadCoeffCt_ne_zero t ht), CRing.one_mul]

/--
**Theorem `T11b` (Uniform Strict Separation `D_{3, K}^{pass}(t) ≥ t > t - 1 = D_{2, K}^{pass}(t)` for ALL `t ≥ 4`):**
For **EVERY characteristic-0 field `K`** and **EVERY access budget `t ≥ 4` to infinity**,
there exists a degree `d ≥ t` (`d = 5` at `t = 4`, `d = t` at `t ≥ 5`) such that `x^d` is cleanly
computed in `t` accesses by a 3-register passive program, yet is **impossible** in `t` accesses
with 2 passive registers (`¬ InRPPass2K K t (monomialK d)`).
-/
theorem three_beats_two_all_t {K : Type u} [Char0Field K] (t : Nat) (ht : 4 ≤ t) :
    ∃ d : Nat, t ≤ d ∧
      (∃ prog : List (Pass3InstrR K),
        Pass3Prog.accesses prog = t ∧
        ∀ x o u v : K, Pass3Prog.exec x prog (o, u, v) = (o + CRing.pow x d, u, v)) ∧
      ¬ InRPPass2K K t (monomialK d) := by
  by_cases h4 : t = 4
  · subst h4
    refine ⟨5, by decide, ⟨Pass3Prog.scaleOut (FieldK.inv (CRing.intCast 54)) prog4_x5, prog4_x5_char0⟩, ?_⟩
    intro hin
    have hle := (rp_pass_two_char0_monomial_iff (K := K) 5 4 (by decide) (by decide)).mp hin
    omega
  · have ht5 : 5 ≤ t := by omega
    refine ⟨t, Nat.le_refl t, ⟨uniformProg3 K t, uniform_three_reg_all_t t ht5⟩, ?_⟩
    intro hin
    have hle := (rp_pass_two_char0_monomial_iff (K := K) t t (by omega) (by omega)).mp hin
    omega

end

end Catalytic
