module
-- SPDX-License-Identifier: Apache-2.0

public import Catalytic.CommRing
public import Catalytic.PrimeFieldTools
public import Catalytic.Pass2Soundness
public import Catalytic.ThreeRegisterBreakthrough
public import Catalytic.FourRegisterPowering
public import Catalytic.CharPThreeRegAndBenOrCleve
public import Catalytic.QuadraticTrotterAndMatrixLift

/-!
# Theorem T13: General Non-Commutative Cook–Mertz Finite Differences (`T13a`) &
# True Non-Commuting-Catalyst `O(m^4)`-Scalar Matrix Powering `A^N` for All `N ≥ 1` (`T13b`)

Removes the commuting-subalgebra catalytic restriction of `v2.0.0` Theorem `T7c` (which required
the catalytic matrix registers `(o, u, r1, r2, r3)` to lie in `SubalgGen A = R[A]`):

  * **Theorem `T13a` (`multiDiffNC_pow`):**
    Over **EVERY associative unital non-commutative ring `M` (`NCRing M`)**, proves the exact
    discrete non-commutative Leibniz rule for iterated finite differences `multiDiffNC` and deduces
    that for EVERY pairwise-commuting list `ys : List M` (`∀ a ∈ ys, ∀ b ∈ ys, a * b = b * a`) and
    **EVERY arbitrary non-commuting catalytic element `u : M`** (requiring ZERO commutativity between
    `u` and any `y ∈ ys`!):
      1. `m < ys.length → multiDiffNC ys (fun z => NCRing.pow z m) u = 0`,
      2. `multiDiffNC ys (fun z => NCRing.pow z ys.length) u = NCRing.natCast (fact ys.length) * listProdNC ys`.
  * **Theorem `T13b` (`true_noncomm_mat_powN_quad`):**
    Constructs concrete `m × m` matrix basis coordinates (`b = m^2`), symmetric quadratic-shear
    registers `Sym2Vec R (m * m)` (exact scalar dimension `choose (m^2 + 1) 2`, with injective
    embedding `sym2Poly : Sym2Vec R b → MvFPS b R` requiring zero division by `2`), and a literal
    4-slot passive matrix register machine `MatPass4Instr m R` on `(O, U, W, V)` (`3 * m^2 + choose (m^2 + 1) 2`
    scalars, `O` strictly passive). Combining `v2.0.0`'s smooth-prime quadratic-shear Trotter block
    `prog3r_8call_x13_trotter` (`D = 2^23 * 3^8 * 5^8 * 7^7`, bad primes `{2, 3, 5, 7}`),
    `symLift_linForm_pow`, non-commutative digit powering via `T13a`, cyclic `(W ↔ U)` composition,
    and MSB-first Cook–Mertz accumulation via `T13a`, proves that for **EVERY `m ≥ 1`**,
    **EVERY `N ≥ 1`**, **EVERY matrix `A : Mat m R`**, and **EVERY arbitrary non-commuting
    catalytic matrices `(O, U, W : Mat m R)` and `V : Sym2Vec R (m * m)`**:
      `MatPass4Prog.exec A prog (O, U, W, V) = (O + NCRing.pow A N, U, W, V)`
    with `13^ℓ ≤ N` and `3 * MatPass4Prog.accesses prog < 104 * 8^ℓ` (`O(N^{log_13 8})`).
-/

namespace Catalytic

@[expose] public section

universe u

/-! ## 1. Theorem T13a: General Non-Commutative Cook–Mertz Finite-Difference Identity (`NCRing`) -/

/-- Natural-number cast into any associative unital non-commutative ring `M`. -/
def NCRing.natCast {M : Type u} [NCRing M] : Nat → M
  | 0 => 0
  | n + 1 => NCRing.natCast n + 1

theorem NCRing.natCast_zero {M : Type u} [NCRing M] : (NCRing.natCast 0 : M) = 0 := rfl
theorem NCRing.natCast_one {M : Type u} [NCRing M] : (NCRing.natCast 1 : M) = 1 := NCRing.zero_add 1

theorem NCRing.natCast_add {M : Type u} [NCRing M] (a b : Nat) :
    (NCRing.natCast (a + b) : M) = NCRing.natCast a + NCRing.natCast b := by
  induction b with
  | zero => simp [NCRing.natCast]
  | succ k ih =>
    change (NCRing.natCast ((a + k) + 1) : M) = NCRing.natCast a + (NCRing.natCast k + 1)
    simp only [NCRing.natCast, ih, NCRing.add_assoc]

theorem NCRing.natCast_mul {M : Type u} [NCRing M] (a b : Nat) :
    (NCRing.natCast (a * b) : M) = NCRing.natCast a * NCRing.natCast b := by
  induction b with
  | zero => simp [NCRing.natCast]
  | succ k ih =>
    rw [Nat.mul_succ, NCRing.natCast_add, ih, NCRing.natCast, NCRing.left_distrib, NCRing.mul_one]

theorem NCRing.natCast_mul_comm {M : Type u} [NCRing M] (n : Nat) (a : M) :
    NCRing.natCast n * a = a * NCRing.natCast n := by
  induction n with
  | zero => simp [NCRing.natCast]
  | succ k ih =>
    rw [NCRing.natCast, NCRing.right_distrib, NCRing.left_distrib, ih, NCRing.one_mul, NCRing.mul_one]

theorem NCRing.pow_succ_left {M : Type u} [NCRing M] (a : M) (n : Nat) :
    NCRing.pow a (n + 1) = a * NCRing.pow a n := by
  induction n with
  | zero => simp [NCRing.pow, NCRing.one_mul, NCRing.mul_one]
  | succ k ih =>
    change NCRing.pow a (k + 1) * a = a * (NCRing.pow a k * a)
    rw [ih, NCRing.mul_assoc]

theorem RAlg.smul_natCast_eq {R M : Type u} [CRing R] [RAlg R M] (n : Nat) (a : M) :
    RAlg.smul (CRing.natCast n : R) a = NCRing.natCast n * a := by
  induction n with
  | zero => simp [CRing.natCast, RAlg.zero_smul, NCRing.natCast]
  | succ k ih =>
    rw [CRing.natCast, RAlg.add_smul, RAlg.smul_one, ih, NCRing.natCast, NCRing.right_distrib, NCRing.one_mul]

/-- Ordered product of a list of elements in an arbitrary `NCRing M`. -/
def listProdNC {M : Type u} [NCRing M] : List M → M
  | [] => 1
  | a :: rest => a * listProdNC rest

theorem listProdNC_append {M : Type u} [NCRing M] (xs ys : List M) :
    listProdNC (xs ++ ys) = listProdNC xs * listProdNC ys := by
  induction xs with
  | nil => simp [listProdNC, NCRing.one_mul]
  | cons a rest ih => simp [listProdNC, ih, NCRing.mul_assoc]

/-- Non-commutative iterated finite difference `Δ_{y_1} ... Δ_{y_k} f(u)` over ANY `NCRing M`. -/
def multiDiffNC {M : Type u} [NCRing M] : List M → (M → M) → M → M
  | [], f, u => f u
  | y :: rest, f, u => multiDiffNC rest f (u + y) + -(multiDiffNC rest f u)

theorem multiDiffNC_const {M : Type u} [NCRing M] (y : M) (rest : List M) (c u : M) :
    multiDiffNC (y :: rest) (fun _ => c) u = 0 := by
  have hconst : ∀ (L : List M) (v : M), multiDiffNC L (fun _ => c) v = if L = [] then c else 0 := by
    intro L
    induction L with
    | nil => intro v; rfl
    | cons a tl ih =>
      intro v
      simp only [multiDiffNC, ih (v + a), ih v]
      split <;> simp [NCRing.add_neg]
  simp only [multiDiffNC, hconst rest (u + y), hconst rest u]
  split <;> simp [NCRing.add_neg]

/-- Sum of `f i` for `i : Nat < n` in any `NCRing M`. -/
def sumNC {M : Type u} [NCRing M] : Nat → (Nat → M) → M
  | 0, _ => 0
  | n + 1, f => sumNC n f + f n

theorem sumNC_succ {M : Type u} [NCRing M] (n : Nat) (f : Nat → M) :
    sumNC (n + 1) f = sumNC n f + f n := rfl

theorem sumNC_succ_shift {M : Type u} [NCRing M] (n : Nat) (f : Nat → M) :
    sumNC (n + 1) f = f 0 + sumNC n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumNC, NCRing.zero_add]
  | succ m ih =>
    rw [sumNC_succ (m + 1), ih, sumNC_succ m, NCRing.add_assoc]

theorem sumNC_add {M : Type u} [NCRing M] (n : Nat) (f g : Nat → M) :
    sumNC n (fun i => f i + g i) = sumNC n f + sumNC n g := by
  induction n with
  | zero => simp [sumNC]
  | succ m ih =>
    rw [sumNC_succ, sumNC_succ, sumNC_succ, ih]
    let A := sumNC m f; let B := sumNC m g; let C := f m; let D := g m
    change (A + B) + (C + D) = (A + C) + (B + D)
    rw [NCRing.add_assoc, ← NCRing.add_assoc B C D, NCRing.add_comm B C,
        NCRing.add_assoc C B D, ← NCRing.add_assoc]

theorem sumNC_neg {M : Type u} [NCRing M] (n : Nat) (f : Nat → M) :
    sumNC n (fun i => -(f i)) = -(sumNC n f) := by
  induction n with
  | zero => simp [sumNC]
  | succ m ih => rw [sumNC_succ, sumNC_succ, ih, NCRing.neg_add_rev]

theorem sumNC_congr {M : Type u} [NCRing M] {n : Nat} {f g : Nat → M}
    (h : ∀ i < n, f i = g i) : sumNC n f = sumNC n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumNC_succ, sumNC_succ, ih (fun i hi => h i (by omega)), h m (Nat.lt_succ_self m)]

theorem sumNC_eq_zero {M : Type u} [NCRing M] {n : Nat} {f : Nat → M}
    (h : ∀ i < n, f i = 0) : sumNC n f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumNC_succ, ih (fun i hi => h i (by omega)), h m (Nat.lt_succ_self m), NCRing.add_zero]

theorem sumNC_const {M : Type u} [NCRing M] (n : Nat) (a : M) :
    sumNC n (fun _ => a) = NCRing.natCast n * a := by
  induction n with
  | zero => simp [sumNC, NCRing.natCast]
  | succ m ih =>
    rw [sumNC_succ, ih, NCRing.natCast, NCRing.right_distrib, NCRing.one_mul]

/--
**Exact Non-Commutative Discrete Leibniz Rule (`multiDiffNC` of `z ↦ z * g z`):**
For EVERY `NCRing M`, EVERY list `ys : List M`, EVERY function `g : M → M`, and EVERY `u : M`:
  `multiDiffNC ys (fun z => z * g z) u = u * multiDiffNC ys g u + ∑_{i < ys.length} ys[i] * multiDiffNC (ys.eraseIdx i) g (u + ys[i])`.
-/
theorem multiDiffNC_id_mul {M : Type u} [NCRing M] :
    ∀ (ys : List M) (g : M → M) (u : M),
      multiDiffNC ys (fun z => z * g z) u =
        u * multiDiffNC ys g u +
          sumNC ys.length (fun i =>
            if h : i < ys.length then
              ys[i] * multiDiffNC (ys.eraseIdx i) g (u + ys[i])
            else 0) := by
  intro ys
  induction ys with
  | nil =>
    intro g u
    simp [multiDiffNC, sumNC]
  | cons y rest ih =>
    intro g u
    rw [multiDiffNC, ih g (u + y), ih g u]
    change _ = u * multiDiffNC (y :: rest) g u +
      sumNC (rest.length + 1) (fun i =>
        if h : i < (y :: rest).length then (y :: rest)[i] * multiDiffNC ((y :: rest).eraseIdx i) g (u + (y :: rest)[i]) else 0)
    rw [sumNC_succ_shift rest.length]
    have h0 : (if h : 0 < (y :: rest).length then
        (y :: rest)[0] * multiDiffNC ((y :: rest).eraseIdx 0) g (u + (y :: rest)[0]) else 0) =
        y * multiDiffNC rest g (u + y) := by
      simp
    rw [h0]
    have htail :
        sumNC rest.length (fun i =>
          if h : i < rest.length then rest[i] * multiDiffNC (rest.eraseIdx i) g (u + y + rest[i]) else 0) +
        -(sumNC rest.length (fun i =>
          if h : i < rest.length then rest[i] * multiDiffNC (rest.eraseIdx i) g (u + rest[i]) else 0)) =
        sumNC rest.length (fun i =>
          if h : i + 1 < (y :: rest).length then
            (y :: rest)[i + 1] * multiDiffNC ((y :: rest).eraseIdx (i + 1)) g (u + (y :: rest)[i + 1])
          else 0) := by
      rw [← sumNC_neg, ← sumNC_add]
      refine sumNC_congr (fun i hi => ?_)
      have hi' : i + 1 < (y :: rest).length := by simp; omega
      simp only [hi, hi', ↓reduceDIte, List.getElem_cons_succ, List.eraseIdx_cons_succ, multiDiffNC]
      have hshift : u + y + rest[i] = u + rest[i] + y := by
        rw [NCRing.add_assoc u y, NCRing.add_comm y (rest[i]), ← NCRing.add_assoc]
      rw [hshift, ← NCRing.mul_neg, ← NCRing.left_distrib]
    rw [NCRing.neg_add_rev, NCRing.right_distrib u y]
    let A := u * multiDiffNC rest g (u + y)
    let B := y * multiDiffNC rest g (u + y)
    let C := sumNC rest.length (fun i =>
      if h : i < rest.length then rest[i] * multiDiffNC (rest.eraseIdx i) g (u + y + rest[i]) else 0)
    let D := u * multiDiffNC rest g u
    let E := sumNC rest.length (fun i =>
      if h : i < rest.length then rest[i] * multiDiffNC (rest.eraseIdx i) g (u + rest[i]) else 0)
    change ((A + B) + C) + (-D + -E) = u * (multiDiffNC rest g (u + y) + -(multiDiffNC rest g u)) + (B + _)
    rw [NCRing.left_distrib u, NCRing.mul_neg, ← htail]
    change ((A + B) + C) + (-D + -E) = (A + -D) + (B + (C + -E))
    calc
      ((A + B) + C) + (-D + -E)
          = ((A + B) + -D) + (C + -E) := by
            rw [NCRing.add_assoc (A + B) C, ← NCRing.add_assoc C (-D) (-E),
                NCRing.add_comm C (-D), NCRing.add_assoc (-D) C (-E), ← NCRing.add_assoc]
      _   = (A + -D) + (B + (C + -E)) := by
            rw [NCRing.add_assoc A B (-D), NCRing.add_comm B (-D),
                ← NCRing.add_assoc A (-D) B, NCRing.add_assoc (A + -D) B]

/-- Lower-degree vanishing of `multiDiffNC` for EVERY `ys` and EVERY non-commuting `u : M`! -/
theorem multiDiffNC_pow_zero {M : Type u} [NCRing M] :
    ∀ (m : Nat) (ys : List M), m < ys.length → ∀ u : M,
      multiDiffNC ys (fun z => NCRing.pow z m) u = 0 := by
  intro m
  induction m with
  | zero =>
    intro ys hlt u
    cases ys with
    | nil => simp at hlt
    | cons y rest => exact multiDiffNC_const y rest 1 u
  | succ m' ih =>
    intro ys hlt u
    have hfun : (fun z : M => NCRing.pow z (m' + 1)) = (fun z : M => z * NCRing.pow z m') :=
      funext (fun z => NCRing.pow_succ_left z m')
    rw [hfun, multiDiffNC_id_mul, ih ys (by omega) u, NCRing.mul_zero, NCRing.zero_add]
    refine sumNC_eq_zero (fun i hi => ?_)
    simp only [hi, ↓reduceDIte]
    have hlen_er : (ys.eraseIdx i).length = ys.length - 1 := List.length_eraseIdx_of_lt hi
    rw [ih (ys.eraseIdx i) (by omega) (u + ys[i]), NCRing.mul_zero]

private theorem listProdNC_eraseIdx_comm {M : Type u} [NCRing M] :
    ∀ (ys : List M),
      (∀ a ∈ ys, ∀ b ∈ ys, a * b = b * a) →
      ∀ (i : Nat) (hi : i < ys.length),
        ys[i] * listProdNC (ys.eraseIdx i) = listProdNC ys := by
  intro ys
  induction ys with
  | nil => intro _ i hi; simp at hi
  | cons y rest ih =>
    intro hcomm i hi
    cases i with
    | zero => rfl
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; omega
      have hcomm_rest : ∀ a ∈ rest, ∀ b ∈ rest, a * b = b * a :=
        fun a ha b hb => hcomm a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ, listProdNC]
      have hy_comm : rest[i'] * y = y * rest[i'] :=
        hcomm rest[i'] (List.mem_cons_of_mem _ (List.getElem_mem hi')) y (List.mem_cons_self ..)
      rw [← NCRing.mul_assoc, hy_comm, NCRing.mul_assoc, ih hcomm_rest i' hi']

/--
**Theorem `T13a` (General Non-Commutative Cook–Mertz Finite-Difference Theorem):**
Over **EVERY associative unital non-commutative ring `M` (`NCRing M`)**, for EVERY list `ys : List M`
whose elements pairwise commute (`∀ a ∈ ys, ∀ b ∈ ys, a * b = b * a`) and **EVERY arbitrary
non-commuting catalytic element `u : M`**:
  `multiDiffNC ys (fun z => NCRing.pow z ys.length) u = NCRing.natCast (fact ys.length) * listProdNC ys`.
-/
theorem multiDiffNC_pow {M : Type u} [NCRing M] :
    ∀ (ys : List M),
      (∀ a ∈ ys, ∀ b ∈ ys, a * b = b * a) →
      ∀ u : M,
        multiDiffNC ys (fun z => NCRing.pow z ys.length) u =
          NCRing.natCast (fact ys.length) * listProdNC ys := by
  have hmain : ∀ (k : Nat) (ys : List M),
      ys.length = k →
      (∀ a ∈ ys, ∀ b ∈ ys, a * b = b * a) →
      ∀ u : M,
        multiDiffNC ys (fun z => NCRing.pow z k) u =
          NCRing.natCast (fact k) * listProdNC ys := by
    intro k
    induction k with
    | zero =>
      intro ys hlen _ u
      cases ys with
      | nil => simp [multiDiffNC, fact, NCRing.natCast_one, listProdNC, NCRing.one_mul]
      | cons _ _ => simp at hlen
    | succ k' ih =>
      intro ys hlen hcomm u
      have hfun : (fun z : M => NCRing.pow z (k' + 1)) = (fun z : M => z * NCRing.pow z k') :=
        funext (fun z => NCRing.pow_succ_left z k')
      rw [hfun, multiDiffNC_id_mul, multiDiffNC_pow_zero k' ys (by omega) u,
          NCRing.mul_zero, NCRing.zero_add]
      have hterm : ∀ i < ys.length,
          (if h : i < ys.length then ys[i] * multiDiffNC (ys.eraseIdx i) (fun z => NCRing.pow z k') (u + ys[i]) else 0) =
          NCRing.natCast (fact k') * listProdNC ys := by
        intro i hi
        simp only [hi, ↓reduceDIte]
        have hlen_er : (ys.eraseIdx i).length = k' := by rw [List.length_eraseIdx_of_lt hi]; omega
        have hcomm_er : ∀ a ∈ ys.eraseIdx i, ∀ b ∈ ys.eraseIdx i, a * b = b * a :=
          fun a ha b hb => hcomm a (List.mem_of_mem_eraseIdx ha) b (List.mem_of_mem_eraseIdx hb)
        rw [ih (ys.eraseIdx i) hlen_er hcomm_er (u + ys[i]),
            ← NCRing.mul_assoc, ← NCRing.natCast_mul_comm (fact k') ys[i],
            NCRing.mul_assoc, listProdNC_eraseIdx_comm ys hcomm i hi]
      rw [sumNC_congr hterm, sumNC_const, hlen, ← NCRing.mul_assoc, ← NCRing.natCast_mul]
      rfl
  intro ys hcomm u
  exact hmain ys.length ys rfl hcomm u

/-- Non-commutative single-variable forward-difference corollary (`ys = List.replicate d Y`):
`∑_{j=0}^d (-1)^{d - j} C(d, j) (u + j • Y)^d = d! * Y^d` for ANY non-commuting `u, Y : M`! -/
theorem multiDiffNC_replicate_pow {M : Type u} [NCRing M] (d : Nat) (Y u : M) :
    multiDiffNC (List.replicate d Y) (fun z => NCRing.pow z d) u =
      NCRing.natCast (fact d) * NCRing.pow Y d := by
  have hcomm : ∀ a ∈ List.replicate d Y, ∀ b ∈ List.replicate d Y, a * b = b * a := by
    intro a ha b hb
    rw [List.mem_replicate.mp ha |>.2, List.mem_replicate.mp hb |>.2]
  have h := multiDiffNC_pow (List.replicate d Y) hcomm u
  rw [List.length_replicate] at h
  have hprod : ∀ n : Nat, listProdNC (List.replicate n Y) = NCRing.pow Y n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, listProdNC, ih, NCRing.pow_succ_left]
  rw [hprod d] at h
  exact h

/-- Explicit closed-form expansion of `multiDiffNC (List.replicate d Y) f u` as a binomial sum! -/
def altSignM {M : Type u} [NCRing M] (k : Nat) : M :=
  if k % 2 = 0 then 1 else -(1 : M)

theorem altSignM_succ {M : Type u} [NCRing M] (k : Nat) :
    (altSignM (k + 1) : M) = -(altSignM k) := by
  unfold altSignM
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

theorem multiDiffNC_replicate_eq_sum {M : Type u} [NCRing M] :
    ∀ (d : Nat) (Y : M) (f : M → M) (u : M),
      multiDiffNC (List.replicate d Y) f u =
        sumNC (d + 1) (fun j =>
          altSignM (d - j) * NCRing.natCast (choose d j) * f (u + NCRing.natCast j * Y)) := by
  intro d
  induction d with
  | zero =>
    intro Y f u
    simp [multiDiffNC, sumNC, altSignM, choose, NCRing.natCast_zero, NCRing.natCast_one,
          NCRing.one_mul, NCRing.zero_add]
  | succ d' ih =>
    intro Y f u
    rw [List.replicate_succ, multiDiffNC, ih Y f (u + Y), ih Y f u]
    have hshift : ∀ j : Nat, u + Y + NCRing.natCast j * Y = u + NCRing.natCast (j + 1) * Y := by
      intro j
      rw [NCRing.natCast, NCRing.right_distrib, NCRing.one_mul, NCRing.add_comm (NCRing.natCast j * Y) Y,
          NCRing.add_assoc]
    have h1 :
        sumNC (d' + 1) (fun j => altSignM (d' - j) * NCRing.natCast (choose d' j) * f (u + Y + NCRing.natCast j * Y)) =
        sumNC (d' + 1) (fun j => altSignM (d' - j) * NCRing.natCast (choose d' j) * f (u + NCRing.natCast (j + 1) * Y)) :=
      sumNC_congr (fun j _ => by rw [hshift j])
    rw [h1, sumNC_succ_shift (d' + 1)]
    have h0 : altSignM (d' + 1 - 0) * NCRing.natCast (choose (d' + 1) 0) * f (u + NCRing.natCast 0 * Y) =
        -(altSignM d' * NCRing.natCast (choose d' 0) * f (u + NCRing.natCast 0 * Y)) := by
      simp only [Nat.sub_zero, choose_zero_right, altSignM_succ, NCRing.neg_mul]
    rw [h0, sumNC_succ_shift d' (fun j => altSignM (d' - j) * NCRing.natCast (choose d' j) * f (u + NCRing.natCast j * Y)),
        NCRing.neg_add_rev]
    have hre :
        sumNC (d' + 1) (fun j => altSignM (d' - j) * NCRing.natCast (choose d' j) * f (u + NCRing.natCast (j + 1) * Y)) +
        (-(altSignM (d' - 0) * NCRing.natCast (choose d' 0) * f (u + NCRing.natCast 0 * Y)) +
         -(sumNC d' (fun i => altSignM (d' - (i + 1)) * NCRing.natCast (choose d' (i + 1)) * f (u + NCRing.natCast (i + 1) * Y)))) =
        -(altSignM d' * NCRing.natCast (choose d' 0) * f (u + NCRing.natCast 0 * Y)) +
        (sumNC (d' + 1) (fun j => altSignM (d' - j) * NCRing.natCast (choose d' j) * f (u + NCRing.natCast (j + 1) * Y)) +
         -(sumNC d' (fun i => altSignM (d' - (i + 1)) * NCRing.natCast (choose d' (i + 1)) * f (u + NCRing.natCast (i + 1) * Y)))) := by
      simp only [Nat.sub_zero]
      let X := sumNC (d' + 1) (fun j => altSignM (d' - j) * NCRing.natCast (choose d' j) * f (u + NCRing.natCast (j + 1) * Y))
      let P0 := -(altSignM d' * NCRing.natCast (choose d' 0) * f (u + NCRing.natCast 0 * Y))
      let Z := -(sumNC d' (fun i => altSignM (d' - (i + 1)) * NCRing.natCast (choose d' (i + 1)) * f (u + NCRing.natCast (i + 1) * Y)))
      change X + (P0 + Z) = P0 + (X + Z)
      rw [← NCRing.add_assoc X P0 Z, NCRing.add_comm X P0, NCRing.add_assoc P0 X Z]
    rw [hre]
    congr 1
    rw [sumNC_succ d' (fun j => altSignM (d' - j) * NCRing.natCast (choose d' j) * f (u + NCRing.natCast (j + 1) * Y)),
        sumNC_succ d' (fun i => altSignM (d' + 1 - (i + 1)) * NCRing.natCast (choose (d' + 1) (i + 1)) * f (u + NCRing.natCast (i + 1) * Y))]
    have hlast :
        altSignM (d' - d') * NCRing.natCast (choose d' d') * f (u + NCRing.natCast (d' + 1) * Y) =
        altSignM (d' + 1 - (d' + 1)) * NCRing.natCast (choose (d' + 1) (d' + 1)) * f (u + NCRing.natCast (d' + 1) * Y) := by
      simp
    have hre2 :
        (sumNC d' (fun j => altSignM (d' - j) * NCRing.natCast (choose d' j) * f (u + NCRing.natCast (j + 1) * Y)) +
          altSignM (d' - d') * NCRing.natCast (choose d' d') * f (u + NCRing.natCast (d' + 1) * Y)) +
        -(sumNC d' (fun i => altSignM (d' - (i + 1)) * NCRing.natCast (choose d' (i + 1)) * f (u + NCRing.natCast (i + 1) * Y))) =
        (sumNC d' (fun j => altSignM (d' - j) * NCRing.natCast (choose d' j) * f (u + NCRing.natCast (j + 1) * Y)) +
          -(sumNC d' (fun i => altSignM (d' - (i + 1)) * NCRing.natCast (choose d' (i + 1)) * f (u + NCRing.natCast (i + 1) * Y)))) +
        altSignM (d' - d') * NCRing.natCast (choose d' d') * f (u + NCRing.natCast (d' + 1) * Y) := by
      let S1 := sumNC d' (fun j => altSignM (d' - j) * NCRing.natCast (choose d' j) * f (u + NCRing.natCast (j + 1) * Y))
      let T := altSignM (d' - d') * NCRing.natCast (choose d' d') * f (u + NCRing.natCast (d' + 1) * Y)
      let S2 := -(sumNC d' (fun i => altSignM (d' - (i + 1)) * NCRing.natCast (choose d' (i + 1)) * f (u + NCRing.natCast (i + 1) * Y)))
      change (S1 + T) + S2 = (S1 + S2) + T
      rw [NCRing.add_assoc S1 T S2, NCRing.add_comm T S2, ← NCRing.add_assoc S1 S2 T]
    rw [hre2, hlast]
    congr 1
    have hneg_sum := (sumNC_neg d' (fun i =>
      altSignM (d' - (i + 1)) * NCRing.natCast (choose d' (i + 1)) * f (u + NCRing.natCast (i + 1) * Y))).symm
    have hadd_sum := (sumNC_add d'
      (fun j => altSignM (d' - j) * NCRing.natCast (choose d' j) * f (u + NCRing.natCast (j + 1) * Y))
      (fun i => -(altSignM (d' - (i + 1)) * NCRing.natCast (choose d' (i + 1)) * f (u + NCRing.natCast (i + 1) * Y)))).symm
    rw [hneg_sum, hadd_sum]
    refine sumNC_congr (fun i hi => ?_)
    have hs1 : d' + 1 - (i + 1) = d' - i := by omega
    have hs2 : d' - i = (d' - (i + 1)) + 1 := by omega
    rw [hs1, choose, NCRing.natCast_add (choose d' i) (choose d' (i + 1)), NCRing.left_distrib, NCRing.right_distrib]
    congr 1
    rw [hs2, altSignM_succ, NCRing.neg_mul, NCRing.neg_mul]

/-! ## 2. Matrix Basis `Mat m R` and Injective `Sym2Vec R b` Quadratic-Shear Registers -/

/-- Elementary matrix basis `E_{r, c}` of `Mat m R` indexed by `i : Fin (m * m)`. -/
def matBasisElem (m : Nat) (_hm : 0 < m) {R : Type u} [CRing R] (i : Fin (m * m)) : Mat m R :=
  fun r c => if r.val * m + c.val = i.val then 1 else 0

/-- Basis coordinates of `A : Mat m R` in `Fin (m * m) → R`. -/
def matCoords (m : Nat) (hm : 0 < m) {R : Type u} (A : Mat m R) (i : Fin (m * m)) : R :=
  A ⟨i.val / m, Nat.div_lt_of_lt_mul i.isLt⟩
    ⟨i.val % m, Nat.mod_lt i.val hm⟩

theorem matCoords_add {m : Nat} (hm : 0 < m) {R : Type u} [CRing R] (A B : Mat m R) (i : Fin (m * m)) :
    matCoords m hm (A + B) i = matCoords m hm A i + matCoords m hm B i := rfl

theorem matCoords_smul {m : Nat} (hm : 0 < m) {R : Type u} [CRing R] (c : R) (A : Mat m R) (i : Fin (m * m)) :
    matCoords m hm (matSmul c A) i = c * matCoords m hm A i := rfl

private theorem matSmul_one {m : Nat} {R : Type u} [CRing R] (A : Mat m R) :
    matSmul (1 : R) A = A :=
  @RAlg.smul_one R _ (Mat m R) (instRAlgMat m R) A

private theorem matSmul_zero {m : Nat} {R : Type u} [CRing R] (c : R) :
    matSmul c (0 : Mat m R) = 0 :=
  @RAlg.smul_zero R (Mat m R) _ (instRAlgMat m R) c

private theorem matSmul_add {m : Nat} {R : Type u} [CRing R] (c : R) (A B : Mat m R) :
    matSmul c (A + B) = matSmul c A + matSmul c B :=
  @RAlg.smul_add R _ (Mat m R) (instRAlgMat m R) c A B

private theorem matSmul_mul_assoc {m : Nat} {R : Type u} [CRing R] (c d : R) (A : Mat m R) :
    matSmul (c * d) A = matSmul c (matSmul d A) :=
  @RAlg.smul_mul_assoc R _ (Mat m R) (instRAlgMat m R) c d A

private theorem matSmul_neg {m : Nat} {R : Type u} [CRing R] (c : R) (A : Mat m R) :
    matSmul (-c) A = -(matSmul c A) :=
  @RAlg.neg_smul R (Mat m R) _ (instRAlgMat m R) c A

private theorem matSmul_natCast_eq {m : Nat} {R : Type u} [CRing R] (n : Nat) (A : Mat m R) :
    matSmul (CRing.natCast n : R) A = NCRing.natCast n * A :=
  @RAlg.smul_natCast_eq R (Mat m R) _ (instRAlgMat m R) n A

/-- Exact reconstruction `linElemM (matCoords m hm A) (matBasisElem m hm) = A` for ALL `A : Mat m R`! -/
theorem linElemM_matCoords {m : Nat} (hm : 0 < m) {R : Type u} [CRing R] (A : Mat m R) :
    linElemM (matCoords m hm A) (matBasisElem m hm) = A := by
  funext r c
  -- Entry `(r, c)` of `listSumM f xs` equals `listSumM (fun x => (f x) r c) xs`!
  have hentry : ∀ {α : Type _} (f : α → Mat m R) (xs : List α),
      (listSumM f xs) r c = listSumM (M := R) (inst := NCRing.ofCRing R) (fun x => f x r c) xs := by
    intro α f xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      change (f x) r c + (listSumM f rest) r c = (f x) r c + listSumM (M := R) (inst := NCRing.ofCRing R) (fun y => f y r c) rest
      rw [ih]
  unfold linElemM
  rw [hentry]
  -- Directly prove `listSumM` over `finRange` equals `sumR`
  have hgo : ∀ (k : Nat) (hk : k ≤ m * m) (g : Fin (m * m) → R),
      listSumM (M := R) (inst := NCRing.ofCRing R) g ((List.finRange (m * m)).take k) =
        sumR k (fun j => if h : j < m * m then g ⟨j, h⟩ else 0) := by
    intro k hk g
    induction k with
    | zero => rfl
    | succ k' ih =>
      have hk_lt : k' < (List.finRange (m * m)).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hk_lt]
      have happ : ∀ (xs ys : List (Fin (m * m))),
          listSumM (M := R) (inst := NCRing.ofCRing R) g (xs ++ ys) =
          listSumM (M := R) (inst := NCRing.ofCRing R) g xs + listSumM (M := R) (inst := NCRing.ofCRing R) g ys := by
        intro xs ys; induction xs with
        | nil => simp [listSumM, CRing.zero_add]
        | cons a tl iha => simp [listSumM, iha, CRing.add_assoc]
      rw [happ, ih (by omega), sumR_succ]
      have hk' : k' < m * m := by omega
      simp only [listSumM, hk', ↓reduceDIte, List.getElem_finRange]
      change sumR k' (fun j => if h : j < m * m then g ⟨j, h⟩ else 0) + (g ⟨k', hk'⟩ + 0) = _
      rw [CRing.add_zero]
  have htot := hgo (m * m) (Nat.le_refl _) (fun i => (RAlg.smul (matCoords m hm A i) (matBasisElem m hm i)) r c)
  rw [List.take_of_length_le (by simp)] at htot
  rw [htot]
  have hrc_lt : r.val * m + c.val < m * m := by
    have h1 : r.val + 1 ≤ m := r.isLt
    have h2 : (r.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    have h3 : c.val < m := c.isLt
    omega
  have hterm : ∀ j < m * m,
      (if h : j < m * m then (RAlg.smul (matCoords m hm A ⟨j, h⟩) (matBasisElem m hm ⟨j, h⟩)) r c else 0) =
      if j = r.val * m + c.val then A r c else 0 := by
    intro j hj
    simp only [hj, ↓reduceDIte]
    change matCoords m hm A ⟨j, hj⟩ * (if r.val * m + c.val = j then 1 else 0) = _
    by_cases heq : j = r.val * m + c.val
    · subst heq
      simp only [↓reduceIte, CRing.mul_one]
      unfold matCoords
      have hdiv : (r.val * m + c.val) / m = r.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
      have hmod : (r.val * m + c.val) % m = c.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
      have hr_eq : (⟨(r.val * m + c.val) / m, Nat.div_lt_of_lt_mul hrc_lt⟩ : Fin m) = r := Fin.ext hdiv
      have hc_eq : (⟨(r.val * m + c.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = c := Fin.ext hmod
      rw [hr_eq, hc_eq]
    · have hne : r.val * m + c.val ≠ j := Ne.symm heq
      simp [heq, hne]
  rw [sumR_congr hterm]
  exact sumR_single hrc_lt (A r c)

/-- Linearity of `linForm : (Fin b → R) → MvFPS b R`. -/
theorem linForm_add {b : Nat} {R : Type u} [CRing R] (a1 a2 : Fin b → R) :
    linForm (fun i => a1 i + a2 i) = linForm a1 + linForm a2 := by
  unfold linForm
  have hadd : ∀ (f g : Fin b → MvFPS b R) (xs : List (Fin b)),
      listSumM (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R)) (fun i => f i + g i) xs =
      listSumM (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R)) f xs +
      listSumM (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R)) g xs := by
    intro f g xs
    induction xs with
    | nil => simp [listSumM]
    | cons x rest ih =>
      simp only [listSumM, ih]
      let A := f x; let B := g x
      let C := listSumM (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R)) f rest
      let D := listSumM (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R)) g rest
      change (A + B) + (C + D) = (A + C) + (B + D)
      rw [CRing.add_assoc, ← CRing.add_assoc B C D, CRing.add_comm B C,
          CRing.add_assoc C B D, ← CRing.add_assoc]
  rw [← hadd]
  have hcongr : ∀ (f g : Fin b → MvFPS b R) (xs : List (Fin b)),
      (∀ x ∈ xs, f x = g x) →
      listSumM (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R)) f xs =
      listSumM (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R)) g xs := by
    intro f g xs h
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [listSumM, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
  refine hcongr _ _ _ (fun i _ => ?_)
  have hmc : mvConst b (a1 i + a2 i) = mvConst b (a1 i) + mvConst b (a2 i) := by
    have hgo : ∀ (n : Nat) (x y : R), mvConst n (x + y) = mvConst n x + mvConst n y := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n' ihn =>
        intro x y
        show FPS.const (mvConst n' (x + y)) = FPS.const (mvConst n' x) + FPS.const (mvConst n' y)
        rw [ihn x y, FPS.const_add]
    exact hgo b (a1 i) (a2 i)
  rw [hmc, CRing.right_distrib]

theorem linForm_smul {b : Nat} {R : Type u} [CRing R] (c : R) (a : Fin b → R) :
    linForm (fun i => c * a i) = mvConst b c * linForm a := by
  unfold linForm
  have hmul : ∀ (s : MvFPS b R) (f : Fin b → MvFPS b R) (xs : List (Fin b)),
      s * listSumM (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R)) f xs =
      listSumM (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R)) (fun i => s * f i) xs := by
    intro s f xs
    induction xs with
    | nil => simp [listSumM]
    | cons x rest ih => simp [listSumM, CRing.left_distrib, ih]
  rw [hmul]
  have hcongr : ∀ (f g : Fin b → MvFPS b R) (xs : List (Fin b)),
      (∀ x ∈ xs, f x = g x) →
      listSumM (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R)) f xs =
      listSumM (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R)) g xs := by
    intro f g xs h
    induction xs with
    | nil => rfl
    | cons x rest ih => simp only [listSumM, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
  refine hcongr _ _ _ (fun i _ => ?_)
  have hmc : ∀ (n : Nat) (x y : R), mvConst n (x * y) = mvConst n x * mvConst n y := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n' ihn =>
      intro x y
      show FPS.const (mvConst n' (x * y)) = FPS.const (mvConst n' x) * FPS.const (mvConst n' y)
      rw [ihn x y, FPS.const_mul]
  rw [hmc b c (a i), CRing.mul_assoc]

/-- Concrete upper-triangular quadratic-shear register vector `Sym2Vec R b` of dimension `choose (b + 1) 2`. -/
def Sym2Vec (R : Type u) (b : Nat) : Type u :=
  (i j : Fin b) → i.val ≤ j.val → R

def sym2Add {b : Nat} {R : Type u} [CRing R] (v1 v2 : Sym2Vec R b) : Sym2Vec R b :=
  fun i j h => v1 i j h + v2 i j h

def sym2Smul {b : Nat} {R : Type u} [CRing R] (c : R) (v : Sym2Vec R b) : Sym2Vec R b :=
  fun i j h => c * v i j h

/-- Exact quadratic square `(∑ a_i z_i)^2` stored in `Sym2Vec R b` (ZERO division by 2!):
diagonal `(i, i) ↦ a_i^2`, off-diagonal `(i < j) ↦ 2 * a_i * a_j`. -/
def sym2Sq {b : Nat} {R : Type u} [CRing R] (a : Fin b → R) : Sym2Vec R b :=
  fun i j _ => if i = j then a i * a i else CRing.natCast 2 * (a i * a j)

/-- Exact upper-triangular index list of cardinality `choose (b + 1) 2`. -/
def upperPairs (b : Nat) : List { p : Fin b × Fin b // p.1.val ≤ p.2.val } :=
  (List.finRange b).flatMap fun i =>
    (List.finRange b).filterMap fun j =>
      if h : i.val ≤ j.val then some ⟨(i, j), h⟩ else none

/-- Cardinality of `upperPairs b` is literally `choose (b + 1) 2`! -/
theorem upperPairs_length (b : Nat) : (upperPairs b).length = choose (b + 1) 2 := by
  have hcnt : ∀ (n : Nat) (i : Fin n),
      ((List.finRange n).filterMap fun j => if h : i.val ≤ j.val then some (⟨(i, j), h⟩ : { p : Fin n × Fin n // p.1.val ≤ p.2.val }) else none).length =
      n - i.val := by
    intro n i
    have hgo : ∀ (k : Nat) (hk : k ≤ n),
        (((List.finRange n).take k).filterMap fun j =>
          if h : i.val ≤ j.val then some (⟨(i, j), h⟩ : { p : Fin n × Fin n // p.1.val ≤ p.2.val }) else none).length =
        k - min k i.val := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k' ih =>
        have hk_lt : k' < (List.finRange n).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hk_lt, List.filterMap_append, List.length_append, ih (by omega)]
        simp only [List.getElem_finRange, List.filterMap_cons, List.filterMap_nil]
        by_cases hle : i.val ≤ k' <;> simp [hle] <;> omega
    have hb := hgo n (Nat.le_refl n)
    rw [List.take_of_length_le (by simp)] at hb
    rw [hb]
    have hlt := i.isLt
    omega
  unfold upperPairs
  have hsum : ∀ (k : Nat) (hk : k ≤ b),
      (((List.finRange b).take k).flatMap fun i =>
        (List.finRange b).filterMap fun j =>
          if h : i.val ≤ j.val then some (⟨(i, j), h⟩ : { p : Fin b × Fin b // p.1.val ≤ p.2.val }) else none).length =
      sumNat k (fun r => b - r) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k' ih =>
      have hk_lt : k' < (List.finRange b).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hk_lt, List.flatMap_append, List.length_append,
          ih (by omega), sumNat_succ, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.getElem_finRange]
      exact congrArg (sumNat k' (fun r => b - r) + ·) (hcnt b ⟨k', by omega⟩)
  have htot := hsum b (Nat.le_refl b)
  rw [List.take_of_length_le (by simp)] at htot
  rw [htot]
  -- `∑_{r < b} (b - r) = choose (b + 1) 2` by induction on `b`!
  have hsum_choose : ∀ n : Nat, sumNat n (fun r => n - r) = choose (n + 1) 2 := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      have hch1 : ∀ k : Nat, choose k 1 = k := by
        intro k; induction k with | zero => rfl | succ k' ihk => rw [choose, choose_zero_right, ihk]; omega
      have hshift : sumNat (m + 1) (fun r => m + 1 - r) = (m + 1) + sumNat m (fun r => m - r) := by
        have hss : ∀ (k : Nat) (f : Nat → Nat), sumNat (k + 1) f = f 0 + sumNat k (fun r => f (r + 1)) := by
          intro k f
          induction k with
          | zero => simp [sumNat]
          | succ k' ihk => rw [sumNat_succ (k' + 1), ihk, sumNat_succ k', Nat.add_assoc]
        rw [hss m (fun r => m + 1 - r)]
        simp only [Nat.sub_zero]
        congr 1
        have hcongr : ∀ (k : Nat) (f g : Nat → Nat), (∀ r < k, f r = g r) → sumNat k f = sumNat k g := by
          intro k f g h
          induction k with
          | zero => rfl
          | succ k' ihk => rw [sumNat_succ, sumNat_succ, ihk (fun r hr => h r (by omega)), h k' (Nat.lt_succ_self k')]
        exact hcongr m _ _ (fun r _ => by omega)
      rw [hshift, ih]
      conv => rhs; rw [choose]
      rw [hch1 (m + 1)]
  exact hsum_choose b

/-- Polynomial embedding `sym2Poly : Sym2Vec R b → MvFPS b R` sending `v ↦ ∑_{i ≤ j} v(i,j) z_i z_j`. -/
def sym2Poly {b : Nat} {R : Type u} [CRing R] (v : Sym2Vec R b) : MvFPS b R :=
  listSumM (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R))
    (fun p => mvConst b (v p.val.1 p.val.2 p.property) * (mvVar p.val.1 * mvVar p.val.2))
    (upperPairs b)

theorem sym2Poly_add {b : Nat} {R : Type u} [CRing R] (v1 v2 : Sym2Vec R b) :
    sym2Poly (sym2Add v1 v2) = sym2Poly v1 + sym2Poly v2 := by
  letI : NCRing (MvFPS b R) := NCRing.ofCRing (MvFPS b R)
  unfold sym2Poly sym2Add
  have hadd : ∀ {α : Type _} (f g : α → MvFPS b R) (xs : List α),
      listSumM (fun x => f x + g x) xs = listSumM f xs + listSumM g xs := by
    intro α f g xs
    induction xs with
    | nil => simp [listSumM]
    | cons x rest ih =>
      simp only [listSumM, ih]
      let A := f x; let B := g x
      let C := listSumM f rest
      let D := listSumM g rest
      change (A + B) + (C + D) = (A + C) + (B + D)
      rw [CRing.add_assoc, ← CRing.add_assoc B C D, CRing.add_comm B C,
          CRing.add_assoc C B D, ← CRing.add_assoc]
  rw [← hadd]
  have hcongr : ∀ {α : Type _} (f g : α → MvFPS b R) (xs : List α),
      (∀ x ∈ xs, f x = g x) → listSumM f xs = listSumM g xs := by
    intro α f g xs h
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      rw [listSumM, listSumM, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
  refine hcongr _ _ _ (fun p _ => ?_)
  have hmc : ∀ (n : Nat) (x y : R), mvConst n (x + y) = mvConst n x + mvConst n y := by
    intro n; induction n with | zero => intro _ _; rfl | succ n' ih =>
      intro x y; show FPS.const (mvConst n' (x + y)) = FPS.const (mvConst n' x) + FPS.const (mvConst n' y)
      rw [ih x y, FPS.const_add]
  rw [hmc, CRing.right_distrib]

theorem sym2Poly_smul {b : Nat} {R : Type u} [CRing R] (c : R) (v : Sym2Vec R b) :
    sym2Poly (sym2Smul c v) = mvConst b c * sym2Poly v := by
  letI : NCRing (MvFPS b R) := NCRing.ofCRing (MvFPS b R)
  unfold sym2Poly sym2Smul
  have hmul : ∀ {α : Type _} (s : MvFPS b R) (f : α → MvFPS b R) (xs : List α),
      s * listSumM f xs = listSumM (fun x => s * f x) xs := by
    intro α s f xs
    induction xs with
    | nil => simp [listSumM]
    | cons x rest ih => simp [listSumM, CRing.left_distrib, ih]
  rw [hmul]
  have hcongr : ∀ {α : Type _} (f g : α → MvFPS b R) (xs : List α),
      (∀ x ∈ xs, f x = g x) → listSumM f xs = listSumM g xs := by
    intro α f g xs h
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      rw [listSumM, listSumM, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
  refine hcongr _ _ _ (fun p _ => ?_)
  have hmc : ∀ (n : Nat) (x y : R), mvConst n (x * y) = mvConst n x * mvConst n y := by
    intro n; induction n with | zero => intro _ _; rfl | succ n' ih =>
      intro x y; show FPS.const (mvConst n' (x * y)) = FPS.const (mvConst n' x) * FPS.const (mvConst n' y)
      rw [ih x y, FPS.const_mul]
  rw [hmc, CRing.mul_assoc]

/-- Exact quadratic identity `sym2Poly (sym2Sq a) = CRing.pow (linForm a) 2` (ZERO division by 2!). -/
theorem sym2Poly_sq {b : Nat} {R : Type u} [CRing R] (a : Fin b → R) :
    sym2Poly (sym2Sq a) = CRing.pow (linForm a) 2 := by
  -- Expand `(∑_{i < b} a_i z_i)^2 = ∑_{i < b} ∑_{j < b} (a_i a_j) (z_i z_j)` and group `i < j` with `j < i`!
  letI : NCRing (MvFPS b R) := NCRing.ofCRing (MvFPS b R)
  have hmc_mul : ∀ (n : Nat) (x y : R), mvConst n (x * y) = mvConst n x * mvConst n y := by
    intro n; induction n with | zero => intro _ _; rfl | succ n' ih =>
      intro x y; show FPS.const (mvConst n' (x * y)) = FPS.const (mvConst n' x) * FPS.const (mvConst n' y)
      rw [ih x y, FPS.const_mul]
  have hmc_add : ∀ (n : Nat) (x y : R), mvConst n (x + y) = mvConst n x + mvConst n y := by
    intro n; induction n with | zero => intro _ _; rfl | succ n' ih =>
      intro x y; show FPS.const (mvConst n' (x + y)) = FPS.const (mvConst n' x) + FPS.const (mvConst n' y)
      rw [ih x y, FPS.const_add]
  have hls_app : ∀ {α : Type _} (f : α → MvFPS b R) (xs ys : List α),
      listSumM f (xs ++ ys) = listSumM f xs + listSumM f ys := by
    intro α f xs ys; induction xs with | nil => simp [listSumM, CRing.zero_add] | cons x tl ih => simp [listSumM, ih, CRing.add_assoc]
  have hls_fm : ∀ {α β : Type _} (f : β → MvFPS b R) (g : α → List β) (xs : List α),
      listSumM f (xs.flatMap g) = listSumM (fun x => listSumM f (g x)) xs := by
    intro α β f g xs; induction xs with
    | nil => rfl
    | cons x tl ih => rw [List.flatMap_cons, hls_app, listSumM, ih]
  have hls_congr : ∀ {α : Type _} (f g : α → MvFPS b R) (xs : List α),
      (∀ x ∈ xs, f x = g x) → listSumM f xs = listSumM g xs := by
    intro α f g xs h; induction xs with
    | nil => rfl
    | cons x tl ih => rw [listSumM, listSumM, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
  have hls_mul_l : ∀ {α : Type _} (s : MvFPS b R) (f : α → MvFPS b R) (xs : List α),
      s * listSumM f xs = listSumM (fun x => s * f x) xs := by
    intro α s f xs; induction xs with | nil => simp [listSumM] | cons x tl ih => simp [listSumM, CRing.left_distrib, ih]
  have hls_mul_r : ∀ {α : Type _} (f : α → MvFPS b R) (s : MvFPS b R) (xs : List α),
      listSumM f xs * s = listSumM (fun x => f x * s) xs := by
    intro α f s xs; induction xs with | nil => simp [listSumM] | cons x tl ih => simp [listSumM, CRing.right_distrib, ih]
  have hls_add : ∀ {α : Type _} (f g : α → MvFPS b R) (xs : List α),
      listSumM (fun x => f x + g x) xs = listSumM f xs + listSumM g xs := by
    intro α f g xs; induction xs with | nil => simp [listSumM] | cons x tl ih =>
      simp only [listSumM, ih]
      let A := f x; let B := g x; let C := listSumM f tl; let D := listSumM g tl
      change (A + B) + (C + D) = (A + C) + (B + D)
      rw [CRing.add_assoc, ← CRing.add_assoc B C D, CRing.add_comm B C, CRing.add_assoc C B D, ← CRing.add_assoc]
  have hls_swap : ∀ {α β : Type _} (f : α → β → MvFPS b R) (xs : List α) (ys : List β),
      listSumM (fun x => listSumM (fun y => f x y) ys) xs =
      listSumM (fun y => listSumM (fun x => f x y) xs) ys := by
    intro α β f xs ys
    induction xs with
    | nil =>
      induction ys with | nil => rfl | cons y tl ihy => rw [listSumM, listSumM, ← ihy]; exact (CRing.zero_add 0).symm
    | cons x tl ihx =>
      rw [listSumM, ihx, ← hls_add]
      rfl
  -- Define symmetric term `T i j = mvConst b (a i * a j) * (mvVar i * mvVar j)`
  let T : Fin b → Fin b → MvFPS b R := fun i j => mvConst b (a i * a j) * (mvVar i * mvVar j)
  have hTsym : ∀ i j : Fin b, T j i = T i j := by
    intro i j; simp only [T, CRing.mul_comm (a j) (a i), CRing.mul_comm (mvVar j) (mvVar i)]
  -- RHS: `(linForm a)^2 = ∑_i ∑_j T i j`
  have hRHS : CRing.pow (linForm a) 2 =
      listSumM (fun i => listSumM (fun j => T i j) (List.finRange b)) (List.finRange b) := by
    simp only [CRing.pow, CRing.one_mul, linForm]
    rw [hls_mul_r]
    refine hls_congr _ _ _ (fun i _ => ?_)
    rw [hls_mul_l]
    refine hls_congr _ _ _ (fun j _ => ?_)
    simp only [T, hmc_mul]
    let Ai := mvConst b (a i); let Aj := mvConst b (a j)
    let Zi := mvVar (R := R) i; let Zj := mvVar (R := R) j
    change (Ai * Zi) * (Aj * Zj) = (Ai * Aj) * (Zi * Zj)
    rw [CRing.mul_assoc Ai Zi, ← CRing.mul_assoc Zi Aj Zj, CRing.mul_comm Zi Aj,
        CRing.mul_assoc Aj Zi Zj, ← CRing.mul_assoc Ai Aj]
  -- LHS: `sym2Poly (sym2Sq a) = ∑_i ∑_j (if i = j then T i j else if i.val < j.val then T i j + T i j else 0)`
  have hLHS : sym2Poly (sym2Sq a) =
      listSumM (fun i => listSumM (fun j =>
        if i = j then T i j else if i.val < j.val then T i j + T i j else 0) (List.finRange b)) (List.finRange b) := by
    unfold sym2Poly upperPairs
    rw [hls_fm]
    refine hls_congr _ _ _ (fun i _ => ?_)
    have hfm : ∀ (xs : List (Fin b)),
        listSumM (fun p : { p : Fin b × Fin b // p.1.val ≤ p.2.val } =>
            mvConst b (sym2Sq a p.val.1 p.val.2 p.property) * (mvVar p.val.1 * mvVar p.val.2))
          (xs.filterMap fun j => if h : i.val ≤ j.val then some ⟨(i, j), h⟩ else none) =
        listSumM (fun j => if i = j then T i j else if i.val < j.val then T i j + T i j else 0) xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons j rest ihj =>
        simp only [List.filterMap_cons]
        by_cases hle : i.val ≤ j.val
        · simp only [hle, ↓reduceDIte, listSumM, ihj]
          congr 1
          by_cases hij : i = j
          · simp [sym2Sq, hij, T]
          · have hlt : i.val < j.val := by
              have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
              omega
            simp only [sym2Sq, hij, hlt, ↓reduceIte, T]
            have h2 : (CRing.natCast 2 : R) * (a i * a j) = a i * a j + a i * a j := by
              simp only [CRing.natCast, CRing.zero_add, CRing.right_distrib, CRing.one_mul]
            rw [h2, hmc_add, CRing.right_distrib]
        · have hne : i ≠ j := fun h => hle (by rw [h]; exact Nat.le_refl _)
          have hnotlt : ¬ (i.val < j.val) := by omega
          simp only [hle, ↓reduceDIte, hne, hnotlt, ↓reduceIte, listSumM, CRing.zero_add, ihj]
    exact hfm (List.finRange b)
  -- Split `∑_i ∑_j T i j` into `i = j`, `i < j`, `j < i` and swap the last sum!
  have hsplit : ∀ i j : Fin b,
      T i j = (if i = j then T i j else 0) + (if i.val < j.val then T i j else 0) +
              (if j.val < i.val then T i j else 0) := by
    intro i j
    by_cases h1 : i = j
    · subst h1; simp
    · by_cases h2 : i.val < j.val
      · have h3 : ¬ (j.val < i.val) := by omega
        simp [h1, h2, h3, CRing.zero_add]
      · have h3 : j.val < i.val := by
          have hne : i.val ≠ j.val := fun h => h1 (Fin.ext h)
          omega
        simp [h1, h2, h3, CRing.zero_add]
  have hRHS2 :
      listSumM (fun i => listSumM (fun j => T i j) (List.finRange b)) (List.finRange b) =
      listSumM (fun i => listSumM (fun j => if i = j then T i j else 0) (List.finRange b)) (List.finRange b) +
      listSumM (fun i => listSumM (fun j => if i.val < j.val then T i j else 0) (List.finRange b)) (List.finRange b) +
      listSumM (fun i => listSumM (fun j => if j.val < i.val then T i j else 0) (List.finRange b)) (List.finRange b) := by
    have hs1 : listSumM (fun i => listSumM (fun j => T i j) (List.finRange b)) (List.finRange b) =
        listSumM (fun i => listSumM (fun j =>
          ((if i = j then T i j else 0) + (if i.val < j.val then T i j else 0)) +
          (if j.val < i.val then T i j else 0)) (List.finRange b)) (List.finRange b) :=
      hls_congr _ _ _ (fun i _ => hls_congr _ _ _ (fun j _ => hsplit i j))
    rw [hs1]
    have hs2 : ∀ i : Fin b,
        listSumM (fun j =>
          ((if i = j then T i j else 0) + (if i.val < j.val then T i j else 0)) +
          (if j.val < i.val then T i j else 0)) (List.finRange b) =
        (listSumM (fun j => if i = j then T i j else 0) (List.finRange b) +
         listSumM (fun j => if i.val < j.val then T i j else 0) (List.finRange b)) +
        listSumM (fun j => if j.val < i.val then T i j else 0) (List.finRange b) := by
      intro i; rw [hls_add, hls_add]
    rw [hls_congr _ _ _ (fun i _ => hs2 i), hls_add, hls_add]
  have hswap_lt :
      listSumM (fun i => listSumM (fun j => if j.val < i.val then T i j else 0) (List.finRange b)) (List.finRange b) =
      listSumM (fun i => listSumM (fun j => if i.val < j.val then T i j else 0) (List.finRange b)) (List.finRange b) := by
    rw [hls_swap]
    refine hls_congr _ _ _ (fun j _ => hls_congr _ _ _ (fun i _ => ?_))
    by_cases h : j.val < i.val <;> simp [h, hTsym]
  rw [hLHS, hRHS, hRHS2, hswap_lt, CRing.add_assoc, ← hls_add, ← hls_add]
  refine hls_congr _ _ _ (fun i _ => ?_)
  rw [← hls_add, ← hls_add]
  refine hls_congr _ _ _ (fun j _ => ?_)
  by_cases h1 : i = j
  · subst h1; simp
  · by_cases h2 : i.val < j.val <;> simp [h1, h2, CRing.zero_add]

/-! ## 3. Literal Concrete `MatWork3Instr` & `MatPass4Instr` Machines for Arbitrary Non-Commuting Catalysts -/

/--
Concrete 3-slot matrix work instruction on `(W : Mat m R, U : Mat m R, V : Sym2Vec R (m * m))`
(`2 * m^2 + choose (m^2 + 1) 2` scalars total; NO destination register is ever read on any RHS!):
  * `addInput tgt c`:           `r_tgt ← r_tgt + c • A` (1 matrix input access)
  * `addSymSq src c`:           `V ← V + c • sym2Sq (coords r_src)` (0 accesses)
  * `addOutLift dst invF13 ts`: `r_dst ← r_dst + symLift 13 invF13 basis (evalBivar (linForm r_other) (sym2Poly V) ts)` (0 accesses)
  * `addConst dst M0`:          `r_dst ← r_dst + M0` (0 accesses; used for `d = 0` identity `1`)
  * `addMatPow dst d c`:        `r_dst ← r_dst + c • (r_other)^d` (0 accesses; used for digit powers)
where `false` denotes `W` and `true` denotes `U`.
-/
inductive MatWork3Instr (m : Nat) (R : Type u) where
  | addInput (tgt : Bool) (c : R) : MatWork3Instr m R
  | addSymSq (src : Bool) (c : R) : MatWork3Instr m R
  | addOutLift (dst : Bool) (invFact13 : R) (terms : List (Nat × Nat × R)) : MatWork3Instr m R
  | addConst (dst : Bool) (M0 : Mat m R) : MatWork3Instr m R
  | addMatPow (dst : Bool) (d : Nat) (c : R) : MatWork3Instr m R

def MatWork3Prog.accesses {m : Nat} {R : Type u} : List (MatWork3Instr m R) → Nat
  | [] => 0
  | .addInput _ _ :: rest => 1 + MatWork3Prog.accesses rest
  | _ :: rest => MatWork3Prog.accesses rest

theorem MatWork3Prog.accesses_append {m : Nat} {R : Type u} (p q : List (MatWork3Instr m R)) :
    MatWork3Prog.accesses (p ++ q) = MatWork3Prog.accesses p + MatWork3Prog.accesses q := by
  induction p with
  | nil => simp [MatWork3Prog.accesses]
  | cons i rest ih => cases i <;> simp [MatWork3Prog.accesses, ih, Nat.add_assoc]

def MatWork3Instr.exec {m : Nat} (hm : 0 < m) {R : Type u} [CRing R] (A : Mat m R)
    (st : Mat m R × Mat m R × Sym2Vec R (m * m)) :
    MatWork3Instr m R → Mat m R × Mat m R × Sym2Vec R (m * m)
  | .addInput false c => (st.1 + matSmul c A, st.2.1, st.2.2)
  | .addInput true c  => (st.1, st.2.1 + matSmul c A, st.2.2)
  | .addSymSq false c => (st.1, st.2.1, sym2Add st.2.2 (sym2Smul c (sym2Sq (matCoords m hm st.1))))
  | .addSymSq true c  => (st.1, st.2.1, sym2Add st.2.2 (sym2Smul c (sym2Sq (matCoords m hm st.2.1))))
  | .addOutLift false invF13 terms =>
    let Δ := symLift 13 invF13 (matBasisElem m hm)
      (evalBivar (linForm (matCoords m hm st.2.1)) (sym2Poly st.2.2)
        (terms.map fun (a, d, c) => (a, d, mvConst (m * m) c)))
    (st.1 + Δ, st.2.1, st.2.2)
  | .addOutLift true invF13 terms =>
    let Δ := symLift 13 invF13 (matBasisElem m hm)
      (evalBivar (linForm (matCoords m hm st.1)) (sym2Poly st.2.2)
        (terms.map fun (a, d, c) => (a, d, mvConst (m * m) c)))
    (st.1, st.2.1 + Δ, st.2.2)
  | .addConst false M0 => (st.1 + M0, st.2.1, st.2.2)
  | .addConst true M0  => (st.1, st.2.1 + M0, st.2.2)
  | .addMatPow false d c => (st.1 + matSmul c (NCRing.pow st.2.1 d), st.2.1, st.2.2)
  | .addMatPow true d c  => (st.1, st.2.1 + matSmul c (NCRing.pow st.1 d), st.2.2)

def MatWork3Prog.exec {m : Nat} (hm : 0 < m) {R : Type u} [CRing R] (A : Mat m R) :
    List (MatWork3Instr m R) → (Mat m R × Mat m R × Sym2Vec R (m * m)) →
    (Mat m R × Mat m R × Sym2Vec R (m * m))
  | [], st => st
  | i :: rest, st => MatWork3Prog.exec hm A rest (i.exec hm A st)

theorem MatWork3Prog.exec_append {m : Nat} (hm : 0 < m) {R : Type u} [CRing R] (A : Mat m R)
    (p q : List (MatWork3Instr m R)) (st : Mat m R × Mat m R × Sym2Vec R (m * m)) :
    MatWork3Prog.exec hm A (p ++ q) st = MatWork3Prog.exec hm A q (MatWork3Prog.exec hm A p st) := by
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih => exact ih (i.exec hm A st)

/-- Swap the roles of the two matrix registers `W ↔ U` (leaving `V` untouched!). -/
def MatWork3Instr.swapWU {m : Nat} {R : Type u} : MatWork3Instr m R → MatWork3Instr m R
  | .addInput tgt c => .addInput (!tgt) c
  | .addSymSq src c => .addSymSq (!src) c
  | .addOutLift dst invF13 terms => .addOutLift (!dst) invF13 terms
  | .addConst dst M0 => .addConst (!dst) M0
  | .addMatPow dst d c => .addMatPow (!dst) d c

def MatWork3Prog.swapWU {m : Nat} {R : Type u} (p : List (MatWork3Instr m R)) : List (MatWork3Instr m R) :=
  p.map MatWork3Instr.swapWU

theorem MatWork3Prog.swapWU_accesses {m : Nat} {R : Type u} (p : List (MatWork3Instr m R)) :
    MatWork3Prog.accesses (MatWork3Prog.swapWU p) = MatWork3Prog.accesses p := by
  induction p with
  | nil => rfl
  | cons i rest ih =>
    cases i <;> (
      change MatWork3Prog.accesses (MatWork3Instr.swapWU _ :: MatWork3Prog.swapWU rest) = _
      simp only [MatWork3Instr.swapWU, MatWork3Prog.accesses, ih])

theorem MatWork3Prog.exec_swapWU {m : Nat} (hm : 0 < m) {R : Type u} [CRing R] (A : Mat m R)
    (p : List (MatWork3Instr m R)) (W U : Mat m R) (V : Sym2Vec R (m * m)) :
    let res := MatWork3Prog.exec hm A p (U, W, V)
    MatWork3Prog.exec hm A (MatWork3Prog.swapWU p) (W, U, V) = (res.2.1, res.1, res.2.2) := by
  induction p generalizing W U V with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | addInput tgt c => cases tgt <;> exact ih _ _ _
    | addSymSq src c => cases src <;> exact ih _ _ _
    | addOutLift dst invF13 ts => cases dst <;> exact ih _ _ _
    | addConst dst M0 => cases dst <;> exact ih _ _ _
    | addMatPow dst d c => cases dst <;> exact ih _ _ _

/-- Exact additive inverse of any `MatWork3Instr`. -/
def MatWork3Instr.neg {m : Nat} {R : Type u} [CRing R] : MatWork3Instr m R → MatWork3Instr m R
  | .addInput tgt c => .addInput tgt (-c)
  | .addSymSq src c => .addSymSq src (-c)
  | .addOutLift dst invF13 ts => .addOutLift dst invF13 (ts.map fun (a, b, c) => (a, b, -c))
  | .addConst dst M0 => .addConst dst (-M0)
  | .addMatPow dst d c => .addMatPow dst d (-c)

def MatWork3Prog.invert {m : Nat} {R : Type u} [CRing R] : List (MatWork3Instr m R) → List (MatWork3Instr m R)
  | [] => []
  | i :: rest => MatWork3Prog.invert rest ++ [i.neg]

theorem MatWork3Prog.invert_accesses {m : Nat} {R : Type u} [CRing R] (p : List (MatWork3Instr m R)) :
    MatWork3Prog.accesses (MatWork3Prog.invert p) = MatWork3Prog.accesses p := by
  induction p with
  | nil => rfl
  | cons i rest ih =>
    cases i <;> simp [MatWork3Prog.invert, MatWork3Instr.neg, MatWork3Prog.accesses_append,
                      MatWork3Prog.accesses, ih] <;> omega

private theorem evalBivar_neg_terms {R : Type u} [CRing R] (u v : R) (ts : List (Nat × Nat × R)) :
    evalBivar u v (ts.map fun (a, b, c) => (a, b, -c)) = -(evalBivar u v ts) := by
  induction ts with
  | nil => simp [evalBivar]
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c⟩
    simp only [List.map, evalBivar, ih, CRing.neg_mul, CRing.neg_add_rev]

private theorem symLift_neg {b : Nat} {R M : Type u} [CRing R] [RAlg R M]
    (N : Nat) (invFactN : R) (e : Fin b → M) (f : MvFPS b R) :
    symLift N invFactN e (-f) = -(symLift N invFactN e f) := by
  have h0 : symLift N invFactN e (f + -f) = 0 := by
    rw [CRing.add_neg]
    unfold symLift
    have hmv0 : ∀ {n : Nat} (α : Fin n → Nat), mvCoeff α (0 : MvFPS n R) = 0 := by
      intro n; induction n with | zero => intro _; rfl | succ n' ih => intro α; exact ih _
    have hsum0 : listSumM (fun w =>
        RAlg.smul (CRing.natCast (profileFact (wordProfile w)) * mvCoeff (wordProfile w) (0 : MvFPS b R))
          (wordProdM e w)) (allWords b N) = 0 := by
      have hgo : ∀ (xs : List (List (Fin b))),
          listSumM (fun w => RAlg.smul (0 : R) (wordProdM e w)) xs = 0 := by
        intro xs; induction xs with | nil => rfl | cons x tl ih => rw [listSumM, RAlg.zero_smul, ih, NCRing.zero_add]
      have hcongr : ∀ (xs : List (List (Fin b))),
          listSumM (fun w => RAlg.smul (CRing.natCast (profileFact (wordProfile w)) * mvCoeff (wordProfile w) (0 : MvFPS b R)) (wordProdM e w)) xs =
          listSumM (fun w => RAlg.smul (0 : R) (wordProdM e w)) xs := by
        intro xs; induction xs with
        | nil => rfl
        | cons x tl ih => rw [listSumM, listSumM, hmv0, CRing.mul_zero, ih]
      rw [hcongr, hgo]
    rw [hsum0, RAlg.smul_zero]
  rw [symLift_add] at h0
  exact (NCRing.neg_eq_of_add_eq_zero h0).symm

theorem MatWork3Instr.exec_neg {m : Nat} (hm : 0 < m) {R : Type u} [CRing R] (A : Mat m R)
    (i : MatWork3Instr m R) (st : Mat m R × Mat m R × Sym2Vec R (m * m)) :
    i.neg.exec hm A (i.exec hm A st) = st := by
  rcases st with ⟨W, U, V⟩
  cases i with
  | addInput tgt c =>
    cases tgt <;> simp only [MatWork3Instr.neg, MatWork3Instr.exec, matSmul_neg,
                             NCRing.add_assoc, NCRing.add_neg, NCRing.add_zero]
  | addSymSq src c =>
    cases src <;> (
      simp only [MatWork3Instr.neg, MatWork3Instr.exec]
      congr 1; congr 1
      funext i j h
      simp only [sym2Add, sym2Smul, CRing.neg_mul, CRing.add_assoc, CRing.add_neg, CRing.add_zero])
  | addOutLift dst invF13 ts =>
    cases dst <;> (
      simp only [MatWork3Instr.neg, MatWork3Instr.exec]
      have hmap :
          (ts.map (fun (a, b, c) => (a, b, -c))).map (fun (a, d, c) => (a, d, mvConst (m * m) c)) =
          (ts.map (fun (a, d, c) => (a, d, mvConst (m * m) c))).map (fun (a, b, c) => (a, b, -c)) := by
        have hmc_neg : ∀ (n : Nat) (x : R), mvConst n (-x) = -(mvConst n x) := by
          intro n; induction n with | zero => intro _; rfl | succ n' ihn =>
            intro x; show FPS.const (mvConst n' (-x)) = -(FPS.const (mvConst n' x))
            rw [ihn]; apply FPS.ext; intro r
            change (if r = 0 then -(mvConst n' x) else 0) = -(if r = 0 then mvConst n' x else 0)
            by_cases hr : r = 0 <;> simp [hr]
        simp only [List.map_map]
        apply congrArg (fun f => List.map f ts)
        funext ⟨a, d, c⟩
        simp [Function.comp, hmc_neg]
      rw [hmap, evalBivar_neg_terms, symLift_neg, NCRing.add_assoc, NCRing.add_neg, NCRing.add_zero])
  | addConst dst M0 =>
    cases dst <;> simp only [MatWork3Instr.neg, MatWork3Instr.exec, NCRing.add_assoc, NCRing.add_neg, NCRing.add_zero]
  | addMatPow dst d c =>
    cases dst <;> simp only [MatWork3Instr.neg, MatWork3Instr.exec, matSmul_neg,
                             NCRing.add_assoc, NCRing.add_neg, NCRing.add_zero]

theorem MatWork3Prog.exec_invert {m : Nat} (hm : 0 < m) {R : Type u} [CRing R] (A : Mat m R)
    (p : List (MatWork3Instr m R)) (st : Mat m R × Mat m R × Sym2Vec R (m * m)) :
    MatWork3Prog.exec hm A (MatWork3Prog.invert p) (MatWork3Prog.exec hm A p st) = st := by
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih =>
    simp only [MatWork3Prog.invert, MatWork3Prog.exec, MatWork3Prog.exec_append, ih, i.exec_neg]

theorem MatWork3Prog.exec_invert_clean {m : Nat} (hm : 0 < m) {R : Type u} [CRing R] (A Y : Mat m R)
    (p : List (MatWork3Instr m R))
    (hp : ∀ W U V, MatWork3Prog.exec hm A p (W, U, V) = (W + Y, U, V))
    (W U : Mat m R) (V : Sym2Vec R (m * m)) :
    MatWork3Prog.exec hm A (MatWork3Prog.invert p) (W, U, V) = (W + -Y, U, V) := by
  have h1 := MatWork3Prog.exec_invert hm A p (W + -Y, U, V)
  rw [hp (W + -Y) U V, NCRing.add_assoc, NCRing.neg_add, NCRing.add_zero] at h1
  exact h1

/-- Compose a `MatWork3Prog` `P` with a clean block family `Q : R → List (MatWork3Instr m R)`
computing `W ← W + c • g(A)` (swapping `W ↔ U` whenever `P` writes to `U`)! -/
def MatWork3Prog.compose {m : Nat} {R : Type u}
    (P : List (MatWork3Instr m R)) (Q : R → List (MatWork3Instr m R)) : List (MatWork3Instr m R) :=
  P.flatMap fun i =>
    match i with
    | .addInput false c => Q c
    | .addInput true c  => MatWork3Prog.swapWU (Q c)
    | other => [other]

theorem MatWork3Prog.compose_accesses {m : Nat} {R : Type u}
    (P : List (MatWork3Instr m R)) (Q : R → List (MatWork3Instr m R)) (tQ : Nat)
    (hQ : ∀ c, MatWork3Prog.accesses (Q c) = tQ) :
    MatWork3Prog.accesses (MatWork3Prog.compose P Q) = MatWork3Prog.accesses P * tQ := by
  induction P with
  | nil => simp [MatWork3Prog.compose, MatWork3Prog.accesses]
  | cons i rest ih =>
    cases i with
    | addInput tgt c =>
      cases tgt
      · change MatWork3Prog.accesses (Q c ++ MatWork3Prog.compose rest Q) =
          (1 + MatWork3Prog.accesses rest) * tQ
        rw [MatWork3Prog.accesses_append, hQ c, ih, Nat.add_mul, Nat.one_mul]
      · change MatWork3Prog.accesses (MatWork3Prog.swapWU (Q c) ++ MatWork3Prog.compose rest Q) =
          (1 + MatWork3Prog.accesses rest) * tQ
        rw [MatWork3Prog.accesses_append, MatWork3Prog.swapWU_accesses, hQ c, ih, Nat.add_mul, Nat.one_mul]
    | addSymSq _ _ =>
      change MatWork3Prog.accesses (_ :: MatWork3Prog.compose rest Q) = MatWork3Prog.accesses rest * tQ
      simp only [MatWork3Prog.accesses, ih]
    | addOutLift _ _ _ =>
      change MatWork3Prog.accesses (_ :: MatWork3Prog.compose rest Q) = MatWork3Prog.accesses rest * tQ
      simp only [MatWork3Prog.accesses, ih]
    | addConst _ _ =>
      change MatWork3Prog.accesses (_ :: MatWork3Prog.compose rest Q) = MatWork3Prog.accesses rest * tQ
      simp only [MatWork3Prog.accesses, ih]
    | addMatPow _ _ _ =>
      change MatWork3Prog.accesses (_ :: MatWork3Prog.compose rest Q) = MatWork3Prog.accesses rest * tQ
      simp only [MatWork3Prog.accesses, ih]

theorem MatWork3Prog.compose_exec {m : Nat} (hm : 0 < m) {R : Type u} [CRing R]
    (A B : Mat m R) (P : List (MatWork3Instr m R)) (Q : R → List (MatWork3Instr m R))
    (hQ : ∀ c W U V, MatWork3Prog.exec hm A (Q c) (W, U, V) = (W + matSmul c B, U, V))
    (st : Mat m R × Mat m R × Sym2Vec R (m * m)) :
    MatWork3Prog.exec hm A (MatWork3Prog.compose P Q) st = MatWork3Prog.exec hm B P st := by
  induction P generalizing st with
  | nil => rfl
  | cons i rest ih =>
    rcases st with ⟨W, U, V⟩
    cases i with
    | addInput tgt c =>
      cases tgt
      · simp only [MatWork3Prog.compose, List.flatMap_cons, MatWork3Prog.exec_append, hQ c W U V]
        exact ih (W + matSmul c B, U, V)
      · simp only [MatWork3Prog.compose, List.flatMap_cons, MatWork3Prog.exec_append]
        rw [MatWork3Prog.exec_swapWU, hQ c U W V]
        exact ih (W, U + matSmul c B, V)
    | addSymSq src _ =>
      cases src <;> exact ih _
    | addOutLift dst _ _ =>
      cases dst <;> exact ih _
    | addConst dst _ =>
      cases dst <;> exact ih _
    | addMatPow dst _ _ =>
      cases dst <;> exact ih _

/-! ## 4. Lifting `prog3r_8call_x13_trotter` to Arbitrary Non-Commuting `(W, U, V)` -/

/-- Lift a quadratic-shear (`deg_w = 2`) `Pass3InstrR R` directly into `MatWork3Instr m R`! -/
def liftQuadInstr {m : Nat} {R : Type u} (invFact13 : R) : Pass3InstrR R → MatWork3Instr m R
  | .addOut terms => .addOutLift false invFact13 terms
  | .addWorkV c _ => .addSymSq true c
  | .addInputU c  => .addInput true c

def liftQuadProg {m : Nat} {R : Type u} (invFact13 : R) (p : List (Pass3InstrR R)) :
    List (MatWork3Instr m R) :=
  p.map (liftQuadInstr invFact13)

theorem liftQuadProg_accesses {m : Nat} {R : Type u} (invFact13 : R) (p : List (Pass3InstrR R)) :
    MatWork3Prog.accesses (liftQuadProg (m := m) invFact13 p) = Pass3Prog.accesses p := by
  induction p with
  | nil => rfl
  | cons i rest ih =>
    cases i <;> (
      change MatWork3Prog.accesses (liftQuadInstr invFact13 _ :: liftQuadProg invFact13 rest) = _
      simp only [liftQuadInstr, MatWork3Prog.accesses, Pass3Prog.accesses, ih])

/-- Predicate asserting every `addWorkV` instruction in `p` has degree `2` (pure quadratic shear!). -/
def isQuadShear {R : Type u} : List (Pass3InstrR R) → Prop
  | [] => True
  | .addWorkV _ d :: rest => d = 2 ∧ isQuadShear rest
  | _ :: rest => isQuadShear rest

private theorem isQuadShear_scaleOut {R : Type u} [CRing R] (s : R) (p : List Pass3Instr) :
    isQuadShear p → isQuadShear (Pass3Prog.scaleOut s p) := by
  induction p with
  | nil => intro _; trivial
  | cons i rest ih =>
    cases i with
    | addOut _ => exact ih
    | addWorkV c d => rintro ⟨hd, hr⟩; exact ⟨hd, ih hr⟩
    | addInputU _ => exact ih

private theorem prog3r_8call_x13_trotter_isQuad : isQuadShear prog3r_8call_x13_trotter := by
  simp [prog3r_8call_x13_trotter, loopStep, isQuadShear]

/-- Lift `Pass3InstrR R` coefficients into `MvFPS b R` via `mvConst b`. -/
def liftPass3ToMvFPS (b : Nat) {R : Type u} [CRing R] : List (Pass3InstrR R) → List (Pass3InstrR (MvFPS b R)) :=
  List.map fun i =>
    match i with
    | .addOut ts => .addOut (ts.map fun (a, d, c) => (a, d, mvConst b c))
    | .addWorkV c d => .addWorkV (mvConst b c) d
    | .addInputU c => .addInputU (mvConst b c)

private theorem liftPass3ToMvFPS_scaleOut (b : Nat) {R : Type u} [CRing R] (s : R) (p : List Pass3Instr) :
    liftPass3ToMvFPS b (Pass3Prog.scaleOut s p) = Pass3Prog.scaleOut (mvConst b s) p := by
  have hmc_mul : ∀ (n : Nat) (x y : R), mvConst n (x * y) = mvConst n x * mvConst n y := by
    intro n; induction n with | zero => intro _ _; rfl | succ n' ih =>
      intro x y; show FPS.const (mvConst n' (x * y)) = FPS.const (mvConst n' x) * FPS.const (mvConst n' y)
      rw [ih x y, FPS.const_mul]
  have hmc_int : ∀ (n : Nat) (z : Int), mvConst n (CRing.intCast z : R) = (CRing.intCast z : MvFPS n R) := by
    have hmc_nat : ∀ (n k : Nat), mvConst n (CRing.natCast k : R) = (CRing.natCast k : MvFPS n R) := by
      intro n k
      induction k with
      | zero =>
        simp only [CRing.natCast_zero]
        induction n with | zero => rfl | succ n' ihn => show FPS.const (mvConst n' 0) = 0; rw [ihn]; exact FPS.const_zero
      | succ k' ihk =>
        have hadd : ∀ (n : Nat) (x y : R), mvConst n (x + y) = mvConst n x + mvConst n y := by
          intro n; induction n with | zero => intro _ _; rfl | succ n' ihn =>
            intro x y; show FPS.const (mvConst n' (x + y)) = FPS.const (mvConst n' x) + FPS.const (mvConst n' y)
            rw [ihn x y, FPS.const_add]
        have h1 : ∀ n : Nat, mvConst n (1 : R) = (1 : MvFPS n R) := by
          intro n; induction n with | zero => rfl | succ n' ihn => show FPS.const (mvConst n' 1) = 1; rw [ihn]; rfl
        rw [CRing.natCast, CRing.natCast, hadd, ihk, h1]
    have hmc_neg : ∀ (n : Nat) (x : R), mvConst n (-x) = -(mvConst n x) := by
      intro n; induction n with | zero => intro _; rfl | succ n' ihn =>
        intro x; show FPS.const (mvConst n' (-x)) = -(FPS.const (mvConst n' x))
        rw [ihn]
        apply FPS.ext; intro r
        change (if r = 0 then -(mvConst n' x) else 0) = -(if r = 0 then mvConst n' x else 0)
        by_cases hr : r = 0 <;> simp [hr]
    intro n z
    cases z with
    | ofNat k => exact hmc_nat n k
    | negSucc k => exact (hmc_neg n _).trans (congrArg Neg.neg (hmc_nat n (k + 1)))
  induction p with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | addOut ts =>
      simp only [Pass3Prog.scaleOut, List.map, Pass3Instr.scaleOut, liftPass3ToMvFPS]
      congr 1
      congr 1
      simp only [List.map_map]
      apply congrArg (fun f => List.map f ts)
      funext ⟨a, d, c⟩
      simp [Function.comp, hmc_mul, hmc_int]
    | addWorkV c d =>
      simp only [Pass3Prog.scaleOut, List.map, Pass3Instr.scaleOut, liftPass3ToMvFPS, hmc_int]
      exact congrArg (List.cons _) ih
    | addInputU α =>
      simp only [Pass3Prog.scaleOut, List.map, Pass3Instr.scaleOut, liftPass3ToMvFPS, hmc_int]
      exact congrArg (List.cons _) ih

/-- Local `mvCoeff` lemmas proving exact injectivity of `linForm` and `sym2Poly` over ANY `CRing R`. -/
private theorem mvCoeff_zero_local {R : Type u} [CRing R] :
    ∀ {b : Nat} (α : Fin b → Nat), mvCoeff α (0 : MvFPS b R) = 0
  | 0, _ => rfl
  | b + 1, α => mvCoeff_zero_local (b := b) (fun j => α j.succ)

private theorem mvCoeff_one_local {R : Type u} [CRing R] :
    ∀ {b : Nat} (α : Fin b → Nat),
      mvCoeff α (1 : MvFPS b R) = if (∀ i : Fin b, α i = 0) then 1 else 0
  | 0, _ => by simp [mvCoeff]; rfl
  | b + 1, α => by
    change mvCoeff (fun j => α j.succ) ((1 : FPS (MvFPS b R)).coeff (α ⟨0, Nat.zero_lt_succ b⟩)) = _
    cases h0 : α ⟨0, Nat.zero_lt_succ b⟩ with
    | zero =>
      have h1 : (1 : FPS (MvFPS b R)).coeff 0 = (1 : MvFPS b R) := rfl
      rw [h1, mvCoeff_one_local (b := b)]
      by_cases hall : ∀ j : Fin b, α j.succ = 0
      · have hall' : ∀ i : Fin (b + 1), α i = 0 := by
          intro ⟨v, hv⟩; cases v with | zero => exact h0 | succ k => exact hall ⟨k, by omega⟩
        simp [hall, hall']
      · have hall' : ¬ ∀ i : Fin (b + 1), α i = 0 := fun h => hall (fun j => h j.succ)
        simp [hall, hall']
    | succ k =>
      have h0c : (1 : FPS (MvFPS b R)).coeff (k + 1) = (0 : MvFPS b R) := rfl
      have hall' : ¬ ∀ i : Fin (b + 1), α i = 0 := fun h => by have := h ⟨0, Nat.zero_lt_succ b⟩; omega
      rw [h0c, mvCoeff_zero_local]; simp [hall']

private theorem mvCoeff_const_mul_local {R : Type u} [CRing R] :
    ∀ {b : Nat} (α : Fin b → Nat) (c : R) (f : MvFPS b R),
      mvCoeff α (mvConst b c * f) = c * mvCoeff α f
  | 0, _, _, _ => rfl
  | b + 1, α, c, f => by
    let f' : FPS (MvFPS b R) := f
    change mvCoeff (fun j => α j.succ) ((FPS.const (mvConst b c) * f').coeff (α ⟨0, Nat.zero_lt_succ b⟩)) = _
    rw [FPS.const_mul_coeff, mvCoeff_const_mul_local (b := b)]; rfl

private theorem mvCoeff_mul_var_local {R : Type u} [CRing R] :
    ∀ {b : Nat} (α : Fin b → Nat) (i : Fin b) (f : MvFPS b R),
      mvCoeff α (f * mvVar i) =
        if α i = 0 then 0 else mvCoeff (fun j => if j = i then α j - 1 else α j) f
  | 0, _, i, _ => Fin.elim0 i
  | b + 1, α, ⟨0, _⟩, f => by
    let f' : FPS (MvFPS b R) := f
    change mvCoeff (fun j => α j.succ) ((f' * FPS.var).coeff (α ⟨0, Nat.zero_lt_succ b⟩)) = _
    cases h0 : α ⟨0, Nat.zero_lt_succ b⟩ with
    | zero =>
      have hcz : (f' * FPS.var).coeff 0 = (0 : MvFPS b R) := by
        show sumR 1 (fun k => f'.coeff k * FPS.var.coeff (0 - k)) = 0
        simp [sumR, FPS.var]
      rw [hcz, mvCoeff_zero_local]; simp
    | succ k =>
      have hcs : (f' * FPS.var).coeff (k + 1) = f'.coeff k := by
        show sumR (k + 2) (fun j => f'.coeff j * FPS.var.coeff (k + 1 - j)) = f'.coeff k
        have hfun : ∀ j < k + 2, f'.coeff j * FPS.var.coeff (k + 1 - j) = if j = k then f'.coeff k else 0 := by
          intro j hj
          by_cases hjk : j = k
          · subst hjk
            have hs : j + 1 - j = 1 := by omega
            simp [FPS.var, hs]
          · have hs : k + 1 - j ≠ 1 := by omega
            simp [FPS.var, hjk, hs]
        rw [sumR_congr hfun]; exact sumR_single (by omega) (f'.coeff k)
      rw [hcs]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hfn : (fun j : Fin b => α j.succ) =
          (fun j : Fin b => if j.succ = ⟨0, Nat.zero_lt_succ b⟩ then α j.succ - 1 else α j.succ) := by
        funext j; simp [Fin.succ_ne_zero]
      conv => rhs; unfold mvCoeff
      dsimp only; simp only [↓reduceIte]
      have hk0 : k = α ⟨0, Nat.zero_lt_succ b⟩ - 1 := by omega
      rw [← hfn, ← hk0]
  | b + 1, α, ⟨i' + 1, hi⟩, f => by
    let f' : FPS (MvFPS b R) := f
    change mvCoeff (fun j => α j.succ)
      ((f' * FPS.const (mvVar (b := b) ⟨i', by omega⟩)).coeff (α ⟨0, Nat.zero_lt_succ b⟩)) = _
    have hconst : ∀ (n : Nat) (g : FPS (MvFPS b R)) (c : MvFPS b R),
        (g * FPS.const c).coeff n = g.coeff n * c := by
      intro n g c
      show sumR (n + 1) (fun j => g.coeff j * (FPS.const c).coeff (n - j)) = g.coeff n * c
      have hfun : ∀ j < n + 1, g.coeff j * (FPS.const c).coeff (n - j) = if j = n then g.coeff n * c else 0 := by
        intro j hj
        by_cases hjn : j = n
        · subst hjn; simp [FPS.const]
        · have hs : n - j ≠ 0 := by omega
          simp [FPS.const, hjn, hs]
      rw [sumR_congr hfun]; exact sumR_single (Nat.lt_succ_self n) (g.coeff n * c)
    rw [hconst, mvCoeff_mul_var_local (b := b) (fun j => α j.succ) ⟨i', by omega⟩ (f'.coeff _)]
    have hidx : α (⟨i', by omega⟩ : Fin b).succ = α ⟨i' + 1, hi⟩ := rfl
    rw [hidx]
    by_cases h0 : α ⟨i' + 1, hi⟩ = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have h0ne : (⟨0, Nat.zero_lt_succ b⟩ : Fin (b + 1)) ≠ ⟨i' + 1, hi⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      conv => rhs; unfold mvCoeff
      dsimp only; simp only [h0ne, ↓reduceIte]
      have hfn : (fun j : Fin b => if j = ⟨i', by omega⟩ then α j.succ - 1 else α j.succ) =
          (fun j : Fin b => if j.succ = ⟨i' + 1, hi⟩ then α j.succ - 1 else α j.succ) := by
        funext j
        by_cases hj : j = ⟨i', by omega⟩
        · subst hj; simp
        · have hjs : j.succ ≠ ⟨i' + 1, hi⟩ := fun heq => hj (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
          simp [hj, hjs]
      rw [hfn]

private theorem mvCoeff_listSum_local {α : Type _} {b : Nat} {R : Type u} [CRing R]
    (β : Fin b → Nat) (g : α → MvFPS b R) (xs : List α) :
    mvCoeff β (listSumM (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R)) g xs) =
      listSumM (M := R) (inst := NCRing.ofCRing R) (fun x => mvCoeff β (g x)) xs := by
  induction xs with
  | nil => exact mvCoeff_zero_local β
  | cons x rest ih =>
    change mvCoeff β (g x + listSumM (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R)) g rest) = _
    rw [mvCoeff_add, ih]; rfl

/-- Exact coordinate extraction: `mvCoeff (unitProf i) (linForm a) = a i`, hence `linForm` is injective! -/
theorem linForm_injective {b : Nat} {R : Type u} [CRing R] {a1 a2 : Fin b → R}
    (h : linForm a1 = linForm a2) : a1 = a2 := by
  have hextract : ∀ (a : Fin b → R) (i : Fin b),
      mvCoeff (fun k => if k = i then 1 else 0) (linForm a) = a i := by
    intro a i
    unfold linForm
    rw [mvCoeff_listSum_local]
    have hsingle : ∀ (xs : List (Fin b)),
        xs.Nodup →
        listSumM (M := R) (inst := NCRing.ofCRing R)
          (fun j => mvCoeff (fun k => if k = i then 1 else 0) (mvConst b (a j) * mvVar j)) xs =
        if i ∈ xs then a i else 0 := by
      intro xs hnd
      induction xs with
      | nil => simp [listSumM]
      | cons x rest ih =>
        rcases List.nodup_cons.mp hnd with ⟨hxnot, hnd_rest⟩
        simp only [listSumM, ih hnd_rest, List.mem_cons]
        have hterm : mvCoeff (fun k => if k = i then 1 else 0) (mvConst b (a x) * mvVar x) =
            if x = i then a i else 0 := by
          rw [mvCoeff_const_mul_local]
          have hv : mvVar (R := R) x = 1 * mvVar x := (CRing.one_mul _).symm
          rw [hv, mvCoeff_mul_var_local]
          by_cases hxi : x = i
          · subst hxi
            simp only [↓reduceIte, Nat.one_ne_zero]
            rw [mvCoeff_one_local]
            have hall : ∀ k : Fin b, (if k = x then (if k = x then 1 else 0) - 1 else if k = x then 1 else 0) = 0 := by
              intro k; by_cases hk : k = x <;> simp [hk]
            simp [hall]
          · simp [hxi]
        rw [hterm]
        by_cases hxi : x = i
        · subst hxi; simp [hxnot]
        · have hix : i ≠ x := Ne.symm hxi
          simp [hxi, hix, CRing.zero_add]
    have hres := hsingle (List.finRange b) (List.nodup_finRange b)
    simpa [List.mem_finRange] using hres
  funext i
  rw [← hextract a1 i, ← hextract a2 i, h]

/-- Exact coordinate extraction: `mvCoeff (pairProf i j) (sym2Poly v) = v i j hle`, hence `sym2Poly` is injective! -/
theorem sym2Poly_injective {b : Nat} {R : Type u} [CRing R] {v1 v2 : Sym2Vec R b}
    (h : sym2Poly v1 = sym2Poly v2) : v1 = v2 := by
  have hextract : ∀ (v : Sym2Vec R b) (i j : Fin b) (hle : i.val ≤ j.val),
      mvCoeff (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)) (sym2Poly v) = v i j hle := by
    intro v i j hle
    let prof : Fin b → Nat := fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)
    unfold sym2Poly
    rw [mvCoeff_listSum_local]
    have hterm : ∀ (p : { p : Fin b × Fin b // p.1.val ≤ p.2.val }),
        mvCoeff prof (mvConst b (v p.val.1 p.val.2 p.property) * (mvVar p.val.1 * mvVar p.val.2)) =
        if p.val.1 = i ∧ p.val.2 = j then v i j hle else 0 := by
      rintro ⟨⟨i', j'⟩, hle'⟩
      rw [mvCoeff_const_mul_local, mvCoeff_mul_var_local]
      have h1 : mvVar (R := R) i' = 1 * mvVar i' := (CRing.one_mul _).symm
      by_cases hjp : prof j' = 0
      · have hne : ¬ (i' = i ∧ j' = j) := by
          rintro ⟨_, rfl⟩
          simp [prof] at hjp
        simp [hjp, hne]
      · simp only [hjp, ↓reduceIte]
        rw [h1, mvCoeff_mul_var_local]
        let prof1 : Fin b → Nat := fun k => if k = j' then prof k - 1 else prof k
        by_cases hip : prof1 i' = 0
        · have hne : ¬ (i' = i ∧ j' = j) := by
            rintro ⟨hi', hj'⟩
            subst hi'; subst hj'
            by_cases hij : i' = j'
            · subst hij; simp [prof1, prof] at hip
            · simp [prof1, prof, hij] at hip
          have hip' : (if i' = j' then prof i' - 1 else prof i') = 0 := hip
          simp [hip', hne]
        · have hip' : (if i' = j' then prof i' - 1 else prof i') ≠ 0 := hip
          simp only [hip', ↓reduceIte]
          rw [mvCoeff_one_local]
          by_cases hmatch : i' = i ∧ j' = j
          · rcases hmatch with ⟨hi', hj'⟩
            subst hi'; subst hj'
            have hall : ∀ k : Fin b,
                (if k = i' then (if k = j' then prof k - 1 else prof k) - 1
                 else if k = j' then prof k - 1 else prof k) = 0 := by
              intro k
              by_cases hk1 : k = i'
              · by_cases hij : i' = j' <;> simp [prof, hk1, hij]
              · by_cases hk2 : k = j'
                · have hji : j' ≠ i' := fun h => hk1 (hk2.trans h)
                  simp [prof, hk2, hji]
                · simp [prof, hk1, hk2]
            simp [hall]
          · have hnotall : ¬ ∀ k : Fin b,
                (if k = i' then (if k = j' then prof k - 1 else prof k) - 1
                 else if k = j' then prof k - 1 else prof k) = 0 := by
              intro hall
              have hi_mem : i = i' ∨ i = j' := Classical.byContradiction fun hnot => by
                have h1 : i ≠ i' := fun h => hnot (Or.inl h)
                have h2 : i ≠ j' := fun h => hnot (Or.inr h)
                have h0 := hall i
                simp [prof, h1, h2] at h0
              have hj_mem : j = i' ∨ j = j' := Classical.byContradiction fun hnot => by
                have h1 : j ≠ i' := fun h => hnot (Or.inl h)
                have h2 : j ≠ j' := fun h => hnot (Or.inr h)
                have h0 := hall j
                simp [prof, h1, h2] at h0
              rcases hi_mem with hi_eq | hi_eq <;> rcases hj_mem with hj_eq | hj_eq
              · -- `i = i'`, `j = i'`, so `prof i' = 2`!
                have h0 := hall i'
                by_cases hij' : i' = j'
                · exact hmatch ⟨hi_eq.symm, hij'.symm.trans hj_eq.symm⟩
                · simp [prof, hi_eq, hj_eq, hij'] at h0
              · exact hmatch ⟨hi_eq.symm, hj_eq.symm⟩
              · -- `i = j'`, `j = i'`: since `i.val ≤ j.val` and `i'.val ≤ j'.val`, `i = j`!
                have hval : i.val = j.val := by
                  have h1 : i'.val ≤ j'.val := hle'
                  rw [← hi_eq, ← hj_eq] at h1
                  omega
                have hij : i = j := Fin.ext hval
                exact hmatch ⟨hj_eq.symm.trans hij.symm, hi_eq.symm.trans hij⟩
              · -- `i = j'`, `j = j'`, so `prof j' = 2`!
                have h0 := hall j'
                by_cases hij' : j' = i'
                · exact hmatch ⟨hij'.symm.trans hi_eq.symm, hj_eq.symm⟩
                · simp [prof, hi_eq, hj_eq, hij'] at h0
            simp [hnotall, hmatch]
    -- Sum over `upperPairs b`: each `(i, j)` with `i ≤ j` occurs EXACTLY ONCE!
    let P_target : { p : Fin b × Fin b // p.1.val ≤ p.2.val } := ⟨(i, j), hle⟩
    letI : NCRing R := NCRing.ofCRing R
    have hcongr : ∀ {α : Type _} (f g : α → R) (xs : List α), (∀ x ∈ xs, f x = g x) →
        listSumM f xs = listSumM g xs := by
      intro α f g xs hfg
      induction xs with
      | nil => rfl
      | cons x tl ih => rw [listSumM, listSumM, hfg x (by simp), ih (fun y hy => hfg y (by simp [hy]))]
    rw [hcongr _ (fun p => if p = P_target then v i j hle else 0) (upperPairs b) (fun p _ => by
      rw [hterm p]
      by_cases hp : p = P_target
      · subst hp; simp [P_target]
      · have hne : ¬ (p.val.1 = i ∧ p.val.2 = j) := by
          rintro ⟨h1, h2⟩
          apply hp; apply Subtype.ext; exact Prod.ext h1 h2
        simp [hp, hne])]
    have hmem : P_target ∈ upperPairs b := by
      unfold upperPairs
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_finRange i, ?_⟩
      rw [List.mem_filterMap]
      refine ⟨j, List.mem_finRange j, ?_⟩
      simp [hle, P_target]
    have hnodup : (upperPairs b).Nodup := by
      have hfm_nd : ∀ (a : Fin b) (xs : List (Fin b)), xs.Nodup →
          (xs.filterMap fun c => if h : a.val ≤ c.val then some (⟨(a, c), h⟩ : { p : Fin b × Fin b // p.1.val ≤ p.2.val }) else none).Nodup := by
        intro a xs hxs
        induction xs with
        | nil => exact List.nodup_nil
        | cons c tl ih =>
          rcases List.nodup_cons.mp hxs with ⟨hcnot, htl⟩
          simp only [List.filterMap_cons]
          by_cases hle' : a.val ≤ c.val
          · simp only [hle', ↓reduceDIte]
            rw [List.nodup_cons]
            refine ⟨?_, ih htl⟩
            intro hm
            rw [List.mem_filterMap] at hm
            rcases hm with ⟨c', hc'm, heq⟩
            split at heq
            · simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at heq
              exact hcnot (heq.2 ▸ hc'm)
            · cases heq
          · simp only [hle', ↓reduceDIte]; exact ih htl
      have hflat_nd : ∀ (xs : List (Fin b)), xs.Nodup →
          (xs.flatMap fun a =>
            (List.finRange b).filterMap fun c =>
              if h : a.val ≤ c.val then some (⟨(a, c), h⟩ : { p : Fin b × Fin b // p.1.val ≤ p.2.val }) else none).Nodup := by
        intro xs hxs
        induction xs with
        | nil => exact List.nodup_nil
        | cons a tl ih =>
          rcases List.nodup_cons.mp hxs with ⟨hanot, htl⟩
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨hfm_nd a (List.finRange b) (List.nodup_finRange b), ih htl, ?_⟩
          intro p1 hp1 p2 hp2 heq_p
          subst heq_p
          rw [List.mem_filterMap] at hp1
          rcases hp1 with ⟨c1, _, he1⟩
          rw [List.mem_flatMap] at hp2
          rcases hp2 with ⟨a2, ha2, hp2'⟩
          rw [List.mem_filterMap] at hp2'
          rcases hp2' with ⟨c2, _, he2⟩
          split at he1
          · split at he2
            · simp only [Option.some.injEq] at he1 he2
              have hp1' : p1.val.1 = a := congrArg (fun q => q.val.1) he1.symm
              have hp2'' : p1.val.1 = a2 := congrArg (fun q => q.val.1) he2.symm
              exact hanot ((hp1'.symm.trans hp2'') ▸ ha2)
            · cases he2
          · cases he1
      exact hflat_nd (List.finRange b) (List.nodup_finRange b)
    have hsum_one : ∀ {α : Type _} [DecidableEq α] (xs : List α) (x0 : α) (val : R),
        xs.Nodup →
        listSumM (fun x => if x = x0 then val else 0) xs =
        if x0 ∈ xs then val else 0 := by
      intro α _ xs x0 val hnd
      induction xs with
      | nil => simp [listSumM]
      | cons x tl ih =>
        rcases List.nodup_cons.mp hnd with ⟨hxnot, htl⟩
        simp only [listSumM, ih htl, List.mem_cons]
        by_cases hx : x = x0
        · subst hx; simp [hxnot]
        · have hne : x0 ≠ x := Ne.symm hx
          simp [hx, hne, CRing.zero_add]
    have hres := hsum_one (upperPairs b) P_target (v i j hle) hnodup
    simpa [hmem] using hres
  funext i j hle
  rw [← hextract v1 i j hle, ← hextract v2 i j hle, h]

/-- Exact polynomial simulation invariant connecting concrete `(W, U, V)` execution with `Pass3Prog.exec` on `MvFPS (m * m) R`! -/
private theorem liftQuadProg_sim {m : Nat} (hm : 0 < m) {R : Type u} [CRing R]
    (invFact13 : R) (A : Mat m R) :
    ∀ (p : List (Pass3InstrR R)), isQuadShear p →
      ∀ (W U : Mat m R) (V : Sym2Vec R (m * m)) (oPoly : MvFPS (m * m) R),
        let resM := MatWork3Prog.exec hm A (liftQuadProg (m := m) invFact13 p) (W, U, V)
        let resP := Pass3Prog.exec (linForm (matCoords m hm A)) (liftPass3ToMvFPS (m * m) p)
          (oPoly, linForm (matCoords m hm U), sym2Poly V)
        resM.1 + symLift 13 invFact13 (matBasisElem m hm) oPoly =
          W + symLift 13 invFact13 (matBasisElem m hm) resP.1 ∧
        linForm (matCoords m hm resM.2.1) = resP.2.1 ∧
        sym2Poly resM.2.2 = resP.2.2 := by
  intro p
  induction p with
  | nil =>
    intro _ W U V oPoly
    exact ⟨rfl, rfl, rfl⟩
  | cons i rest ih =>
    intro hq W U V oPoly
    cases i with
    | addOut terms =>
      let E := evalBivar (linForm (matCoords m hm U)) (sym2Poly V)
        (terms.map fun (a, d, c) => (a, d, mvConst (m * m) c))
      have hrec := ih hq (W + symLift 13 invFact13 (matBasisElem m hm) E) U V (oPoly + E)
      change
        (MatWork3Prog.exec hm A (liftQuadProg (m := m) invFact13 rest)
          (W + symLift 13 invFact13 (matBasisElem m hm) E, U, V)).1 +
        symLift 13 invFact13 (matBasisElem m hm) oPoly =
        W + symLift 13 invFact13 (matBasisElem m hm)
          (Pass3Prog.exec (linForm (matCoords m hm A)) (liftPass3ToMvFPS (m * m) rest)
            (oPoly + E, linForm (matCoords m hm U), sym2Poly V)).1 ∧
        linForm (matCoords m hm (MatWork3Prog.exec hm A (liftQuadProg (m := m) invFact13 rest)
          (W + symLift 13 invFact13 (matBasisElem m hm) E, U, V)).2.1) =
          (Pass3Prog.exec (linForm (matCoords m hm A)) (liftPass3ToMvFPS (m * m) rest)
            (oPoly + E, linForm (matCoords m hm U), sym2Poly V)).2.1 ∧
        sym2Poly (MatWork3Prog.exec hm A (liftQuadProg (m := m) invFact13 rest)
          (W + symLift 13 invFact13 (matBasisElem m hm) E, U, V)).2.2 =
          (Pass3Prog.exec (linForm (matCoords m hm A)) (liftPass3ToMvFPS (m * m) rest)
            (oPoly + E, linForm (matCoords m hm U), sym2Poly V)).2.2
      refine ⟨?_, hrec.2.1, hrec.2.2⟩
      have h1 := hrec.1
      rw [symLift_add] at h1
      let sR : Mat m R := (MatWork3Prog.exec hm A (liftQuadProg (m := m) invFact13 rest)
        (W + symLift 13 invFact13 (matBasisElem m hm (R := R)) E, U, V)).1
      let sO : Mat m R := symLift 13 invFact13 (matBasisElem m hm (R := R)) oPoly
      let sE : Mat m R := symLift 13 invFact13 (matBasisElem m hm (R := R)) E
      let sP : Mat m R := symLift 13 invFact13 (matBasisElem m hm (R := R))
        (Pass3Prog.exec (linForm (matCoords m hm A)) (liftPass3ToMvFPS (m * m) rest)
          (oPoly + E, linForm (matCoords m hm U), sym2Poly V)).1
      have h1' : sR + (sO + sE) = W + sE + sP := h1
      have hL : sR + sO + sE = W + sP + sE := by
        rw [NCRing.add_assoc sR sO sE, h1', NCRing.add_assoc W sE sP, NCRing.add_comm sE sP,
            ← NCRing.add_assoc W sP sE]
      have hcancel := congrArg (· + -sE) hL
      rw [NCRing.add_assoc (sR + sO) sE (-sE), NCRing.add_assoc (W + sP) sE (-sE),
          NCRing.add_neg, NCRing.add_zero, NCRing.add_zero] at hcancel
      exact hcancel
    | addWorkV c d =>
      rcases hq with ⟨rfl, hrest⟩
      have hv : sym2Poly (sym2Add V (sym2Smul c (sym2Sq (matCoords m hm U)))) =
          sym2Poly V + mvConst (m * m) c * CRing.pow (linForm (matCoords m hm U)) 2 := by
        rw [sym2Poly_add, sym2Poly_smul, sym2Poly_sq]
      simpa only [liftQuadProg, List.map, liftQuadInstr, liftPass3ToMvFPS,
                  MatWork3Prog.exec, MatWork3Instr.exec, Pass3Prog.exec, Pass3InstrR.exec, hv] using
        ih hrest W U (sym2Add V (sym2Smul c (sym2Sq (matCoords m hm U)))) oPoly
    | addInputU c =>
      have hu : linForm (matCoords m hm (U + matSmul c A)) =
          linForm (matCoords m hm U) + mvConst (m * m) c * linForm (matCoords m hm A) := by
        have hco : matCoords m hm (U + matSmul c A) = fun i => matCoords m hm U i + c * matCoords m hm A i := rfl
        rw [hco, linForm_add, linForm_smul]
      simpa only [liftQuadProg, List.map, liftQuadInstr, liftPass3ToMvFPS,
                  MatWork3Prog.exec, MatWork3Instr.exec, Pass3Prog.exec, Pass3InstrR.exec, hu] using
        ih hq W (U + matSmul c A) V oPoly

/-- Concrete 8-call `A^13` quadratic-shear matrix block `matPow13Block` cleanly computing
`W ← W + c • A^13` for EVERY arbitrary non-commuting `(W, U, V)`! -/
def matPow13Block {m : Nat} {R : Type u} [CRing R] (invD8 invFact13 c : R) :
    List (MatWork3Instr m R) :=
  liftQuadProg invFact13 (Pass3Prog.scaleOut (c * invD8) prog3r_8call_x13_trotter)

theorem matPow13Block_accesses {m : Nat} {R : Type u} [CRing R] (invD8 invFact13 c : R) :
    MatWork3Prog.accesses (matPow13Block (m := m) invD8 invFact13 c) = 8 := by
  unfold matPow13Block
  rw [liftQuadProg_accesses, Pass3Prog.scaleOut_accesses]
  exact prog3r_8call_x13_trotter_accesses

private theorem symLift_zero {b : Nat} {R M : Type u} [CRing R] [RAlg R M]
    (N : Nat) (invFactN : R) (e : Fin b → M) :
    symLift N invFactN e (0 : MvFPS b R) = 0 := by
  have h0 := symLift_add N invFactN e (0 : MvFPS b R) 0
  rw [CRing.add_zero] at h0
  have hc := congrArg (· + -(symLift N invFactN e (0 : MvFPS b R))) h0.symm
  rw [NCRing.add_assoc, NCRing.add_neg, NCRing.add_zero] at hc
  exact hc

private theorem symLift_smul {b : Nat} {R M : Type u} [CRing R] [RAlg R M]
    (N : Nat) (invFactN : R) (e : Fin b → M) (c : R) (f : MvFPS b R) :
    symLift N invFactN e (mvConst b c * f) = RAlg.smul c (symLift N invFactN e f) := by
  unfold symLift
  rw [← RAlg.smul_mul_assoc, CRing.mul_comm c invFactN, RAlg.smul_mul_assoc]
  congr 1
  have hsm : ∀ (g : List (Fin b) → M) (xs : List (List (Fin b))),
      listSumM (fun w => RAlg.smul c (g w)) xs = RAlg.smul c (listSumM g xs) := by
    intro g xs; induction xs with
    | nil => simp [listSumM, RAlg.smul_zero]
    | cons x tl ih => simp [listSumM, ih, RAlg.smul_add]
  rw [← hsm]
  have hcongr : ∀ (f1 f2 : List (Fin b) → M) (xs : List (List (Fin b))),
      (∀ w ∈ xs, f1 w = f2 w) → listSumM f1 xs = listSumM f2 xs := by
    intro f1 f2 xs h; induction xs with
    | nil => rfl
    | cons x tl ih => rw [listSumM, listSumM, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
  refine hcongr _ _ _ (fun w _ => ?_)
  rw [mvCoeff_const_mul_local, ← RAlg.smul_mul_assoc, ← CRing.mul_assoc, CRing.mul_comm _ c, CRing.mul_assoc]

theorem matPow13Block_clean {m : Nat} (hm : 0 < m) {R : Type u} [CRing R]
    (invD8 invFact13 : R)
    (hD8 : invD8 * CRing.intCast 17705420793446400000000 = 1)
    (hF13 : invFact13 * CRing.natCast (fact 13) = 1)
    (A : Mat m R) (c : R) (W U : Mat m R) (V : Sym2Vec R (m * m)) :
    MatWork3Prog.exec hm A (matPow13Block invD8 invFact13 c) (W, U, V) =
      (W + matSmul c (NCRing.pow A 13), U, V) := by
  let b := m * m
  have hq : isQuadShear (Pass3Prog.scaleOut (c * invD8) prog3r_8call_x13_trotter) :=
    isQuadShear_scaleOut (c * invD8) prog3r_8call_x13_trotter prog3r_8call_x13_trotter_isQuad
  have hsim := liftQuadProg_sim hm invFact13 A (Pass3Prog.scaleOut (c * invD8) prog3r_8call_x13_trotter) hq W U V 0
  rw [liftPass3ToMvFPS_scaleOut b (c * invD8) prog3r_8call_x13_trotter] at hsim
  -- Evaluate `Pass3Prog.exec` using `T7a` (`three_reg_trotter_quad_family`)!
  have hmc_mul : ∀ (n : Nat) (x y : R), mvConst n (x * y) = mvConst n x * mvConst n y := by
    intro n; induction n with | zero => intro _ _; rfl | succ n' ih =>
      intro x y; show FPS.const (mvConst n' (x * y)) = FPS.const (mvConst n' x) * FPS.const (mvConst n' y)
      rw [ih x y, FPS.const_mul]
  have hmc_int : ∀ (n : Nat) (z : Int), mvConst n (CRing.intCast z : R) = (CRing.intCast z : MvFPS n R) := by
    have hmc_nat : ∀ (n k : Nat), mvConst n (CRing.natCast k : R) = (CRing.natCast k : MvFPS n R) := by
      intro n k; induction k with
      | zero =>
        simp only [CRing.natCast_zero]
        induction n with | zero => rfl | succ n' ihn => show FPS.const (mvConst n' 0) = 0; rw [ihn]; exact FPS.const_zero
      | succ k' ihk =>
        have hadd : ∀ (n : Nat) (x y : R), mvConst n (x + y) = mvConst n x + mvConst n y := by
          intro n; induction n with | zero => intro _ _; rfl | succ n' ihn =>
            intro x y; show FPS.const (mvConst n' (x + y)) = FPS.const (mvConst n' x) + FPS.const (mvConst n' y)
            rw [ihn x y, FPS.const_add]
        have h1 : ∀ n : Nat, mvConst n (1 : R) = (1 : MvFPS n R) := by
          intro n; induction n with | zero => rfl | succ n' ihn => show FPS.const (mvConst n' 1) = 1; rw [ihn]; rfl
        rw [CRing.natCast, CRing.natCast, hadd, ihk, h1]
    have hmc_neg : ∀ (n : Nat) (x : R), mvConst n (-x) = -(mvConst n x) := by
      intro n; induction n with | zero => intro _; rfl | succ n' ihn =>
        intro x; show FPS.const (mvConst n' (-x)) = -(FPS.const (mvConst n' x))
        rw [ihn]; apply FPS.ext; intro r
        change (if r = 0 then -(mvConst n' x) else 0) = -(if r = 0 then mvConst n' x else 0)
        by_cases hr : r = 0 <;> simp [hr]
    intro n z; cases z with
    | ofNat k => exact hmc_nat n k
    | negSucc k => exact (hmc_neg n _).trans (congrArg Neg.neg (hmc_nat n (k + 1)))
  have hmc_one : ∀ n : Nat, mvConst n (1 : R) = (1 : MvFPS n R) := by
    intro n; induction n with | zero => rfl | succ n' ihn => show FPS.const (mvConst n' 1) = 1; rw [ihn]; rfl
  have hD8' : mvConst b invD8 * (CRing.intCast 17705420793446400000000 : MvFPS b R) = 1 := by
    rw [← hmc_int, ← hmc_mul, hD8, hmc_one]
  have hrun1 := ((three_reg_trotter_quad_family (R := MvFPS b R)).2.1 (mvConst b invD8) hD8').2
    (linForm (matCoords m hm A)) 0 (linForm (matCoords m hm U)) (sym2Poly V)
  -- Scale from `invD8` to `c * invD8` via `Pass3Prog.exec_scaleOut`!
  have hscale := Pass3Prog.exec_scaleOut (R := MvFPS b R) (mvConst b (c * invD8))
    (linForm (matCoords m hm A)) 0 0 (linForm (matCoords m hm U)) (sym2Poly V) prog3r_8call_x13_trotter
  have hscale1 := Pass3Prog.exec_scaleOut (R := MvFPS b R) (mvConst b invD8)
    (linForm (matCoords m hm A)) 0 0 (linForm (matCoords m hm U)) (sym2Poly V) prog3r_8call_x13_trotter
  -- Directly compute `exec (scaleOut (mvConst (c * invD8)))` from `hrun1`:
  -- Wait: `exec (scaleOut 1)` has Δ = D_8 * x^13, so `exec (scaleOut (c * invD8))` has Δ = c * x^13!
  have hrunC :
      Pass3Prog.exec (linForm (matCoords m hm A))
        (Pass3Prog.scaleOut (R := MvFPS b R) (mvConst b (c * invD8)) prog3r_8call_x13_trotter)
        (0, linForm (matCoords m hm U), sym2Poly V) =
      (mvConst b c * CRing.pow (linForm (matCoords m hm A)) 13, linForm (matCoords m hm U), sym2Poly V) := by
    -- Get Δ from `exec3Poly_certifies` via `hrun1`:
    -- Wait: `(Pass3Prog.exec x (scaleOut 1 p) (0, u, v)).1 = D_8 * x^13` directly from `hD8`?
    -- Actually `exec_scaleOut` with `s = invD8` and `s = c * invD8` connects BOTH to `scaleOut 1`!
    -- Even better: `c * invD8 * D_8 = c`, and `scaleOut 1` produces `D_8 * x^13` by `prog3r_8call_x13_trotter_cert`!
    -- Or simply apply `Pass3Prog.exec_scaleOut` to `s = mvConst b invD8` and `s = mvConst b (c * invD8)`:
    let res1 := Pass3Prog.exec (linForm (matCoords m hm A))
      (Pass3Prog.scaleOut (R := MvFPS b R) (1 : MvFPS b R) prog3r_8call_x13_trotter)
      (0, linForm (matCoords m hm U), sym2Poly V)
    have hΔ1 : res1.1 = 0 + res1.1 := (CRing.zero_add _).symm
    have h1_eq := hscale1.2 res1.1 hΔ1
    have hC_eq := hscale.2 res1.1 hΔ1
    have hres1_snd : res1.2 = (linForm (matCoords m hm U), sym2Poly V) := by
      have h := hscale1.1
      rw [hrun1] at h
      exact h.symm
    have hrun1_fst : (Pass3Prog.exec (linForm (matCoords m hm A))
        (Pass3Prog.scaleOut (R := MvFPS b R) (mvConst b invD8) prog3r_8call_x13_trotter)
        (0, linForm (matCoords m hm U), sym2Poly V)).1 = CRing.pow (linForm (matCoords m hm A)) 13 := by
      rw [hrun1, CRing.zero_add]
    rw [hrun1_fst, CRing.zero_add] at h1_eq
    have hmul_rhs : mvConst b (c * invD8) * res1.1 = mvConst b c * CRing.pow (linForm (matCoords m hm A)) 13 := by
      rw [hmc_mul, CRing.mul_assoc, ← h1_eq]
    rw [CRing.zero_add, hmul_rhs] at hC_eq
    exact Prod.ext hC_eq (hscale.1.trans hres1_snd)
  dsimp only at hsim
  dsimp only [b] at hrunC
  rw [hrunC] at hsim
  -- Extract `(W_final, U_final, V_final)` using `linForm_injective`, `sym2Poly_injective`, and `symLift_linForm_pow`!
  rcases hsim with ⟨hW, hU, hV⟩
  dsimp only at hW hU hV
  have hsym0 : symLift 13 invFact13 (matBasisElem m hm (R := R)) (0 : MvFPS (m * m) R) = 0 :=
    @symLift_zero (m * m) R (Mat m R) _ (instRAlgMat m R) 13 invFact13 (matBasisElem m hm (R := R))
  have hsym_smul :
      symLift 13 invFact13 (matBasisElem m hm (R := R)) (mvConst (m * m) c * CRing.pow (linForm (matCoords m hm A)) 13) =
      matSmul c (symLift 13 invFact13 (matBasisElem m hm (R := R)) (CRing.pow (linForm (matCoords m hm A)) 13)) :=
    @symLift_smul (m * m) R (Mat m R) _ (instRAlgMat m R) 13 invFact13 (matBasisElem m hm (R := R)) c
      (CRing.pow (linForm (matCoords m hm A)) 13)
  rw [hsym0, NCRing.add_zero, hsym_smul, symLift_linForm_pow 13 invFact13 hF13 (matCoords m hm A) (matBasisElem m hm (R := R)),
      linElemM_matCoords hm A] at hW
  have hU_eq : (MatWork3Prog.exec hm A (matPow13Block invD8 invFact13 c) (W, U, V)).2.1 = U := by
    have hco : matCoords m hm (MatWork3Prog.exec hm A (matPow13Block invD8 invFact13 c) (W, U, V)).2.1 = matCoords m hm U :=
      linForm_injective hU
    calc
      (MatWork3Prog.exec hm A (matPow13Block invD8 invFact13 c) (W, U, V)).2.1
          = linElemM (matCoords m hm (MatWork3Prog.exec hm A (matPow13Block invD8 invFact13 c) (W, U, V)).2.1)
              (matBasisElem m hm (R := R)) := (linElemM_matCoords hm _).symm
      _ = linElemM (matCoords m hm U) (matBasisElem m hm (R := R)) :=
            congrArg (fun f => linElemM f (matBasisElem m hm (R := R))) hco
      _ = U := linElemM_matCoords hm U
  have hV_eq : (MatWork3Prog.exec hm A (matPow13Block invD8 invFact13 c) (W, U, V)).2.2 = V :=
    sym2Poly_injective hV
  exact Prod.ext hW (Prod.ext hU_eq hV_eq)

/-! ## 5. Non-Commutative Digit Powering, Iterated Composition, and Passive 4-Slot Accumulation (`T13b`) -/

/-- Recursive `k`-fold composition `composePowMat k P Q` substituting `Q` `k` times into `P`. -/
def MatWork3Prog.composePow {m : Nat} {R : Type u} :
    Nat → List (MatWork3Instr m R) → (R → List (MatWork3Instr m R)) → List (MatWork3Instr m R)
  | 0, P, _ => P
  | k + 1, P, Q => MatWork3Prog.composePow k (MatWork3Prog.compose P Q) Q

theorem MatWork3Prog.composePow_accesses {m : Nat} {R : Type u}
    (k : Nat) (P : List (MatWork3Instr m R)) (Q : R → List (MatWork3Instr m R)) (tQ : Nat)
    (hQ : ∀ c, MatWork3Prog.accesses (Q c) = tQ) :
    MatWork3Prog.accesses (MatWork3Prog.composePow k P Q) = MatWork3Prog.accesses P * tQ ^ k := by
  induction k generalizing P with
  | zero => simp [MatWork3Prog.composePow]
  | succ k' ih =>
    rw [MatWork3Prog.composePow, ih (MatWork3Prog.compose P Q),
        MatWork3Prog.compose_accesses P Q tQ hQ, Nat.pow_succ, Nat.mul_assoc,
        Nat.mul_comm tQ (tQ ^ k')]

theorem MatWork3Prog.composePow_exec {m : Nat} (hm : 0 < m) {R : Type u} [CRing R] (δ : Nat)
    (k : Nat) (A : Mat m R) (P : List (MatWork3Instr m R)) (Q : R → List (MatWork3Instr m R))
    (hQ : ∀ (X : Mat m R) (c : R) (W U : Mat m R) (V : Sym2Vec R (m * m)),
      MatWork3Prog.exec hm X (Q c) (W, U, V) = (W + matSmul c (NCRing.pow X δ), U, V))
    (st : Mat m R × Mat m R × Sym2Vec R (m * m)) :
    MatWork3Prog.exec hm A (MatWork3Prog.composePow k P Q) st =
      MatWork3Prog.exec hm (NCRing.pow A (δ ^ k)) P st := by
  induction k generalizing P A st with
  | zero => simp [MatWork3Prog.composePow]
  | succ k' ih =>
    rw [MatWork3Prog.composePow, ih A (MatWork3Prog.compose P Q) st,
        MatWork3Prog.compose_exec hm (NCRing.pow A (δ ^ k')) (NCRing.pow (NCRing.pow A (δ ^ k')) δ) P Q (hQ _) st,
        ← NCRing.pow_mul, Nat.pow_succ]

/-- Explicit non-commutative 2-matrix-register forward-difference digit program computing `W ← W + Y^d`
in `≤ d + 1` input accesses for ANY non-commuting catalytic `(W, U, V)` (using `T13a`!)! -/
def signR_nc {R : Type u} [CRing R] (k : Nat) : R :=
  if k % 2 = 0 then 1 else -(1 : R)

def matDigitLoop {m : Nat} {R : Type u} [CRing R] (d : Nat) (invFactD : R) :
    Nat → List (MatWork3Instr m R)
  | 0 => [.addMatPow false d (invFactD * signR_nc d * CRing.natCast (choose d 0))]
  | j + 1 =>
    matDigitLoop d invFactD j ++
    [.addInput true 1,
     .addMatPow false d (invFactD * signR_nc (d - (j + 1)) * CRing.natCast (choose d (j + 1)))]

def matDigitPowProg {m : Nat} {R : Type u} [CRing R] (d : Nat) (invFactD : R) :
    List (MatWork3Instr m R) :=
  if d = 0 then
    [.addConst false 1]
  else
    matDigitLoop d invFactD d ++ [.addInput true (-(CRing.natCast d))]

theorem matDigitPowProg_accesses_le {m : Nat} {R : Type u} [CRing R] (d : Nat) (invFactD : R) :
    MatWork3Prog.accesses (matDigitPowProg (m := m) d invFactD) ≤ d + 1 := by
  unfold matDigitPowProg
  by_cases hd : d = 0
  · subst hd; simp [MatWork3Prog.accesses]
  · simp only [hd, ↓reduceIte, MatWork3Prog.accesses_append, MatWork3Prog.accesses]
    have hloop : ∀ j : Nat, MatWork3Prog.accesses (matDigitLoop (m := m) d invFactD j) = j := by
      intro j
      induction j with
      | zero => rfl
      | succ j' ih =>
        simp [matDigitLoop, MatWork3Prog.accesses_append, MatWork3Prog.accesses, ih]
    rw [hloop d]; omega

theorem matDigitPowProg_clean {m : Nat} (hm : 0 < m) {R : Type u} [CRing R]
    (d : Nat) (invFactD : R) (hinv : invFactD * CRing.natCast (fact d) = 1)
    (Y W U : Mat m R) (V : Sym2Vec R (m * m)) :
    MatWork3Prog.exec hm Y (matDigitPowProg d invFactD) (W, U, V) =
      (W + NCRing.pow Y d, U, V) := by
  unfold matDigitPowProg
  by_cases hd : d = 0
  · subst hd; simp [MatWork3Prog.exec, MatWork3Instr.exec, NCRing.pow]
  · simp only [hd, ↓reduceIte, MatWork3Prog.exec_append]
    have hloop : ∀ j : Nat,
        MatWork3Prog.exec hm Y (matDigitLoop d invFactD j) (W, U, V) =
          (W + matSmul invFactD (sumNC (j + 1) (fun r =>
            altSignM (d - r) * NCRing.natCast (choose d r) * NCRing.pow (U + NCRing.natCast r * Y) d)),
           U + NCRing.natCast j * Y, V) := by
      intro j
      induction j with
      | zero =>
        simp only [matDigitLoop, MatWork3Prog.exec, MatWork3Instr.exec, sumNC, NCRing.zero_add,
                   NCRing.natCast_zero, NCRing.zero_mul, NCRing.add_zero, Nat.sub_zero]
        congr 1; congr 1
        rw [matSmul_mul_assoc, matSmul_mul_assoc, matSmul_natCast_eq]
        congr 1
        rw [NCRing.mul_assoc]
        unfold signR_nc altSignM
        by_cases he : d % 2 = 0
        · simp [he, matSmul_one, NCRing.one_mul]
        · simp [he, matSmul_neg, matSmul_one, NCRing.neg_mul, NCRing.one_mul]
      | succ j' ih =>
        simp only [matDigitLoop, MatWork3Prog.exec_append, ih, MatWork3Prog.exec, MatWork3Instr.exec]
        have hu_step : U + NCRing.natCast j' * Y + matSmul (1 : R) Y = U + NCRing.natCast (j' + 1) * Y := by
          rw [matSmul_one, NCRing.natCast, NCRing.right_distrib, NCRing.one_mul, NCRing.add_assoc]
        rw [hu_step]
        congr 1
        rw [sumNC_succ (j' + 1), matSmul_add, NCRing.add_assoc]
        congr 1; congr 1
        rw [matSmul_mul_assoc, matSmul_mul_assoc, matSmul_natCast_eq]
        congr 1
        rw [NCRing.mul_assoc]
        unfold signR_nc altSignM
        by_cases he : (d - (j' + 1)) % 2 = 0
        · simp [he, matSmul_one, NCRing.one_mul]
        · simp [he, matSmul_neg, matSmul_one, NCRing.neg_mul, NCRing.one_mul]
    rw [hloop d]
    simp only [MatWork3Prog.exec, MatWork3Instr.exec]
    have hu_back : U + NCRing.natCast d * Y + matSmul (-(CRing.natCast d : R)) Y = U := by
      rw [matSmul_neg, matSmul_natCast_eq, NCRing.add_assoc, NCRing.add_neg, NCRing.add_zero]
    rw [hu_back, ← multiDiffNC_replicate_eq_sum d Y (fun Z => NCRing.pow Z d) U,
        multiDiffNC_replicate_pow d Y U, ← matSmul_natCast_eq, ← matSmul_mul_assoc,
        hinv, matSmul_one]

/--
Literal 4-slot passive non-commutative matrix machine on `(O, U, W, V)`
(`3 * m^2 + choose (m^2 + 1) 2` scalars total; `O` is **STRICTLY PASSIVE** — never read on any RHS!):
  * `work i`:        executes `MatWork3Instr` on `(U, W, V)` (`O` untouched)
  * `addOutPow d s`: `O ← O + s • NCRing.pow U d` (`O` strictly passive, 0 input accesses)
-/
inductive MatPass4Instr (m : Nat) (R : Type u) where
  | work (i : MatWork3Instr m R) : MatPass4Instr m R
  | addOutPow (d : Nat) (scale : R) : MatPass4Instr m R

def MatPass4Prog.accesses {m : Nat} {R : Type u} : List (MatPass4Instr m R) → Nat
  | [] => 0
  | .work (.addInput _ _) :: rest => 1 + MatPass4Prog.accesses rest
  | _ :: rest => MatPass4Prog.accesses rest

theorem MatPass4Prog.accesses_append {m : Nat} {R : Type u} (p q : List (MatPass4Instr m R)) :
    MatPass4Prog.accesses (p ++ q) = MatPass4Prog.accesses p + MatPass4Prog.accesses q := by
  induction p with
  | nil => simp [MatPass4Prog.accesses]
  | cons i rest ih =>
    cases i with
    | work wi => cases wi <;> simp [MatPass4Prog.accesses, ih, Nat.add_assoc]
    | addOutPow _ _ => simp [MatPass4Prog.accesses, ih]

theorem MatPass4Prog.accesses_map_work {m : Nat} {R : Type u} (p : List (MatWork3Instr m R)) :
    MatPass4Prog.accesses (p.map MatPass4Instr.work) = MatWork3Prog.accesses p := by
  induction p with
  | nil => rfl
  | cons i rest ih => cases i <;> simp [MatPass4Prog.accesses, MatWork3Prog.accesses, ih]

def MatPass4Instr.exec {m : Nat} (hm : 0 < m) {R : Type u} [CRing R] (A : Mat m R)
    (st : Mat m R × Mat m R × Mat m R × Sym2Vec R (m * m)) :
    MatPass4Instr m R → Mat m R × Mat m R × Mat m R × Sym2Vec R (m * m)
  | .work i =>
    let res := i.exec hm A (st.2.1, st.2.2.1, st.2.2.2)
    (st.1, res.1, res.2.1, res.2.2)
  | .addOutPow d s =>
    (st.1 + matSmul s (NCRing.pow st.2.1 d), st.2.1, st.2.2.1, st.2.2.2)

def MatPass4Prog.exec {m : Nat} (hm : 0 < m) {R : Type u} [CRing R] (A : Mat m R) :
    List (MatPass4Instr m R) → (Mat m R × Mat m R × Mat m R × Sym2Vec R (m * m)) →
    (Mat m R × Mat m R × Mat m R × Sym2Vec R (m * m))
  | [], st => st
  | i :: rest, st => MatPass4Prog.exec hm A rest (i.exec hm A st)

theorem MatPass4Prog.exec_append {m : Nat} (hm : 0 < m) {R : Type u} [CRing R] (A : Mat m R)
    (p q : List (MatPass4Instr m R)) (st : Mat m R × Mat m R × Mat m R × Sym2Vec R (m * m)) :
    MatPass4Prog.exec hm A (p ++ q) st = MatPass4Prog.exec hm A q (MatPass4Prog.exec hm A p st) := by
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih => exact ih (i.exec hm A st)

theorem MatPass4Prog.exec_map_work {m : Nat} (hm : 0 < m) {R : Type u} [CRing R] (A : Mat m R)
    (p : List (MatWork3Instr m R)) (O U W : Mat m R) (V : Sym2Vec R (m * m)) :
    let res := MatWork3Prog.exec hm A p (U, W, V)
    MatPass4Prog.exec hm A (p.map MatPass4Instr.work) (O, U, W, V) = (O, res.1, res.2.1, res.2.2) := by
  induction p generalizing U W V with
  | nil => rfl
  | cons i rest ih => exact ih _ _ _

/-- Non-commutative Cook–Mertz finite-difference product accumulator on `(O, U, W, V)` (`O` strictly passive!). -/
def accumMatProg {m : Nat} {R : Type u} [CRing R] (d : Nat) :
    R → List (List (MatWork3Instr m R)) → List (MatPass4Instr m R)
  | scale, [] => [.addOutPow d scale]
  | scale, C :: rest =>
    C.map MatPass4Instr.work ++
    accumMatProg d scale rest ++
    (MatWork3Prog.invert C).map MatPass4Instr.work ++
    accumMatProg d (-scale) rest

theorem accumMatProg_accesses {m : Nat} {R : Type u} [CRing R] (d : Nat) (scale : R)
    (Cs : List (List (MatWork3Instr m R))) :
    MatPass4Prog.accesses (accumMatProg d scale Cs) =
      match Cs with
      | [] => 0
      | C :: rest => 2 * MatWork3Prog.accesses C + 2 * MatPass4Prog.accesses (accumMatProg d scale rest) := by
  cases Cs with
  | nil => rfl
  | cons C rest =>
    have hneg : ∀ (k : Nat) (s : R) (L : List (List (MatWork3Instr m R))),
        MatPass4Prog.accesses (accumMatProg k (-s) L) = MatPass4Prog.accesses (accumMatProg k s L) := by
      intro k s L
      induction L generalizing s with
      | nil => rfl
      | cons C' tl ih =>
        simp only [accumMatProg, MatPass4Prog.accesses_append, MatPass4Prog.accesses_map_work,
                   MatWork3Prog.invert_accesses, ih s, ih (-s)]
    simp only [accumMatProg, MatPass4Prog.accesses_append, MatPass4Prog.accesses_map_work,
               MatWork3Prog.invert_accesses, hneg]
    omega

theorem accumMatProg_exec {m : Nat} (hm : 0 < m) {R : Type u} [CRing R] (d : Nat) (A : Mat m R) :
    ∀ (Cs : List (List (MatWork3Instr m R))) (Ys : List (Mat m R)) (scale : R)
      (O U W : Mat m R) (V : Sym2Vec R (m * m)),
      Cs.length = Ys.length →
      (∀ (idx : Nat) (h1 : idx < Cs.length) (h2 : idx < Ys.length)
         (u0 w0 : Mat m R) (v0 : Sym2Vec R (m * m)),
        MatWork3Prog.exec hm A Cs[idx] (u0, w0, v0) = (u0 + Ys[idx], w0, v0)) →
      MatPass4Prog.exec hm A (accumMatProg d scale Cs) (O, U, W, V) =
        (O + matSmul scale (multiDiffNC Ys (fun Z => NCRing.pow Z d) U), U, W, V) := by
  intro Cs
  induction Cs with
  | nil =>
    intro Ys scale O U W V hlen _
    cases Ys with
    | nil => simp [accumMatProg, MatPass4Prog.exec, MatPass4Instr.exec, multiDiffNC]
    | cons _ _ => simp at hlen
  | cons C rest ih =>
    intro Ys scale O U W V hlen hclean
    cases Ys with
    | nil => simp at hlen
    | cons Y Yrest =>
      have hlen' : rest.length = Yrest.length := by simp at hlen; omega
      have hC : ∀ u0 w0 v0, MatWork3Prog.exec hm A C (u0, w0, v0) = (u0 + Y, w0, v0) :=
        fun u0 w0 v0 => hclean 0 (by simp) (by simp) u0 w0 v0
      have hrest : ∀ (idx : Nat) (h1 : idx < rest.length) (h2 : idx < Yrest.length) u0 w0 v0,
          MatWork3Prog.exec hm A rest[idx] (u0, w0, v0) = (u0 + Yrest[idx], w0, v0) :=
        fun idx h1 h2 u0 w0 v0 => hclean (idx + 1) (by simp; omega) (by simp; omega) u0 w0 v0
      simp only [accumMatProg, MatPass4Prog.exec_append]
      rw [MatPass4Prog.exec_map_work hm A C O U W V]
      rw [hC U W V]
      rw [ih Yrest scale O (U + Y) W V hlen' hrest]
      rw [MatPass4Prog.exec_map_work hm A (MatWork3Prog.invert C) _ (U + Y) W V]
      rw [MatWork3Prog.exec_invert_clean hm A Y C hC (U + Y) W V]
      have hu : U + Y + -Y = U := by rw [NCRing.add_assoc, NCRing.add_neg, NCRing.add_zero]
      rw [hu, ih Yrest (-scale) _ U W V hlen' hrest]
      simp only [multiDiffNC, matSmul_neg, matSmul_add, NCRing.add_assoc]
      congr 1; congr 1
      have hneg : matSmul scale (-(multiDiffNC Yrest (fun Z => NCRing.pow Z d) U)) =
          -(matSmul scale (multiDiffNC Yrest (fun Z => NCRing.pow Z d) U)) := by
        symm; apply NCRing.neg_eq_of_add_eq_zero
        rw [← matSmul_add, NCRing.add_neg, matSmul_zero]
      rw [hneg]

/-- MSB-first base-13 digit subprograms `[C_ℓ, ..., C_0]` for `A^N`. -/
def matDigitSubProgs {m : Nat} {R : Type u} [CRing R] (invFact12 : R)
    (baseBlock : R → List (MatWork3Instr m R)) : Nat → List Nat → List (List (MatWork3Instr m R))
  | _, [] => []
  | i, d :: rest =>
    matDigitSubProgs invFact12 baseBlock (i + 1) rest ++
    [MatWork3Prog.composePow i (matDigitPowProg d (subFactInv 12 d invFact12)) baseBlock]

/-- Matching MSB-first list of matrix power values `[A^{b_ℓ * 13^ℓ}, ..., A^{b_0 * 13^0}]`. -/
def matDigitPowVals {m : Nat} {R : Type u} [CRing R] (A : Mat m R) : Nat → List Nat → List (Mat m R)
  | _, [] => []
  | i, d :: rest =>
    matDigitPowVals A (i + 1) rest ++ [NCRing.pow A (d * 13 ^ i)]

private theorem matDigitSubProgs_length {m : Nat} {R : Type u} [CRing R] (invFact12 : R)
    (baseBlock : R → List (MatWork3Instr m R)) (i : Nat) (ds : List Nat) :
    (matDigitSubProgs (m := m) invFact12 baseBlock i ds).length = ds.length := by
  induction ds generalizing i with
  | nil => rfl
  | cons _ rest ih => simp [matDigitSubProgs, ih]

private theorem matDigitPowVals_length {m : Nat} {R : Type u} [CRing R] (A : Mat m R) (i : Nat) (ds : List Nat) :
    (matDigitPowVals A i ds).length = ds.length := by
  induction ds generalizing i with
  | nil => rfl
  | cons _ rest ih => simp [matDigitPowVals, ih]

private theorem matDigitPowVals_prod {m : Nat} {R : Type u} [CRing R] (A : Mat m R) :
    ∀ (i : Nat) (ds : List Nat),
      listProdNC (matDigitPowVals A i ds) = NCRing.pow A (evalBase 13 ds * 13 ^ i) := by
  intro i ds
  induction ds generalizing i with
  | nil => simp [matDigitPowVals, listProdNC, evalBase]
  | cons d rest ih =>
    simp only [matDigitPowVals, listProdNC_append, listProdNC, NCRing.mul_one, ih (i + 1), evalBase]
    rw [← NCRing.pow_add]
    congr 1
    have hpow : 13 ^ (i + 1) = 13 * 13 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.add_mul, Nat.add_comm]
    congr 1
    rw [← Nat.mul_assoc, Nat.mul_comm (evalBase 13 rest) 13, Nat.mul_assoc]

private theorem matDigitPowVals_comm {m : Nat} {R : Type u} [CRing R] (A : Mat m R) :
    ∀ (i : Nat) (ds : List Nat) (X : Mat m R), X ∈ matDigitPowVals A i ds → ∃ e : Nat, X = NCRing.pow A e := by
  intro i ds
  induction ds generalizing i with
  | nil => intro X hX; cases hX
  | cons d rest ih =>
    intro X hX
    simp only [matDigitPowVals, List.mem_append, List.mem_singleton] at hX
    rcases hX with h | rfl
    · exact ih (i + 1) X h
    · exact ⟨d * 13 ^ i, rfl⟩

private theorem matDigitSubProgs_clean {m : Nat} (hm : 0 < m) {R : Type u} [CRing R]
    (invFact12 : R) (hF12 : invFact12 * CRing.natCast (fact 12) = 1)
    (baseBlock : R → List (MatWork3Instr m R))
    (hBlock : ∀ (X : Mat m R) (c : R) (u0 w0 : Mat m R) (v0 : Sym2Vec R (m * m)),
      MatWork3Prog.exec hm X (baseBlock c) (u0, w0, v0) = (u0 + matSmul c (NCRing.pow X 13), w0, v0))
    (A : Mat m R) :
    ∀ (i : Nat) (ds : List Nat), (∀ d ∈ ds, d < 13) →
      ∀ (idx : Nat)
        (h1 : idx < (matDigitSubProgs invFact12 baseBlock i ds).length)
        (h2 : idx < (matDigitPowVals A i ds).length)
        (u0 w0 : Mat m R) (v0 : Sym2Vec R (m * m)),
        MatWork3Prog.exec hm A (matDigitSubProgs invFact12 baseBlock i ds)[idx] (u0, w0, v0) =
          (u0 + (matDigitPowVals A i ds)[idx], w0, v0) := by
  intro i ds hds
  induction ds generalizing i with
  | nil => intro idx h1; simp [matDigitSubProgs] at h1
  | cons d rest ih =>
    intro idx h1 h2 u0 w0 v0
    have hd_lt : d < 13 := hds d (List.mem_cons_self ..)
    have hrest_lt : ∀ d' ∈ rest, d' < 13 := fun d' hm' => hds d' (List.mem_cons_of_mem _ hm')
    simp only [matDigitSubProgs, matDigitPowVals] at h1 h2 ⊢
    by_cases hlt : idx < (matDigitSubProgs invFact12 baseBlock (i + 1) rest).length
    · have hlt2 : idx < (matDigitPowVals A (i + 1) rest).length := by
        rw [matDigitPowVals_length, ← matDigitSubProgs_length invFact12 baseBlock (i + 1) rest]
        exact hlt
      rw [List.getElem_append_left hlt, List.getElem_append_left hlt2]
      exact ih (i + 1) hrest_lt idx hlt hlt2 u0 w0 v0
    · have hge1 : (matDigitSubProgs invFact12 baseBlock (i + 1) rest).length ≤ idx := by omega
      have hge2 : (matDigitPowVals A (i + 1) rest).length ≤ idx := by
        rw [matDigitPowVals_length, ← matDigitSubProgs_length invFact12 baseBlock (i + 1) rest]
        exact hge1
      have hz1 : idx - (matDigitSubProgs invFact12 baseBlock (i + 1) rest).length = 0 := by
        simp only [List.length_append, List.length_singleton] at h1; omega
      have hz2 : idx - (matDigitPowVals A (i + 1) rest).length = 0 := by
        rw [matDigitPowVals_length, ← matDigitSubProgs_length invFact12 baseBlock (i + 1) rest]; exact hz1
      rw [List.getElem_append_right hge1, List.getElem_append_right hge2]
      simp only [hz1, hz2, List.getElem_singleton]
      rw [MatWork3Prog.composePow_exec hm 13 i A _ baseBlock hBlock (u0, w0, v0)]
      have hdig := matDigitPowProg_clean hm d (subFactInv 12 d invFact12)
        (subFactInv_spec (by omega) invFact12 hF12) (NCRing.pow A (13 ^ i)) u0 w0 v0
      rw [hdig, ← NCRing.pow_mul, Nat.mul_comm (13 ^ i) d]

private theorem accumMatProg_digitSubProgs_bound {m : Nat} {R : Type u} [CRing R]
    (deg : Nat) (invFact12 scale : R) (baseBlock : R → List (MatWork3Instr m R))
    (hAcc : ∀ c, MatWork3Prog.accesses (baseBlock c) = 8) :
    ∀ (i : Nat) (ds : List Nat), 0 < ds.length → (∀ d ∈ ds, d < 13) →
      6 * MatPass4Prog.accesses (accumMatProg deg scale (matDigitSubProgs invFact12 baseBlock i ds)) +
        26 * 2 ^ ds.length * 8 ^ i ≤
      208 * 8 ^ (i + ds.length - 1) := by
  intro i ds hpos hlt
  induction ds generalizing i with
  | nil => simp at hpos
  | cons d rest ih =>
    have hd_lt : d < 13 := hlt d (List.mem_cons_self ..)
    have hrest_lt : ∀ d' ∈ rest, d' < 13 := fun d' hm' => hlt d' (List.mem_cons_of_mem _ hm')
    cases rest with
    | nil =>
      simp only [matDigitSubProgs, List.nil_append, accumMatProg_accesses, List.length_singleton]
      have hq : MatWork3Prog.accesses
          (MatWork3Prog.composePow i (matDigitPowProg d (subFactInv 12 d invFact12)) baseBlock) ≤
          13 * 8 ^ i := by
        rw [MatWork3Prog.composePow_accesses i _ baseBlock 8 hAcc]
        have h1 := matDigitPowProg_accesses_le (m := m) d (subFactInv 12 d invFact12)
        exact Nat.mul_le_mul_right (8 ^ i) (by omega)
      have hsub : i + 1 - 1 = i := by omega
      rw [hsub]
      omega
    | cons d2 rest2 =>
      have htail_acc : ∀ (L : List (List (MatWork3Instr m R))) (C : List (MatWork3Instr m R)),
          MatPass4Prog.accesses (accumMatProg deg scale (L ++ [C])) =
            MatPass4Prog.accesses (accumMatProg deg scale L) + 2 ^ L.length * (2 * MatWork3Prog.accesses C) := by
        intro L C
        induction L with
        | nil => simp [accumMatProg_accesses]
        | cons hd' tl ihL =>
          rw [List.cons_append, accumMatProg_accesses, accumMatProg_accesses]
          dsimp only
          rw [ihL, List.length_cons, Nat.pow_succ]
          have e : 2 * (2 ^ tl.length * (2 * MatWork3Prog.accesses C)) =
                   2 ^ tl.length * 2 * (2 * MatWork3Prog.accesses C) := by
            rw [Nat.mul_comm (2 ^ tl.length) 2, Nat.mul_assoc]
          rw [Nat.mul_add, e, Nat.add_assoc]
      change 6 * MatPass4Prog.accesses (accumMatProg deg scale
          (matDigitSubProgs invFact12 baseBlock (i + 1) (d2 :: rest2) ++
           [MatWork3Prog.composePow i (matDigitPowProg d (subFactInv 12 d invFact12)) baseBlock])) +
        26 * 2 ^ (d :: d2 :: rest2).length * 8 ^ i ≤
        208 * 8 ^ (i + (d :: d2 :: rest2).length - 1)
      rw [htail_acc, matDigitSubProgs_length]
      have hrec := ih (i + 1) (by simp) hrest_lt
      have hq : MatWork3Prog.accesses
          (MatWork3Prog.composePow i (matDigitPowProg d (subFactInv 12 d invFact12)) baseBlock) ≤
          13 * 8 ^ i := by
        rw [MatWork3Prog.composePow_accesses i _ baseBlock 8 hAcc]
        have h1 := matDigitPowProg_accesses_le (m := m) d (subFactInv 12 d invFact12)
        exact Nat.mul_le_mul_right (8 ^ i) (by omega)
      have hL : (d :: d2 :: rest2).length = (d2 :: rest2).length + 1 := rfl
      have hexp : i + 1 + (d2 :: rest2).length - 1 = i + (d :: d2 :: rest2).length - 1 := by
        simp only [List.length_cons]; omega
      rw [hexp] at hrec
      have h8 : 8 ^ (i + 1) = 8 * 8 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : 2 ^ (d :: d2 :: rest2).length = 2 * 2 ^ (d2 :: rest2).length := by
        rw [hL, Nat.pow_succ, Nat.mul_comm]
      rw [h8] at hrec
      rw [h2]
      have hmulq : 6 * (2 ^ (d2 :: rest2).length * (2 * MatWork3Prog.accesses
          (MatWork3Prog.composePow i (matDigitPowProg d (subFactInv 12 d invFact12)) baseBlock))) ≤
          156 * 2 ^ (d2 :: rest2).length * 8 ^ i := by
        have h1 := Nat.mul_le_mul_left (6 * (2 ^ (d2 :: rest2).length * 2)) hq
        have hL1 : 6 * (2 ^ (d2 :: rest2).length * 2) *
            MatWork3Prog.accesses (MatWork3Prog.composePow i (matDigitPowProg d (subFactInv 12 d invFact12)) baseBlock) =
            6 * (2 ^ (d2 :: rest2).length * (2 * MatWork3Prog.accesses
              (MatWork3Prog.composePow i (matDigitPowProg d (subFactInv 12 d invFact12)) baseBlock))) := by
          rw [Nat.mul_assoc 6, Nat.mul_assoc (2 ^ (d2 :: rest2).length)]
        have hR1 : 6 * (2 ^ (d2 :: rest2).length * 2) * (13 * 8 ^ i) =
            156 * 2 ^ (d2 :: rest2).length * 8 ^ i := by
          have : 6 * (2 ^ (d2 :: rest2).length * 2) = 12 * 2 ^ (d2 :: rest2).length := by
            rw [Nat.mul_comm (2 ^ (d2 :: rest2).length) 2, ← Nat.mul_assoc]
          rw [this, ← Nat.mul_assoc, Nat.mul_assoc 12, Nat.mul_comm (2 ^ (d2 :: rest2).length) 13,
              ← Nat.mul_assoc 12 13]
        rw [← hL1, ← hR1]; exact h1
      have hcomb : 156 * 2 ^ (d2 :: rest2).length * 8 ^ i + 26 * (2 * 2 ^ (d2 :: rest2).length) * 8 ^ i =
          26 * 2 ^ (d2 :: rest2).length * (8 * 8 ^ i) := by
        have e1 : 26 * (2 * 2 ^ (d2 :: rest2).length) * 8 ^ i = 52 * 2 ^ (d2 :: rest2).length * 8 ^ i := by
          rw [← Nat.mul_assoc 26 2]
        have e2 : 26 * 2 ^ (d2 :: rest2).length * (8 * 8 ^ i) = 208 * 2 ^ (d2 :: rest2).length * 8 ^ i := by
          rw [← Nat.mul_assoc, Nat.mul_assoc 26, Nat.mul_comm (2 ^ (d2 :: rest2).length) 8, ← Nat.mul_assoc 26 8]
        rw [e1, e2]
        have e3 : 156 * 2 ^ (d2 :: rest2).length * 8 ^ i + 52 * 2 ^ (d2 :: rest2).length * 8 ^ i =
            (156 + 52) * (2 ^ (d2 :: rest2).length * 8 ^ i) := by
          rw [Nat.mul_assoc 156, Nat.mul_assoc 52, ← Nat.add_mul]
        rw [e3, ← Nat.mul_assoc]
      omega

/--
**Theorem `T13b` (True Non-Commuting-Catalyst `O(m^4)`-Scalar Matrix Powering `A^N` for ALL `m ≥ 1, N ≥ 1`):**
Removes the `SubalgGen A` commuting-catalyst restriction of Theorem `T7c`!
For **EVERY matrix dimension `m ≥ 1`**, **EVERY commutative ring `R`**, **EVERY matrix `A : Mat m R`**,
and **EVERY `N ≥ 1`**, whenever `D_8 = 2^23 * 3^8 * 5^8 * 7^7`, `13!`, and `(ℓ + 1)!` are invertible
in `R`, there exists an explicit passive-output 4-slot matrix program `prog : List (MatPass4Instr m R)`
on `(O, U, W, V)` (`3 * m^2 + choose (m^2 + 1) 2` total scalar registers, `O` strictly passive) such that:
  1. `13 ^ ℓ ≤ N`,
  2. `3 * MatPass4Prog.accesses prog < 104 * 8 ^ ℓ` (i.e. `< (104/3) * N^{log_13 8} = O(N^{0.810714})`),
  3. **For EVERY ARBITRARY NON-COMMUTING catalytic matrices `(O, U, W : Mat m R)` and `V : Sym2Vec R (m * m)`**
     (ZERO commutativity assumed between `A, O, U, W`!):
       `MatPass4Prog.exec hm A prog (O, U, W, V) = (O + NCRing.pow A N, U, W, V)`.
-/
theorem true_noncomm_mat_powN_quad {m : Nat} (hm : 0 < m) {R : Type u} [CRing R]
    (N : Nat) (hN : 1 ≤ N)
    (invD8 invFact13 invFactLen : R)
    (hD8 : invD8 * CRing.intCast 17705420793446400000000 = 1)
    (hF13 : invFact13 * CRing.natCast (fact 13) = 1)
    (hFL : invFactLen * CRing.natCast (fact (baseDigits 13 (by decide) N).length) = 1) :
    ∃ prog : List (MatPass4Instr m R),
      let ℓ := (baseDigits 13 (by decide) N).length - 1
      13 ^ ℓ ≤ N ∧
      3 * MatPass4Prog.accesses prog < 104 * 8 ^ ℓ ∧
      (upperPairs (m * m)).length = choose (m * m + 1) 2 ∧
      ∀ (A O U W : Mat m R) (V : Sym2Vec R (m * m)),
        MatPass4Prog.exec hm A prog (O, U, W, V) = (O + NCRing.pow A N, U, W, V) := by
  let ds := baseDigits 13 (by decide) N
  have hds_pos : 0 < ds.length := baseDigits_nonempty 13 (by decide) N
  have hds_lt : ∀ d ∈ ds, d < 13 := baseDigits_lt 13 (by decide) N
  have hds_eval : evalBase 13 ds = N := baseDigits_eval 13 (by decide) N
  let invFact12 : R := invFact13 * CRing.natCast 13
  have hF12 : invFact12 * CRing.natCast (fact 12) = 1 := by
    show (invFact13 * CRing.natCast 13) * CRing.natCast (fact 12) = 1
    rw [CRing.mul_assoc, ← CRing.natCast_mul]
    exact hF13
  let baseBlock : R → List (MatWork3Instr m R) := fun c => matPow13Block invD8 invFact13 c
  let Cs := matDigitSubProgs invFact12 baseBlock 0 ds
  let prog := accumMatProg ds.length invFactLen Cs
  refine ⟨prog, baseDigits_pow_le 13 (by decide) N hN, ?_, upperPairs_length (m * m), ?_⟩
  · have hb := accumMatProg_digitSubProgs_bound (m := m) ds.length invFact12 invFactLen baseBlock
      (fun c => matPow13Block_accesses invD8 invFact13 c) 0 ds hds_pos hds_lt
    have h2pos : 0 < 26 * 2 ^ ds.length * 8 ^ 0 := by
      have h1 : 1 ≤ 2 ^ ds.length := Nat.one_le_pow ds.length 2 (by decide)
      simp only [Nat.pow_zero, Nat.mul_one]
      omega
    have h0sub : 0 + ds.length - 1 = ds.length - 1 := by omega
    rw [h0sub] at hb
    change 6 * MatPass4Prog.accesses prog + 26 * 2 ^ ds.length * 8 ^ 0 ≤ 208 * 8 ^ (ds.length - 1) at hb
    change 3 * MatPass4Prog.accesses prog < 104 * 8 ^ (ds.length - 1)
    omega
  · intro A O U W V
    let Ys := matDigitPowVals A 0 ds
    have hlen : Cs.length = Ys.length := by
      rw [matDigitSubProgs_length, matDigitPowVals_length]
    have hclean : ∀ (idx : Nat) (h1 : idx < Cs.length) (h2 : idx < Ys.length)
        (u0 w0 : Mat m R) (v0 : Sym2Vec R (m * m)),
        MatWork3Prog.exec hm A Cs[idx] (u0, w0, v0) = (u0 + Ys[idx], w0, v0) :=
      matDigitSubProgs_clean hm invFact12 hF12 baseBlock
        (fun X c u0 w0 v0 => matPow13Block_clean hm invD8 invFact13 hD8 hF13 X c u0 w0 v0)
        A 0 ds hds_lt
    have hex := accumMatProg_exec hm ds.length A Cs Ys invFactLen O U W V hlen hclean
    have hcomm : ∀ X ∈ Ys, ∀ Z ∈ Ys, X * Z = Z * X := by
      intro X hX Z hZ
      rcases matDigitPowVals_comm A 0 ds X hX with ⟨e1, rfl⟩
      rcases matDigitPowVals_comm A 0 ds Z hZ with ⟨e2, rfl⟩
      rw [← NCRing.pow_add, ← NCRing.pow_add, Nat.add_comm]
    have hYlen : Ys.length = ds.length := matDigitPowVals_length A 0 ds
    have hdiff := multiDiffNC_pow Ys hcomm U
    rw [hYlen] at hdiff
    have hprod : listProdNC Ys = NCRing.pow A N := by
      rw [matDigitPowVals_prod, Nat.pow_zero, Nat.mul_one, hds_eval]
    rw [hdiff, hprod, ← matSmul_natCast_eq, ← matSmul_mul_assoc, hFL, matSmul_one] at hex
    exact hex

end

end Catalytic
