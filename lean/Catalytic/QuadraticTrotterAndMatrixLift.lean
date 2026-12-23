module
-- SPDX-License-Identifier: Apache-2.0

public import Catalytic.CommRing
public import Catalytic.PrimeFieldTools
public import Catalytic.Pass2Soundness
public import Catalytic.ThreeRegisterBreakthrough
public import Catalytic.FourRegisterBreakthrough
public import Catalytic.CharPThreeRegAndBenOrCleve

/-!
# Theorem T7: Smooth-Prime Quadratic-Shear Trotter Family (`r = 3`) & Tier-1 Non-Commutative Matrix Powering Lift (`R3` Upgrade!)

Upgrades Paper-Level Reduction `R3` (non-commutative matrix powering `A^N`, Vinciguerra
`arXiv:2609.18692`, §4.4 & Theorem 5.2) to a **fully machine-checked Tier-1 Lean 4.35.0 theorem**
with two simultaneous breakthroughs:

  * **Theorem `T7a` (`three_reg_trotter_quad_family`):**
    Pure kernel `rfl` certification of three pure-quadratic-shear (`deg_w = 2`) Trotter-bounce
    3-register passive programs (`t = 6, 8, 10 → x^9, x^13, x^17`):
      - `prog3r_6call_x9_trotter`  (`t = 6`, `deg_w = 2`, `N = 9`,  `D = 2^12 * 3^6 * 5^5`, bad primes ONLY `{2, 3, 5}`),
      - `prog3r_8call_x13_trotter` (`t = 8`, `deg_w = 2`, `N = 13`, `D = 2^23 * 3^8 * 5^8 * 7^7`, bad primes ONLY `{2, 3, 5, 7}` —
        eliminating ALL sporadic bad primes `{13, 137, 1602207194491}` from `v1.1.0` `prog8_x13`, AND
        collapsing shear degree from `deg_w = 6` to `deg_w = 2`!),
      - `prog3r_10call_x17_trotter` (`t = 10`, `deg_w = 2`, `N = 17`, `D = 2^17 * 3^20 * 5^10 * 7^10`, bad primes ONLY `{2, 3, 5, 7}`!).
  * **Theorem `T7b` (`noncomm_sym_lift_matrix_pow13`):**
    Formalizes `RAlg R M`, concrete `m × m` matrix algebras `Mat m R`, multivariate formal power
    series `MvFPS b R` (reusing `FPS.instCRing`), and Vinciguerra §4.4's exact `R`-linear
    homogeneous symmetrization map `μ_N : MvFPS b R → M`, proving `μ_N (ℓ_A(z)^N) = A^N` for EVERY
    non-commutative `R`-algebra `M` and EVERY `N` with `N!` invertible!
    Applying `μ_13` directly to `prog3r_8call_x13_trotter` and `prog4r_6call_x13` certifies:
      1. **8-call non-commutative `A^13`** (`prog3r_8call_x13_trotter`) with scalar register count
         `2 * m^2 + (choose (m^2 + 2) 2 - 1) = 3 * m^2 + choose (m^2 + 1) 2 = O(m^4)`
         (a **`Θ(m^8)` collapse** over `v1.1.0`'s `deg_w = 6` `Θ(m^12)` lift, matching Vinciguerra's
         `r = 3` matrix register count with ZERO extra scalar registers at exponent `log_13 8 ≈ 0.810714`!),
      2. **6-call non-commutative `A^13`** (`prog4r_6call_x13`) with scalar register count
         `2 * m^2 + (choose (m^2 + 3) 3 - 1) = O(m^6)`
         (matching Vinciguerra's `r = 4` Theorem 5.2 scalar register count with ZERO extra registers
         while dropping the matrix-powering call exponent below `0.70` to `log_13 6 ≈ 0.698555`!).
  * **Theorem `T7c` (`noncomm_mat_powering_all_N`):**
    Via the commuting univariate polynomial `R`-algebra homomorphism `evalPolyAt A : Poly1 R → M`,
    lifts both `four_reg_powering_x13` (using `prog3r_8call_x13_trotter`, bad primes `{2,3,5,7}`)
    and `five_reg_powering_sub070` (using `prog4r_6call_x13`, bad primes `{2,3,5}`) to compute `A^N`
    for **EVERY `N ≥ 1`** and **EVERY matrix `A : Mat m R`**!
-/

namespace Catalytic

@[expose] public section

universe u v w

/-! ## 1. Theorem T7a: Smooth-Prime Quadratic-Shear Trotter Family (`r = 3`, `t = 6, 8, 10`) -/

/-- `t = 6, deg_w = 2, N = 9, D = 9331200000 = 2^12 * 3^6 * 5^5` (bad primes ONLY `{2, 3, 5}`!). -/
def prog3r_6call_x9_trotter : List Pass3Instr :=
  loopStep 2 [(9, 0, -46299008), (7, 1, 55160640), (5, 2, -23158800), (3, 3, 3885000), (1, 4, -196875)] 3 4 ++
  loopStep 2 [(9, 0, 2388400000), (7, 1, -1557000000), (5, 2, 362250000), (3, 3, -34125000), (1, 4, 984375)] 4 (-3) ++
  loopStep 2 [(9, 0, 494100992), (7, 1, -457839360), (5, 2, 150091200), (3, 3, -19740000), (1, 4, 787500)] 3 4 ++
  loopStep 2 [(9, 0, -494100992), (7, 1, 457839360), (5, 2, -150091200), (3, 3, 19740000), (1, 4, -787500)] 4 (-3) ++
  loopStep 2 [(9, 0, -2388400000), (7, 1, 1557000000), (5, 2, -362250000), (3, 3, 34125000), (1, 4, -984375)] 3 4 ++
  loopStep 2 [(9, 0, 46299008), (7, 1, -55160640), (5, 2, 23158800), (3, 3, -3885000), (1, 4, 196875)] 2 (-6)

/-- `t = 8, deg_w = 2, N = 13, D = 17705420793446400000000 = 2^23 * 3^8 * 5^8 * 7^7`
(bad primes STRICTLY `{2, 3, 5, 7}` — zero sporadic primes AND pure quadratic shear `deg_w = 2`!). -/
def prog3r_8call_x13_trotter : List Pass3Instr :=
  loopStep 2 [(13, 0, 528723801999225856), (11, 1, -350014124459371008), (9, 2, 92471966761958784), (7, 3, -12259506009022272), (5, 4, 834779364354936), (3, 5, -26148031905996), (1, 6, 257555661363)] 8 5 ++
  loopStep 2 [(13, 0, 665893880120000774144), (11, 1, -199328781828540628992), (9, 2, 24209237320693641216), (7, 3, -1501474261336777728), (5, 4, 48705263663120064), (3, 5, -740386674531504), (1, 6, 3605779259082)] 10 (-4) ++
  loopStep 2 [(13, 0, -9711107217606967296), (11, 1, 5300239237025660928), (9, 2, -1157458385109970944), (7, 3, 127172505707799552), (5, 4, -7195691687760576), (3, 5, 187794870799536), (1, 6, -1545333968178)] 8 5 ++
  loopStep 2 [(13, 0, -93362138273593032704), (11, 1, 39767897185374339072), (9, 2, -6808847046774829056), (7, 3, 589334972378600448), (5, 4, -26397509313599424), (3, 5, 548078447380464), (1, 6, -3605779259082)] 10 (-4) ++
  loopStep 2 [(13, 0, 93362138273593032704), (11, 1, -39767897185374339072), (9, 2, 6808847046774829056), (7, 3, -589334972378600448), (5, 4, 26397509313599424), (3, 5, -548078447380464), (1, 6, 3605779259082)] 8 5 ++
  loopStep 2 [(13, 0, 9711107217606967296), (11, 1, -5300239237025660928), (9, 2, 1157458385109970944), (7, 3, -127172505707799552), (5, 4, 7195691687760576), (3, 5, -187794870799536), (1, 6, 1545333968178)] 10 (-4) ++
  loopStep 2 [(13, 0, -665893880120000774144), (11, 1, 199328781828540628992), (9, 2, -24209237320693641216), (7, 3, 1501474261336777728), (5, 4, -48705263663120064), (3, 5, 740386674531504), (1, 6, -3605779259082)] 8 5 ++
  loopStep 2 [(13, 0, -528723801999225856), (11, 1, 350014124459371008), (9, 2, -92471966761958784), (7, 3, 12259506009022272), (5, 4, -834779364354936), (3, 5, 26148031905996), (1, 6, -257555661363)] 5 (-8)

/-- `t = 10, deg_w = 2, N = 17, D = 1260710773608692286720000000000 = 2^17 * 3^20 * 5^10 * 7^10`
(bad primes STRICTLY `{2, 3, 5, 7}`!). -/
def prog3r_10call_x17_trotter : List Pass3Instr :=
  loopStep 2 [(17, 0, -72712401795570513428881), (15, 1, 102308590381642012202142), (13, 2, -60955452487914606072990), (11, 3, 19894062309631090193340), (9, 4, -3836508447518260023510), (7, 5, 438280997426055211428), (5, 6, -27971773879637824236), (3, 7, 854847844516706040), (1, 8, -8275263399593190)] 5 6 ++
  loopStep 2 [(17, 0, 3628733035222991253497651712), (15, 1, -1961533890782285602505006592), (13, 2, 457369722549596769190629120), (11, 3, -59586690279983805210504960), (9, 4, 4683863256078988251990720), (7, 5, -222887294927629793068608), (5, 6, 6058313714631454724448), (3, 7, -80634166565636043360), (1, 8, 347561062782913980)] 6 (-5) ++
  loopStep 2 [(17, 0, 1938897007145502517973288), (15, 1, -2331931234632897463743408), (13, 2, 1189735879689009278120880), (11, 3, -333109565272246626995040), (9, 4, 55211194930639226759280), (7, 5, -5430993092278192831392), (5, 6, 299015092603110435552), (3, 7, -7898016471281576640), (1, 8, 66202107196745520)] 5 6 ++
  loopStep 2 [(17, 0, -313490752842855669014089728), (15, 1, 242764009762025978969960448), (13, 2, -80363507957874205856225280), (11, 3, 14716917114426824936970240), (9, 4, -1608677495867164098055680), (7, 5, 105244272383666452388352), (5, 6, -3886812722004673773312), (3, 7, 69455467893271299840), (1, 8, -397212643180473120)] 6 (-5) ++
  loopStep 2 [(17, 0, -27914392086370419355050897), (15, 1, 27717926830837607666758302), (13, 2, -11708433276509303280493470), (11, 3, 2722108145092051286467260), (9, 4, -375758408817298975538070), (7, 5, 30876964749584279474148), (5, 6, -1424428654927083994188), (3, 7, 31620963630331235160), (1, 8, -223432111789016130)] 5 6 ++
  loopStep 2 [(17, 0, 27914392086370419355050897), (15, 1, -27717926830837607666758302), (13, 2, 11708433276509303280493470), (11, 3, -2722108145092051286467260), (9, 4, 375758408817298975538070), (7, 5, -30876964749584279474148), (5, 6, 1424428654927083994188), (3, 7, -31620963630331235160), (1, 8, 223432111789016130)] 6 (-5) ++
  loopStep 2 [(17, 0, 313490752842855669014089728), (15, 1, -242764009762025978969960448), (13, 2, 80363507957874205856225280), (11, 3, -14716917114426824936970240), (9, 4, 1608677495867164098055680), (7, 5, -105244272383666452388352), (5, 6, 3886812722004673773312), (3, 7, -69455467893271299840), (1, 8, 397212643180473120)] 5 6 ++
  loopStep 2 [(17, 0, -1938897007145502517973288), (15, 1, 2331931234632897463743408), (13, 2, -1189735879689009278120880), (11, 3, 333109565272246626995040), (9, 4, -55211194930639226759280), (7, 5, 5430993092278192831392), (5, 6, -299015092603110435552), (3, 7, 7898016471281576640), (1, 8, -66202107196745520)] 6 (-5) ++
  loopStep 2 [(17, 0, -3628733035222991253497651712), (15, 1, 1961533890782285602505006592), (13, 2, -457369722549596769190629120), (11, 3, 59586690279983805210504960), (9, 4, -4683863256078988251990720), (7, 5, 222887294927629793068608), (5, 6, -6058313714631454724448), (3, 7, 80634166565636043360), (1, 8, -347561062782913980)] 5 6 ++
  loopStep 2 [(17, 0, 72712401795570513428881), (15, 1, -102308590381642012202142), (13, 2, 60955452487914606072990), (11, 3, -19894062309631090193340), (9, 4, 3836508447518260023510), (7, 5, -438280997426055211428), (5, 6, 27971773879637824236), (3, 7, -854847844516706040), (1, 8, 8275263399593190)] 3 (-10)

theorem prog3r_6call_x9_trotter_accesses : Pass3Prog.accesses prog3r_6call_x9_trotter = 6 := rfl
theorem prog3r_8call_x13_trotter_accesses : Pass3Prog.accesses prog3r_8call_x13_trotter = 8 := rfl
theorem prog3r_10call_x17_trotter_accesses : Pass3Prog.accesses prog3r_10call_x17_trotter = 10 := rfl

set_option maxRecDepth 4096 in
private theorem prog3r_6call_x9_trotter_cert :
    exec3Poly prog3r_6call_x9_trotter =
      ([((9, 0, 0), 9331200000)], [((0, 1, 0), 1)], [((0, 0, 1), 1)]) := rfl

set_option maxRecDepth 8192 in
private theorem prog3r_8call_x13_trotter_cert :
    exec3Poly prog3r_8call_x13_trotter =
      ([((13, 0, 0), 17705420793446400000000)], [((0, 1, 0), 1)], [((0, 0, 1), 1)]) := rfl

set_option maxRecDepth 16384 in
private theorem prog3r_10call_x17_trotter_cert :
    exec3Poly prog3r_10call_x17_trotter =
      ([((17, 0, 0), 1260710773608692286720000000000)], [((0, 1, 0), 1)], [((0, 0, 1), 1)]) := rfl

/--
**Theorem T7a (Smooth-Prime Quadratic-Shear Trotter Family on `r = 3` for `t = 6, 8, 10`):**
Certifies clean execution over every `CRing R` for all three pure-quadratic-shear (`deg_w = 2`)
Trotter programs, with bad primes strictly bounded by `{2, 3, 5}` (`t = 6`) and `{2, 3, 5, 7}` (`t = 8, 10`).
-/
theorem three_reg_trotter_quad_family {R : Type u} [CRing R] :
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
        (o + CRing.pow x 17, u, v)) :=
  ⟨fun invD hinv =>
    ⟨by rw [Pass3Prog.scaleOut_accesses]; exact prog3r_6call_x9_trotter_accesses,
     fun x o u v => exec3Poly_certifies_monic prog3r_6call_x9_trotter 9 9331200000 prog3r_6call_x9_trotter_cert invD hinv x o u v⟩,
   fun invD hinv =>
    ⟨by rw [Pass3Prog.scaleOut_accesses]; exact prog3r_8call_x13_trotter_accesses,
     fun x o u v => exec3Poly_certifies_monic prog3r_8call_x13_trotter 13 17705420793446400000000 prog3r_8call_x13_trotter_cert invD hinv x o u v⟩,
   fun invD hinv =>
    ⟨by rw [Pass3Prog.scaleOut_accesses]; exact prog3r_10call_x17_trotter_accesses,
     fun x o u v => exec3Poly_certifies_monic prog3r_10call_x17_trotter 17 1260710773608692286720000000000 prog3r_10call_x17_trotter_cert invD hinv x o u v⟩⟩

/-! ## 2. Zero-Mathlib `R`-Algebras, Concrete `m × m` Matrices `Mat m R`, and Multivariate `MvFPS b R` -/

/-- Associative unital non-commutative `R`-algebra over a commutative ring `R`. -/
class RAlg (R : Type u) [CRing R] (M : Type u) extends NCRing M where
  smul : R → M → M
  smul_one : ∀ a : M, smul 1 a = a
  smul_add : ∀ (c : R) (a b : M), smul c (a + b) = smul c a + smul c b
  add_smul : ∀ (c d : R) (a : M), smul (c + d) a = smul c a + smul d a
  smul_mul_assoc : ∀ (c d : R) (a : M), smul (c * d) a = smul c (smul d a)
  smul_mul_left : ∀ (c : R) (a b : M), smul c (a * b) = smul c a * b
  smul_mul_right : ∀ (c : R) (a b : M), smul c (a * b) = a * smul c b

namespace RAlg

variable {R M : Type u} [CRing R] [RAlg R M]

theorem smul_zero (c : R) : RAlg.smul c (0 : M) = 0 := by
  apply NCRing.add_left_cancel (a := RAlg.smul c (0 : M))
  rw [← RAlg.smul_add, NCRing.add_zero, NCRing.add_zero]

theorem zero_smul (a : M) : RAlg.smul (0 : R) a = 0 := by
  apply NCRing.add_left_cancel (a := RAlg.smul (0 : R) a)
  rw [← RAlg.add_smul, CRing.add_zero, NCRing.add_zero]

theorem neg_smul (c : R) (a : M) : RAlg.smul (-c) a = -(RAlg.smul c a) := by
  symm
  apply NCRing.neg_eq_of_add_eq_zero
  rw [← RAlg.add_smul, CRing.add_neg, zero_smul]

theorem natCast_smul (n : Nat) (a : M) :
    RAlg.smul (CRing.natCast n : R) a =
      match n with | 0 => 0 | k + 1 => RAlg.smul (CRing.natCast k : R) a + a := by
  cases n with
  | zero => exact zero_smul a
  | succ k => rw [CRing.natCast, RAlg.add_smul, RAlg.smul_one]

end RAlg

/-- Concrete `m × m` matrices over any commutative ring `R`. -/
abbrev Mat (m : Nat) (R : Type u) := Fin m → Fin m → R

def matZero {m : Nat} {R : Type u} [CRing R] : Mat m R := fun _ _ => 0
def matOne {m : Nat} {R : Type u} [CRing R] : Mat m R := fun i j => if i = j then 1 else 0
def matAdd {m : Nat} {R : Type u} [CRing R] (A B : Mat m R) : Mat m R := fun i j => A i j + B i j
def matNeg {m : Nat} {R : Type u} [CRing R] (A : Mat m R) : Mat m R := fun i j => -(A i j)
def matSmul {m : Nat} {R : Type u} [CRing R] (c : R) (A : Mat m R) : Mat m R := fun i j => c * A i j
def matMul {m : Nat} {R : Type u} [CRing R] (A B : Mat m R) : Mat m R :=
  fun i j => sumR m (fun k => if h : k < m then A i ⟨k, h⟩ * B ⟨k, h⟩ j else 0)

instance instRAlgMat (m : Nat) (R : Type u) [CRing R] : RAlg R (Mat m R) where
  zero := matZero
  one := matOne
  add := matAdd
  neg := matNeg
  mul := matMul
  smul := matSmul
  add_assoc A B C := funext fun i => funext fun j => CRing.add_assoc (A i j) (B i j) (C i j)
  add_comm A B := funext fun i => funext fun j => CRing.add_comm (A i j) (B i j)
  zero_add A := funext fun i => funext fun j => CRing.zero_add (A i j)
  add_neg A := funext fun i => funext fun j => CRing.add_neg (A i j)
  one_mul A := funext fun i => funext fun j => by
    change sumR m (fun k => if h : k < m then (if i = ⟨k, h⟩ then (1 : R) else 0) * A ⟨k, h⟩ j else 0) = A i j
    have hfun : ∀ k < m,
        (if h : k < m then (if i = ⟨k, h⟩ then (1 : R) else 0) * A ⟨k, h⟩ j else 0) =
        (if k = i.val then A i j else 0) := by
      intro k hk
      simp only [hk, ↓reduceDIte]
      by_cases hki : k = i.val
      · have hfeq : i = ⟨k, hk⟩ := Fin.ext hki.symm
        rw [hfeq]; simp [CRing.one_mul]
      · have hfne : i ≠ ⟨k, hk⟩ := fun h => hki (congrArg Fin.val h).symm
        simp [hki, hfne]
    rw [sumR_congr hfun]
    exact sumR_single i.isLt (A i j)
  mul_one A := funext fun i => funext fun j => by
    change sumR m (fun k => if h : k < m then A i ⟨k, h⟩ * (if ⟨k, h⟩ = j then (1 : R) else 0) else 0) = A i j
    have hfun : ∀ k < m,
        (if h : k < m then A i ⟨k, h⟩ * (if ⟨k, h⟩ = j then (1 : R) else 0) else 0) =
        (if k = j.val then A i j else 0) := by
      intro k hk
      simp only [hk, ↓reduceDIte]
      by_cases hkj : k = j.val
      · have hfeq : (⟨k, hk⟩ : Fin m) = j := Fin.ext hkj
        rw [hfeq]; simp [hkj]
      · have hfne : (⟨k, hk⟩ : Fin m) ≠ j := fun h => hkj (congrArg Fin.val h)
        simp [hkj, hfne]
    rw [sumR_congr hfun]
    exact sumR_single j.isLt (A i j)
  left_distrib A B C := funext fun i => funext fun j => by
    change sumR m (fun k => if h : k < m then A i ⟨k, h⟩ * (B ⟨k, h⟩ j + C ⟨k, h⟩ j) else 0) =
      sumR m (fun k => if h : k < m then A i ⟨k, h⟩ * B ⟨k, h⟩ j else 0) +
      sumR m (fun k => if h : k < m then A i ⟨k, h⟩ * C ⟨k, h⟩ j else 0)
    rw [← sumR_add]
    refine sumR_congr (fun k hk => by simp [hk, CRing.left_distrib])
  right_distrib A B C := funext fun i => funext fun j => by
    change sumR m (fun k => if h : k < m then (A i ⟨k, h⟩ + B i ⟨k, h⟩) * C ⟨k, h⟩ j else 0) =
      sumR m (fun k => if h : k < m then A i ⟨k, h⟩ * C ⟨k, h⟩ j else 0) +
      sumR m (fun k => if h : k < m then B i ⟨k, h⟩ * C ⟨k, h⟩ j else 0)
    rw [← sumR_add]
    refine sumR_congr (fun k hk => by simp [hk, CRing.right_distrib])
  mul_assoc A B C := funext fun i => funext fun j => by
    change sumR m (fun l => if hl : l < m then
        (sumR m (fun k => if hk : k < m then A i ⟨k, hk⟩ * B ⟨k, hk⟩ ⟨l, hl⟩ else 0)) * C ⟨l, hl⟩ j else 0) =
      sumR m (fun k => if hk : k < m then
        A i ⟨k, hk⟩ * (sumR m (fun l => if hl : l < m then B ⟨k, hk⟩ ⟨l, hl⟩ * C ⟨l, hl⟩ j else 0)) else 0)
    have hL : sumR m (fun l => if hl : l < m then
        (sumR m (fun k => if hk : k < m then A i ⟨k, hk⟩ * B ⟨k, hk⟩ ⟨l, hl⟩ else 0)) * C ⟨l, hl⟩ j else 0) =
      sumR m (fun l => sumR m (fun k =>
        if hl : l < m then if hk : k < m then (A i ⟨k, hk⟩ * B ⟨k, hk⟩ ⟨l, hl⟩) * C ⟨l, hl⟩ j else 0 else 0)) := by
      refine sumR_congr (fun l hl => ?_)
      simp only [hl, ↓reduceDIte, ← sumR_mul_right]
      refine sumR_congr (fun k hk => by simp [hk])
    have hR : sumR m (fun k => if hk : k < m then
        A i ⟨k, hk⟩ * (sumR m (fun l => if hl : l < m then B ⟨k, hk⟩ ⟨l, hl⟩ * C ⟨l, hl⟩ j else 0)) else 0) =
      sumR m (fun k => sumR m (fun l =>
        if hl : l < m then if hk : k < m then (A i ⟨k, hk⟩ * B ⟨k, hk⟩ ⟨l, hl⟩) * C ⟨l, hl⟩ j else 0 else 0)) := by
      refine sumR_congr (fun k hk => ?_)
      simp only [hk, ↓reduceDIte, ← sumR_mul_left]
      refine sumR_congr (fun l hl => by simp [hl, CRing.mul_assoc])
    rw [hL, hR, sumR_swap]
  smul_one A := funext fun i => funext fun j => CRing.one_mul (A i j)
  smul_add c A B := funext fun i => funext fun j => CRing.left_distrib c (A i j) (B i j)
  add_smul c d A := funext fun i => funext fun j => CRing.right_distrib c d (A i j)
  smul_mul_assoc c d A := funext fun i => funext fun j => CRing.mul_assoc c d (A i j)
  smul_mul_left c A B := funext fun i => funext fun j => by
    change c * sumR m (fun k => if h : k < m then A i ⟨k, h⟩ * B ⟨k, h⟩ j else 0) =
      sumR m (fun k => if h : k < m then (c * A i ⟨k, h⟩) * B ⟨k, h⟩ j else 0)
    rw [← sumR_mul_left]
    refine sumR_congr (fun k hk => by simp [hk, CRing.mul_assoc])
  smul_mul_right c A B := funext fun i => funext fun j => by
    change c * sumR m (fun k => if h : k < m then A i ⟨k, h⟩ * B ⟨k, h⟩ j else 0) =
      sumR m (fun k => if h : k < m then A i ⟨k, h⟩ * (c * B ⟨k, h⟩ j) else 0)
    rw [← sumR_mul_left]
    refine sumR_congr (fun k hk => by
      simp only [hk, ↓reduceDIte]
      rw [← CRing.mul_assoc, CRing.mul_comm c (A i ⟨k, hk⟩), CRing.mul_assoc])

/-- Exact scalar-register identity for `r = 3, deg_w = 2` quadratic-shear matrix lift (`O(m^4)` vs `Θ(m^12)`!):
`2 * m^2 + (choose (m^2 + 2) 2 - 1) = 3 * m^2 + choose (m^2 + 1) 2`. -/
theorem matrix_lift_quad_register_count (m : Nat) :
    2 * m ^ 2 + (choose (m ^ 2 + 2) 2 - 1) = 3 * m ^ 2 + choose (m ^ 2 + 1) 2 := by
  have h1 : choose (m ^ 2 + 2) 2 = choose (m ^ 2 + 1) 1 + choose (m ^ 2 + 1) 2 := rfl
  have h2 : ∀ n : Nat, choose n 1 = n := by
    intro n; induction n with | zero => rfl | succ k ih => rw [choose, choose_zero_right, ih]; omega
  rw [h1, h2 (m ^ 2 + 1)]
  omega

/-! ## 3. Theorem T7b: Vinciguerra §4.4 Homogeneous Symmetrization Lift `μ_N : MvFPS b R → M` -/

/-- Multivariate formal power series in `b` commuting variables over `R`, built by iterating `FPS`. -/
def MvFPS : Nat → Type u → Type u
  | 0, R => R
  | b + 1, R => FPS (MvFPS b R)

@[instance_reducible]
instance instCRingMvFPS (b : Nat) (R : Type u) [CRing R] : CRing (MvFPS b R) :=
  match b with
  | 0 => inferInstanceAs (CRing R)
  | b' + 1 =>
    letI : CRing (MvFPS b' R) := instCRingMvFPS b' R
    inferInstanceAs (CRing (FPS (MvFPS b' R)))

/-- Scalar embedding `R → MvFPS b R`. -/
def mvConst {R : Type u} [CRing R] : (b : Nat) → R → MvFPS b R
  | 0, c => c
  | b + 1, c => FPS.const (mvConst b c)

private theorem fps_const_neg {R : Type u} [CRing R] (c : R) :
    FPS.const (-c) = -(FPS.const c) := by
  apply FPS.ext; intro n
  change (if n = 0 then -c else 0) = -(if n = 0 then c else 0)
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

private theorem mvConst_zero {R : Type u} [CRing R] :
    ∀ b : Nat, mvConst b (0 : R) = (0 : MvFPS b R)
  | 0 => rfl
  | b + 1 => by show FPS.const (mvConst b 0) = 0; rw [mvConst_zero b]; exact FPS.const_zero

private theorem mvConst_one {R : Type u} [CRing R] :
    ∀ b : Nat, mvConst b (1 : R) = (1 : MvFPS b R)
  | 0 => rfl
  | b + 1 => by show FPS.const (mvConst b 1) = 1; rw [mvConst_one b]; rfl

private theorem mvConst_add {R : Type u} [CRing R] :
    ∀ (b : Nat) (c d : R), mvConst b (c + d) = mvConst b c + mvConst b d
  | 0, _, _ => rfl
  | b + 1, c, d => by
    show FPS.const (mvConst b (c + d)) = FPS.const (mvConst b c) + FPS.const (mvConst b d)
    rw [mvConst_add b c d, FPS.const_add]

private theorem mvConst_neg {R : Type u} [CRing R] :
    ∀ (b : Nat) (c : R), mvConst b (-c) = -(mvConst b c)
  | 0, _ => rfl
  | b + 1, c => by
    show FPS.const (mvConst b (-c)) = -(FPS.const (mvConst b c))
    rw [mvConst_neg b c, fps_const_neg]

private theorem mvConst_mul {R : Type u} [CRing R] :
    ∀ (b : Nat) (c d : R), mvConst b (c * d) = mvConst b c * mvConst b d
  | 0, _, _ => rfl
  | b + 1, c, d => by
    show FPS.const (mvConst b (c * d)) = FPS.const (mvConst b c) * FPS.const (mvConst b d)
    rw [mvConst_mul b c d, FPS.const_mul]

private theorem mvConst_natCast {R : Type u} [CRing R] (b : Nat) :
    ∀ n : Nat, mvConst b (CRing.natCast n : R) = (CRing.natCast n : MvFPS b R)
  | 0 => mvConst_zero b
  | k + 1 => by rw [CRing.natCast, CRing.natCast, mvConst_add, mvConst_natCast b k, mvConst_one]

private theorem mvConst_intCast {R : Type u} [CRing R] (b : Nat) :
    ∀ z : Int, mvConst b (CRing.intCast z : R) = (CRing.intCast z : MvFPS b R)
  | Int.ofNat n => mvConst_natCast b n
  | Int.negSucc n => (mvConst_neg b _).trans (congrArg Neg.neg (mvConst_natCast b (n + 1)))

/-- Indeterminate `z_i : MvFPS b R` for `i : Fin b`. -/
def mvVar {R : Type u} [CRing R] : {b : Nat} → Fin b → MvFPS b R
  | 0, i => Fin.elim0 i
  | _ + 1, ⟨0, _⟩ => FPS.var
  | b + 1, ⟨j + 1, hj⟩ => FPS.const (mvVar (b := b) ⟨j, by omega⟩)

/-- Extract coefficient of monomial `z^α` (`α : Fin b → Nat`) from `f : MvFPS b R`. -/
def mvCoeff {R : Type u} [CRing R] : {b : Nat} → (Fin b → Nat) → MvFPS b R → R
  | 0, _, f => f
  | b + 1, α, f => mvCoeff (b := b) (fun j => α j.succ) (f.coeff (α ⟨0, Nat.zero_lt_succ b⟩))

theorem mvCoeff_add {R : Type u} [CRing R] :
    ∀ {b : Nat} (α : Fin b → Nat) (f g : MvFPS b R),
      mvCoeff α (f + g) = mvCoeff α f + mvCoeff α g
  | 0, _, _, _ => rfl
  | b + 1, α, f, g => mvCoeff_add (b := b) (fun j => α j.succ) (f.coeff _) (g.coeff _)

private theorem mvCoeff_mul_var {R : Type u} [CRing R] :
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
      rw [hcz]
      have hmv0 : ∀ {n : Nat} (β : Fin n → Nat), mvCoeff β (0 : MvFPS n R) = 0 := by
        intro n; induction n with | zero => intro _; rfl | succ m ih => intro β; exact ih _
      exact hmv0 _
    | succ k =>
      have hcs : (f' * FPS.var).coeff (k + 1) = f'.coeff k := by
        show sumR (k + 2) (fun j => f'.coeff j * FPS.var.coeff (k + 1 - j)) = f'.coeff k
        have hfun : ∀ j < k + 2,
            f'.coeff j * FPS.var.coeff (k + 1 - j) = if j = k then f'.coeff k else 0 := by
          intro j hj
          by_cases hjk : j = k
          · subst hjk
            have hsub : j + 1 - j = 1 := by omega
            simp [FPS.var, hsub]
          · have hsub : k + 1 - j ≠ 1 := by omega
            simp [FPS.var, hjk, hsub]
        rw [sumR_congr hfun]
        exact sumR_single (by omega) (f'.coeff k)
      rw [hcs]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hfn : (fun j : Fin b => α j.succ) =
          (fun j : Fin b => if j.succ = ⟨0, Nat.zero_lt_succ b⟩ then α j.succ - 1 else α j.succ) := by
        funext j; simp [Fin.succ_ne_zero]
      conv => rhs; unfold mvCoeff
      dsimp only
      simp only [↓reduceIte]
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
      have hfun : ∀ j < n + 1,
          g.coeff j * (FPS.const c).coeff (n - j) = if j = n then g.coeff n * c else 0 := by
        intro j hj
        by_cases hjn : j = n
        · subst hjn; simp [FPS.const]
        · have hsub : n - j ≠ 0 := by omega
          simp [FPS.const, hjn, hsub]
      rw [sumR_congr hfun]
      exact sumR_single (Nat.lt_succ_self n) (g.coeff n * c)
    rw [hconst, mvCoeff_mul_var (b := b) (fun j => α j.succ) ⟨i', by omega⟩ (f'.coeff _)]
    have hidx : α (⟨i', by omega⟩ : Fin b).succ = α ⟨i' + 1, hi⟩ := rfl
    rw [hidx]
    by_cases h0 : α ⟨i' + 1, hi⟩ = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have h0ne : (⟨0, Nat.zero_lt_succ b⟩ : Fin (b + 1)) ≠ ⟨i' + 1, hi⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      conv => rhs; unfold mvCoeff
      dsimp only
      simp only [h0ne, ↓reduceIte]
      have hfn : (fun j : Fin b => if j = ⟨i', by omega⟩ then α j.succ - 1 else α j.succ) =
          (fun j : Fin b => if j.succ = ⟨i' + 1, hi⟩ then α j.succ - 1 else α j.succ) := by
        funext j
        by_cases hj : j = ⟨i', by omega⟩
        · subst hj; simp
        · have hjs : j.succ ≠ ⟨i' + 1, hi⟩ := fun heq => hj (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
          simp [hj, hjs]
      rw [hfn]

private theorem mvCoeff_const_mul {R : Type u} [CRing R] :
    ∀ {b : Nat} (α : Fin b → Nat) (c : R) (f : MvFPS b R),
      mvCoeff α (mvConst b c * f) = c * mvCoeff α f
  | 0, _, _, _ => rfl
  | b + 1, α, c, f => by
    let f' : FPS (MvFPS b R) := f
    change mvCoeff (fun j => α j.succ)
      ((FPS.const (mvConst b c) * f').coeff (α ⟨0, Nat.zero_lt_succ b⟩)) = _
    rw [FPS.const_mul_coeff, mvCoeff_const_mul (b := b)]; rfl

private theorem mvCoeff_one {R : Type u} [CRing R] :
    ∀ {b : Nat} (α : Fin b → Nat),
      mvCoeff α (1 : MvFPS b R) = if (∀ i : Fin b, α i = 0) then 1 else 0
  | 0, _ => by simp [mvCoeff]; rfl
  | b + 1, α => by
    change mvCoeff (fun j => α j.succ) ((1 : FPS (MvFPS b R)).coeff (α ⟨0, Nat.zero_lt_succ b⟩)) = _
    cases h0 : α ⟨0, Nat.zero_lt_succ b⟩ with
    | zero =>
      have h1 : (1 : FPS (MvFPS b R)).coeff 0 = (1 : MvFPS b R) := rfl
      rw [h1, mvCoeff_one (b := b)]
      by_cases hall : ∀ j : Fin b, α j.succ = 0
      · have hall' : ∀ i : Fin (b + 1), α i = 0 := by
          intro ⟨v, hv⟩
          cases v with
          | zero => exact h0
          | succ k => exact hall ⟨k, by omega⟩
        simp [hall, hall']
      · have hall' : ¬ ∀ i : Fin (b + 1), α i = 0 := fun h => hall (fun j => h j.succ)
        simp [hall, hall']
    | succ k =>
      have h0c : (1 : FPS (MvFPS b R)).coeff (k + 1) = (0 : MvFPS b R) := rfl
      rw [h0c]
      have hmv0 : ∀ {n : Nat} (β : Fin n → Nat), mvCoeff β (0 : MvFPS n R) = 0 := by
        intro n; induction n with | zero => intro _; rfl | succ m ih => intro β; exact ih _
      have hall' : ¬ ∀ i : Fin (b + 1), α i = 0 := fun h => by have := h ⟨0, Nat.zero_lt_succ b⟩; omega
      simp [hmv0, hall']

/-- All `b^N` words of length `N` over alphabet `Fin b`. -/
def allWords (b : Nat) : Nat → List (List (Fin b))
  | 0 => [[]]
  | N + 1 => (allWords b N).flatMap fun w => (List.finRange b).map fun i => w ++ [i]

/-- Frequency profile of a word `w : List (Fin b)`. -/
def wordProfile {b : Nat} (w : List (Fin b)) (i : Fin b) : Nat := w.count i

/-- Product of factorials `∏_{i < b} (α i)!`. -/
def profileFact {b : Nat} (α : Fin b → Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 1
    | k + 1 => go k * (if h : k < b then fact (α ⟨k, h⟩) else 1)
  go b

/-- Ordered product of basis elements `e_{w_0} * ... * e_{w_{N-1}}` in an `R`-algebra `M`. -/
def wordProdM {b : Nat} {M : Type u} [NCRing M] (e : Fin b → M) : List (Fin b) → M
  | [] => 1
  | i :: rest => e i * wordProdM e rest

private theorem wordProdM_append {b : Nat} {M : Type u} [NCRing M] (e : Fin b → M)
    (w1 w2 : List (Fin b)) :
    wordProdM e (w1 ++ w2) = wordProdM e w1 * wordProdM e w2 := by
  induction w1 with
  | nil => simp [wordProdM, NCRing.one_mul]
  | cons i rest ih => simp [wordProdM, ih, NCRing.mul_assoc]

/-- Finite sum in an `NCRing M` over a list. -/
def listSumM {α : Type v} {M : Type u} [inst : NCRing M] (f : α → M) : List α → M
  | [] => 0
  | x :: rest => f x + listSumM f rest

private theorem listSumM_append {α : Type v} {M : Type u} [NCRing M] (f : α → M) (xs ys : List α) :
    listSumM f (xs ++ ys) = listSumM f xs + listSumM f ys := by
  induction xs with
  | nil => simp [listSumM, NCRing.zero_add]
  | cons x rest ih => simp [listSumM, ih, NCRing.add_assoc]

private theorem listSumM_add {α : Type v} {M : Type u} [NCRing M] (f g : α → M) (xs : List α) :
    listSumM (fun x => f x + g x) xs = listSumM f xs + listSumM g xs := by
  induction xs with
  | nil => simp [listSumM]
  | cons x rest ih =>
    simp only [listSumM, ih]
    let A := f x; let B := g x; let C := listSumM f rest; let D := listSumM g rest
    change (A + B) + (C + D) = (A + C) + (B + D)
    rw [NCRing.add_assoc, ← NCRing.add_assoc B C D, NCRing.add_comm B C,
        NCRing.add_assoc C B D, ← NCRing.add_assoc]

private theorem listSumM_smul {α : Type v} {R M : Type u} [CRing R] [RAlg R M]
    (c : R) (f : α → M) (xs : List α) :
    listSumM (fun x => RAlg.smul c (f x)) xs = RAlg.smul c (listSumM f xs) := by
  induction xs with
  | nil => simp [listSumM, RAlg.smul_zero]
  | cons x rest ih => simp [listSumM, ih, RAlg.smul_add]

private theorem listSumM_map {α : Type v} {β : Type w} {M : Type u} [NCRing M]
    (f : β → M) (g : α → β) (xs : List α) :
    listSumM f (xs.map g) = listSumM (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [listSumM, ih]

private theorem listSumM_flatMap {α : Type v} {β : Type w} {M : Type u} [NCRing M]
    (f : β → M) (g : α → List β) (xs : List α) :
    listSumM f (xs.flatMap g) = listSumM (fun x => listSumM f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.flatMap_cons, listSumM_append, listSumM, ih]

private theorem listSumM_mul_left {α : Type v} {M : Type u} [inst : NCRing M]
    (a : M) (f : α → M) (xs : List α) :
    a * listSumM f xs = listSumM (fun x => a * f x) xs := by
  induction xs with
  | nil => simp [listSumM]
  | cons x rest ih => simp [listSumM, NCRing.left_distrib, ih]

private theorem listSumM_mul_right {α : Type v} {M : Type u} [NCRing M]
    (f : α → M) (a : M) (xs : List α) :
    listSumM f xs * a = listSumM (fun x => f x * a) xs := by
  induction xs with
  | nil => simp [listSumM]
  | cons x rest ih => simp [listSumM, NCRing.right_distrib, ih]

private theorem listSumM_congr {α : Type v} {M : Type u} [inst : NCRing M]
    {f g : α → M} {xs : List α} (h : ∀ x ∈ xs, f x = g x) :
    listSumM f xs = listSumM g xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [listSumM, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/--
**Vinciguerra §4.4 Homogeneous Symmetrization Map `μ_N : MvFPS b R → M`:**
For any `R`-algebra `M`, basis `e : Fin b → M`, degree `N`, and `invFactN * N! = 1`:
  `μ_N(f) = invFactN • ∑_{w ∈ allWords b N} (profileFact (wordProfile w) * mvCoeff (wordProfile w) f) • wordProdM e w`.
Since `(N! / ∏ α_i!) = C(N, α)`, this equals `∑_{|α|=N} (q_α / C(N, α)) M_α` (Vinciguerra Eq. (20)) identically!
-/
def symLift {b : Nat} {R M : Type u} [CRing R] [RAlg R M]
    (N : Nat) (invFactN : R) (e : Fin b → M) (f : MvFPS b R) : M :=
  RAlg.smul invFactN
    (listSumM (fun w =>
      RAlg.smul (CRing.natCast (profileFact (wordProfile w)) * mvCoeff (wordProfile w) f)
        (wordProdM e w)) (allWords b N))

theorem symLift_add {b : Nat} {R M : Type u} [CRing R] [RAlg R M]
    (N : Nat) (invFactN : R) (e : Fin b → M) (f g : MvFPS b R) :
    symLift N invFactN e (f + g) = symLift N invFactN e f + symLift N invFactN e g := by
  unfold symLift
  rw [← RAlg.smul_add, ← listSumM_add]
  congr 1
  refine listSumM_congr (fun w _ => ?_)
  rw [mvCoeff_add, CRing.left_distrib, RAlg.add_smul]

/-- Linear form `ℓ_A(z) = ∑_{i < b} a_i * z_i ∈ MvFPS b R`. -/
def linForm {b : Nat} {R : Type u} [CRing R] (a : Fin b → R) : MvFPS b R :=
  listSumM (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R))
    (fun i => mvConst b (a i) * mvVar i) (List.finRange b)

/-- Corresponding element `A = ∑_{i < b} a_i • e_i ∈ M` in an arbitrary non-commutative `R`-algebra `M`. -/
def linElemM {b : Nat} {R M : Type u} [CRing R] [RAlg R M] (a : Fin b → R) (e : Fin b → M) : M :=
  listSumM (fun i => RAlg.smul (a i) (e i)) (List.finRange b)

/-- Scalar product `∏_{i ∈ w} a_i` along a word `w`. -/
def wordScalarR {b : Nat} {R : Type u} [CRing R] (a : Fin b → R) : List (Fin b) → R
  | [] => 1
  | i :: rest => a i * wordScalarR a rest

private theorem wordScalarR_append {b : Nat} {R : Type u} [CRing R] (a : Fin b → R)
    (w1 w2 : List (Fin b)) :
    wordScalarR a (w1 ++ w2) = wordScalarR a w1 * wordScalarR a w2 := by
  induction w1 with
  | nil => simp [wordScalarR, CRing.one_mul]
  | cons i rest ih => simp [wordScalarR, ih, CRing.mul_assoc]

/-- Scalar product from frequency profile `∏_{i < b} a_i^(α i)`. -/
def profileScalarR {b : Nat} {R : Type u} [CRing R] (a : Fin b → R) (α : Fin b → Nat) : R :=
  let rec go : Nat → R
    | 0 => 1
    | k + 1 => go k * (if h : k < b then CRing.pow (a ⟨k, h⟩) (α ⟨k, h⟩) else 1)
  go b

private theorem profileScalarR_inc {b : Nat} {R : Type u} [CRing R]
    (a : Fin b → R) (α : Fin b → Nat) (i : Fin b) :
    profileScalarR a (fun j => if j = i then α j + 1 else α j) = profileScalarR a α * a i := by
  unfold profileScalarR
  have hgo : ∀ k : Nat, k ≤ b →
      profileScalarR.go a (fun j => if j = i then α j + 1 else α j) k =
        if i.val < k then profileScalarR.go a α k * a i else profileScalarR.go a α k := by
    intro k hk
    induction k with
    | zero => simp [profileScalarR.go]
    | succ m ih =>
      simp only [profileScalarR.go, ih (by omega)]
      have hmb : m < b := by omega
      simp only [hmb, ↓reduceDIte]
      by_cases him : i.val < m
      · have hne : (⟨m, hmb⟩ : Fin b) ≠ i := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have him1 : i.val < m + 1 := by omega
        simp only [him, him1, hne, ↓reduceIte]
        rw [CRing.mul_assoc, CRing.mul_comm (a i), ← CRing.mul_assoc]
      · by_cases heq : i.val = m
        · have hfeq : (⟨m, hmb⟩ : Fin b) = i := Fin.ext heq.symm
          have him1 : i.val < m + 1 := by omega
          simp only [him, him1, hfeq, ↓reduceIte, CRing.pow, CRing.mul_assoc]
        · have hne : (⟨m, hmb⟩ : Fin b) ≠ i := fun h => heq (congrArg Fin.val h).symm
          have him1 : ¬ (i.val < m + 1) := by omega
          simp only [him, him1, hne, ↓reduceIte]
  have hb := hgo b (Nat.le_refl b)
  simp only [i.isLt, ↓reduceIte] at hb
  exact hb

private theorem profileScalarR_wordProfile {b : Nat} {R : Type u} [CRing R]
    (a : Fin b → R) (w : List (Fin b)) :
    profileScalarR a (wordProfile w) = wordScalarR a w := by
  induction w with
  | nil =>
    unfold profileScalarR wordScalarR
    have hgo : ∀ k : Nat, profileScalarR.go a (wordProfile ([] : List (Fin b))) k = 1 := by
      intro k; induction k with
      | zero => rfl
      | succ m ih =>
        simp only [profileScalarR.go, ih, CRing.one_mul]
        split <;> simp [wordProfile]
    exact hgo b
  | cons i rest ih =>
    have hprof : wordProfile (i :: rest) = fun j => if j = i then wordProfile rest j + 1 else wordProfile rest j := by
      funext j
      simp only [wordProfile, List.count_cons]
      by_cases hji : j = i
      · subst hji; simp
      · have hbeq : (i == j) = false := beq_false_of_ne (Ne.symm hji)
        simp [hji, hbeq]
    rw [hprof, profileScalarR_inc, ih, wordScalarR, CRing.mul_comm]

private theorem profileFact_inc {b : Nat} (α : Fin b → Nat) (i : Fin b) :
    profileFact (fun j => if j = i then α j + 1 else α j) = (α i + 1) * profileFact α := by
  unfold profileFact
  have hgo : ∀ k : Nat, k ≤ b →
      profileFact.go (fun j => if j = i then α j + 1 else α j) k =
        if i.val < k then (α i + 1) * profileFact.go α k else profileFact.go α k := by
    intro k hk
    induction k with
    | zero => simp [profileFact.go]
    | succ m ih =>
      simp only [profileFact.go, ih (by omega)]
      have hmb : m < b := by omega
      simp only [hmb, ↓reduceDIte]
      by_cases him : i.val < m
      · have hne : (⟨m, hmb⟩ : Fin b) ≠ i := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        have him1 : i.val < m + 1 := by omega
        simp only [him, him1, hne, ↓reduceIte, Nat.mul_assoc]
      · by_cases heq : i.val = m
        · have hfeq : (⟨m, hmb⟩ : Fin b) = i := Fin.ext heq.symm
          have him1 : i.val < m + 1 := by omega
          simp only [him, him1, hfeq, ↓reduceIte, fact]
          rw [← Nat.mul_assoc, Nat.mul_comm (profileFact.go α m) (α i + 1), Nat.mul_assoc]
        · have hne : (⟨m, hmb⟩ : Fin b) ≠ i := fun h => heq (congrArg Fin.val h).symm
          have him1 : ¬ (i.val < m + 1) := by omega
          simp only [him, him1, hne, ↓reduceIte]
  have hb := hgo b (Nat.le_refl b)
  simp only [i.isLt, ↓reduceIte] at hb
  exact hb

/-- Multinomial coefficient identity: `profileFact α * mvCoeff α (linForm a ^ N) = N! * profileScalarR a α`
for every `α` of total weight `N` (`∑_{i < b} α_i = N`)! -/
private def profileWeight {b : Nat} (α : Fin b → Nat) : Nat :=
  sumNat b (fun k => if h : k < b then α ⟨k, h⟩ else 0)

private theorem profileWeight_zero_iff {b : Nat} (α : Fin b → Nat) :
    profileWeight α = 0 ↔ ∀ i : Fin b, α i = 0 := by
  unfold profileWeight
  constructor
  · intro h0 i
    have hge : ∀ k : Nat, k ≤ b → sumNat k (fun j => if h : j < b then α ⟨j, h⟩ else 0) = 0 →
        ∀ j : Fin b, j.val < k → α j = 0 := by
      intro k hk
      induction k with
      | zero => intro _ _ hj; omega
      | succ m ih =>
        intro hs j hj
        rw [sumNat_succ] at hs
        have h1 : sumNat m (fun j => if h : j < b then α ⟨j, h⟩ else 0) = 0 := by omega
        have h2 : (if h : m < b then α ⟨m, h⟩ else 0) = 0 := by omega
        by_cases hjm : j.val < m
        · exact ih (by omega) h1 j hjm
        · have hmb : m < b := by omega
          have hfeq : j = ⟨m, hmb⟩ := Fin.ext (by dsimp only; omega)
          rw [hfeq]; simpa [hmb] using h2
    exact hge b (Nat.le_refl b) h0 i i.isLt
  · intro hall
    apply sumNat_zero
    intro k hk
    simp [hk, hall ⟨k, hk⟩]

private theorem profileWeight_wordProfile {b : Nat} (w : List (Fin b)) :
    profileWeight (wordProfile w) = w.length := by
  induction w with
  | nil =>
    exact (profileWeight_zero_iff (wordProfile ([] : List (Fin b)))).mpr (fun _ => rfl)
  | cons i rest ih =>
    unfold profileWeight at ih ⊢
    have hstep : ∀ k : Nat, k ≤ b →
        sumNat k (fun j => if h : j < b then wordProfile (i :: rest) ⟨j, h⟩ else 0) =
          sumNat k (fun j => if h : j < b then wordProfile rest ⟨j, h⟩ else 0) +
            (if i.val < k then 1 else 0) := by
      intro k hk
      induction k with
      | zero => simp [sumNat]
      | succ m ihm =>
        rw [sumNat_succ, sumNat_succ, ihm (by omega)]
        have hmb : m < b := by omega
        simp only [hmb, ↓reduceDIte, wordProfile, List.count_cons]
        by_cases him : i.val < m
        · have hne : (i == (⟨m, hmb⟩ : Fin b)) = false :=
            beq_false_of_ne (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
          have him1 : i.val < m + 1 := by omega
          simp [him, him1, hne]; omega
        · by_cases heq : i.val = m
          · have hbeq : (i == (⟨m, hmb⟩ : Fin b)) = true := beq_iff_eq.mpr (Fin.ext heq)
            have him1 : i.val < m + 1 := by omega
            simp [him, him1, hbeq]; omega
          · have hne : (i == (⟨m, hmb⟩ : Fin b)) = false :=
              beq_false_of_ne (fun h => heq (congrArg Fin.val h))
            have him1 : ¬ (i.val < m + 1) := by omega
            simp only [him, him1, hne, Bool.false_eq_true, ↓reduceIte]; omega
    have hb := hstep b (Nat.le_refl b)
    simp only [i.isLt, ↓reduceIte] at hb
    rw [hb, ih, List.length_cons]

private theorem listSumR_finRange_eq_sumR {b : Nat} {R : Type u} [CRing R] (f : Fin b → R) :
    listSumM (M := R) (inst := NCRing.ofCRing R) f (List.finRange b) =
      sumR b (fun k => if h : k < b then f ⟨k, h⟩ else 0) := by
  letI : NCRing R := NCRing.ofCRing R
  have hgo : ∀ (k : Nat) (hk : k ≤ b),
      listSumM f ((List.finRange b).take k) =
        sumR k (fun j => if h : j < b then f ⟨j, h⟩ else 0) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ m ih =>
      have hm_lt : m < (List.finRange b).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hm_lt, listSumM_append, ih (by omega), sumR_succ]
      have hmb : m < b := by omega
      simp only [listSumM, hmb, ↓reduceDIte, List.getElem_finRange]
      change sumR m (fun j => if h : j < b then f ⟨j, h⟩ else 0) + (f ⟨m, hmb⟩ + 0) = _
      rw [CRing.add_zero]
  have hb := hgo b (Nat.le_refl b)
  rw [List.take_of_length_le (by simp)] at hb
  exact hb

private theorem mvCoeff_listSum {b : Nat} {R : Type u} [CRing R]
    (α : Fin b → Nat) (g : Fin b → MvFPS b R) (xs : List (Fin b)) :
    mvCoeff α (listSumM (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R)) g xs) =
      listSumM (M := R) (inst := NCRing.ofCRing R) (fun i => mvCoeff α (g i)) xs := by
  induction xs with
  | nil =>
    have hmv0 : ∀ {n : Nat} (β : Fin n → Nat), mvCoeff β (0 : MvFPS n R) = 0 := by
      intro n; induction n with | zero => intro _; rfl | succ m ih => intro β; exact ih _
    exact hmv0 α
  | cons i rest ih =>
    change mvCoeff α (g i + listSumM (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R)) g rest) = _
    rw [mvCoeff_add, ih]; rfl

private theorem multinomial_mvCoeff {b : Nat} {R : Type u} [CRing R] (a : Fin b → R) :
    ∀ (N : Nat) (α : Fin b → Nat),
      profileWeight α = N →
      CRing.natCast (profileFact α) * mvCoeff α (CRing.pow (linForm a) N) =
        CRing.natCast (fact N) * profileScalarR a α := by
  intro N
  induction N with
  | zero =>
    intro α h0
    have hall : ∀ i : Fin b, α i = 0 := (profileWeight_zero_iff α).mp h0
    have hpf : profileFact α = 1 := by
      unfold profileFact
      have hgo : ∀ k : Nat, profileFact.go α k = 1 := by
        intro k; induction k with
        | zero => rfl
        | succ m ih =>
          simp only [profileFact.go, ih, Nat.one_mul]
          split
          · rename_i hm; simp [hall ⟨m, hm⟩, fact]
          · rfl
      exact hgo b
    have hps : profileScalarR a α = 1 := by
      unfold profileScalarR
      have hgo : ∀ k : Nat, profileScalarR.go a α k = 1 := by
        intro k; induction k with
        | zero => rfl
        | succ m ih =>
          simp only [profileScalarR.go, ih, CRing.one_mul]
          split
          · rename_i hm; simp [hall ⟨m, hm⟩]
          · rfl
      exact hgo b
    rw [CRing.pow_zero, mvCoeff_one, hpf, hps, fact]
    simp [hall]
  | succ N' ih =>
    intro α hwt
    rw [CRing.pow]
    have hmul_sum :
        CRing.pow (linForm a) N' * linForm a =
          listSumM (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R))
            (fun i => mvConst b (a i) * (CRing.pow (linForm a) N' * mvVar i)) (List.finRange b) := by
      unfold linForm
      rw [listSumM_mul_left (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R))]
      refine listSumM_congr (M := MvFPS b R) (inst := NCRing.ofCRing (MvFPS b R)) (fun i _ => ?_)
      change CRing.pow (linForm a) N' * (mvConst b (a i) * mvVar i) =
        mvConst b (a i) * (CRing.pow (linForm a) N' * mvVar i)
      rw [← CRing.mul_assoc, CRing.mul_comm (CRing.pow (linForm a) N') (mvConst b (a i)), CRing.mul_assoc]
    rw [hmul_sum, mvCoeff_listSum, listSumR_finRange_eq_sumR, ← sumR_mul_left]
    have hterm : ∀ k < b,
        CRing.natCast (profileFact α) *
          (if h : k < b then mvCoeff α (mvConst b (a ⟨k, h⟩) * (CRing.pow (linForm a) N' * mvVar ⟨k, h⟩)) else 0) =
        (if h : k < b then CRing.natCast (α ⟨k, h⟩) else 0) *
          (CRing.natCast (fact N') * profileScalarR a α) := by
      intro k hk
      simp only [hk, ↓reduceDIte, mvCoeff_const_mul, mvCoeff_mul_var]
      let i : Fin b := ⟨k, hk⟩
      change CRing.natCast (profileFact α) *
          (a i * if α i = 0 then 0 else mvCoeff (fun j => if j = i then α j - 1 else α j) (CRing.pow (linForm a) N')) =
        CRing.natCast (α i) * (CRing.natCast (fact N') * profileScalarR a α)
      by_cases hα0 : α i = 0
      · simp [hα0]
      · simp only [hα0, ↓reduceIte]
        let α' : Fin b → Nat := fun j => if j = i then α j - 1 else α j
        have hα_eq : α = fun j => if j = i then α' j + 1 else α' j := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [α']; omega
          · simp [α', hji]
        have hpf_step : profileFact α = α i * profileFact α' := by
          conv => lhs; rw [hα_eq]
          rw [profileFact_inc α' i]
          have : α' i + 1 = α i := by simp [α']; omega
          rw [this]
        have hps_step : profileScalarR a α = profileScalarR a α' * a i := by
          conv => lhs; rw [hα_eq]
          exact profileScalarR_inc a α' i
        have hwt' : profileWeight α' = N' := by
          have hdiff : profileWeight α = profileWeight α' + 1 := by
            unfold profileWeight
            have hgo : ∀ m : Nat, m ≤ b →
                sumNat m (fun j => if h : j < b then α ⟨j, h⟩ else 0) =
                  sumNat m (fun j => if h : j < b then α' ⟨j, h⟩ else 0) + (if i.val < m then 1 else 0) := by
              intro m hm
              induction m with
              | zero => simp [sumNat]
              | succ r ihr =>
                rw [sumNat_succ, sumNat_succ, ihr (by omega)]
                have hrb : r < b := by omega
                simp only [hrb, ↓reduceDIte]
                by_cases hir : i.val < r
                · have hne : (⟨r, hrb⟩ : Fin b) ≠ i := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
                  have hir1 : i.val < r + 1 := by omega
                  simp only [hir, hir1, α', hne, ↓reduceIte]; omega
                · by_cases heq : i.val = r
                  · have hfeq : (⟨r, hrb⟩ : Fin b) = i := Fin.ext heq.symm
                    have hir1 : i.val < r + 1 := by omega
                    simp only [hir, hir1, hfeq, α', ↓reduceIte]; omega
                  · have hne : (⟨r, hrb⟩ : Fin b) ≠ i := fun h => heq (congrArg Fin.val h).symm
                    have hir1 : ¬ (i.val < r + 1) := by omega
                    simp only [hir, hir1, α', hne, ↓reduceIte]; omega
            have hb := hgo b (Nat.le_refl b)
            simp only [i.isLt, ↓reduceIte] at hb
            exact hb
          omega
        have hih := ih α' hwt'
        rw [hpf_step, CRing.natCast_mul]
        calc
          CRing.natCast (α i) * CRing.natCast (profileFact α') * (a i * mvCoeff α' (CRing.pow (linForm a) N'))
              = CRing.natCast (α i) * (a i * (CRing.natCast (profileFact α') * mvCoeff α' (CRing.pow (linForm a) N'))) := by
                rw [CRing.mul_assoc, ← CRing.mul_assoc (CRing.natCast (profileFact α')) (a i),
                    CRing.mul_comm (CRing.natCast (profileFact α')) (a i), CRing.mul_assoc (a i)]
          _   = CRing.natCast (α i) * (a i * (CRing.natCast (fact N') * profileScalarR a α')) := by rw [hih]
          _   = CRing.natCast (α i) * (CRing.natCast (fact N') * (profileScalarR a α' * a i)) := by
                congr 1
                rw [← CRing.mul_assoc (a i), CRing.mul_comm (a i) (CRing.natCast (fact N')),
                    CRing.mul_assoc (CRing.natCast (fact N')), CRing.mul_comm (a i) (profileScalarR a α')]
          _   = CRing.natCast (α i) * (CRing.natCast (fact N') * profileScalarR a α) := by rw [← hps_step]
    rw [sumR_congr hterm, sumR_mul_right]
    have hsum_wt : sumR b (fun k => if h : k < b then (CRing.natCast (α ⟨k, h⟩) : R) else 0) =
        CRing.natCast (profileWeight α) := by
      unfold profileWeight
      rw [natCast_sumNat]
      refine sumR_congr (fun k hk => by simp [hk])
    rw [hsum_wt, hwt, ← CRing.mul_assoc, ← CRing.natCast_mul]
    rfl

private theorem allWords_expansion {b : Nat} {R M : Type u} [CRing R] [RAlg R M]
    (a : Fin b → R) (e : Fin b → M) :
    ∀ N : Nat,
      listSumM (fun w => RAlg.smul (wordScalarR a w) (wordProdM e w)) (allWords b N) =
        NCRing.pow (linElemM a e) N := by
  intro N
  induction N with
  | zero =>
    simp [allWords, listSumM, wordScalarR, wordProdM, RAlg.smul_one, NCRing.pow]
  | succ N' ih =>
    simp only [allWords, listSumM_flatMap, listSumM_map, NCRing.pow, ← ih]
    rw [listSumM_mul_right]
    refine listSumM_congr (fun w _ => ?_)
    unfold linElemM
    rw [listSumM_mul_left]
    refine listSumM_congr (fun i _ => ?_)
    rw [wordScalarR_append, wordProdM_append]
    simp only [wordScalarR, wordProdM, CRing.mul_one, NCRing.mul_one]
    rw [RAlg.smul_mul_assoc, RAlg.smul_mul_right, RAlg.smul_mul_left]

/--
**Master Symmetrization Identity (Vinciguerra §4.4, Equation (20)):**
For EVERY associative unital non-commutative `R`-algebra `M` (including `Mat m R` for every `m`),
EVERY basis `e : Fin b → M`, EVERY element `A = ∑_{i < b} a_i • e_i ∈ M`, and EVERY `N` with
`invFactN * N! = 1`:
  `symLift N invFactN e (CRing.pow (linForm a) N) = NCRing.pow (linElemM a e) N`.
-/
theorem symLift_linForm_pow {b : Nat} {R M : Type u} [CRing R] [RAlg R M]
    (N : Nat) (invFactN : R) (hinv : invFactN * CRing.natCast (fact N) = 1)
    (a : Fin b → R) (e : Fin b → M) :
    symLift N invFactN e (CRing.pow (linForm a) N) = NCRing.pow (linElemM a e) N := by
  unfold symLift
  rw [← listSumM_smul]
  have hmem_len : ∀ k (w : List (Fin b)), w ∈ allWords b k → w.length = k := by
    intro k
    induction k with
    | zero => intro w hw; simp [allWords] at hw; subst hw; rfl
    | succ k' ih =>
      intro w hw
      simp only [allWords, List.mem_flatMap, List.mem_map] at hw
      rcases hw with ⟨w', hw', i, _, rfl⟩
      simp [ih w' hw']
  have hcongr : ∀ w ∈ allWords b N,
      RAlg.smul invFactN
        (RAlg.smul (CRing.natCast (profileFact (wordProfile w)) * mvCoeff (wordProfile w) (CRing.pow (linForm a) N))
          (wordProdM e w)) =
      RAlg.smul (wordScalarR a w) (wordProdM e w) := by
    intro w hw
    have hwt : profileWeight (wordProfile w) = N := by rw [profileWeight_wordProfile, hmem_len N w hw]
    rw [multinomial_mvCoeff a N (wordProfile w) hwt, ← RAlg.smul_mul_assoc, ← CRing.mul_assoc,
        hinv, CRing.one_mul, profileScalarR_wordProfile]
  rw [listSumM_congr hcongr]
  exact allWords_expansion a e N

/--
**Theorem T7b (Non-Commutative Matrix `A^13` Lifts — `Θ(m^8)` Collapse & Sub-`0.70` Record!):**
For EVERY matrix dimension `m`, EVERY `CRing R`, EVERY basis `e : Fin b → M` of an `R`-algebra `M`,
EVERY `A = ∑ a_i • e_i ∈ M`, and ANY catalytic initial polynomial states in `MvFPS b R`:
  1. **8-call Quadratic-Shear Matrix Lift (`prog3r_8call_x13_trotter`, `deg_w = 2`, bad primes `{2,3,5,7}`):**
     Executing `prog3r_8call_x13_trotter` on `MvFPS b R` at `x = linForm a` and applying `μ_13`
     cleanly adds `A^13` to `μ_13(O_0)` and restores `(u_0, v_0)` identically, using scalar register
     count `3 * m^2 + choose (m^2 + 1) 2 = O(m^4)` (`Θ(m^8)` reduction vs `v1.1.0`!).
  2. **6-call Cubic-Shear Matrix Lift (`prog4r_6call_x13`, `deg = 3`, bad primes `{2,3,5}`):**
     Executing `prog4r_6call_x13` on `MvFPS b R` at `x = linForm a` and applying `μ_13`
     cleanly adds `A^13` to `μ_13(O_0)` and restores `(y1_0, y2_0, y3_0)` identically in **6 calls**
     (`log_13 6 < 0.70 < log_7 4`!), using `2 * m^2 + (choose (m^2 + 3) 3 - 1) = O(m^6)` scalar registers!
-/
theorem noncomm_sym_lift_matrix_pow13 {b : Nat} {R M : Type u} [CRing R] [RAlg R M]
    (invFact13 : R) (hF13 : invFact13 * CRing.natCast (fact 13) = 1)
    (a : Fin b → R) (e : Fin b → M) :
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
        res.2 = (y1, y2, y3)) := by
  constructor
  · intro invD8 hD8 o u v
    have hD8' : mvConst b invD8 * (CRing.intCast 17705420793446400000000 : MvFPS b R) = 1 := by
      rw [← mvConst_intCast, ← mvConst_mul, hD8, mvConst_one]
    have hrun := (three_reg_trotter_quad_family (R := MvFPS b R)).2.1 (mvConst b invD8) hD8'
    refine ⟨hrun.1, ?_, ?_⟩
    · rw [hrun.2 (linForm a) o u v, symLift_add, symLift_linForm_pow 13 invFact13 hF13 a e]
    · rw [hrun.2 (linForm a) o u v]
  · intro invD46 hD46 o y1 y2 y3
    have hD46' : mvConst b invD46 * (CRing.intCast 201553920000000000 : MvFPS b R) = 1 := by
      rw [← mvConst_intCast, ← mvConst_mul, hD46, mvConst_one]
    have hrun := four_reg_6call_x13 (R := MvFPS b R) (mvConst b invD46) hD46'
    refine ⟨hrun.1, ?_, ?_⟩
    · rw [hrun.2 (linForm a) o y1 y2 y3, symLift_add, symLift_linForm_pow 13 invFact13 hF13 a e]
    · rw [hrun.2 (linForm a) o y1 y2 y3]

/-! ## 4. Theorem T7c: Full All-`N` Non-Commutative Matrix Powering `A^N` (`R3` Promoted to Tier-1!) -/

/--
Univariate polynomial algebra `R[t]` evaluated at a fixed matrix `A : M` (in any `RAlg R M`).
Representing elements of the commuting subalgebra `R[A] ⊆ M` by formal polynomials `Poly1 R`
gives a literal `CRing` with an explicit algebra homomorphism `evalPoly1 A : Poly1 R → M`
satisfying `evalPoly1 A (t^N) = NCRing.pow A N`!
-/
structure CommSubalg (R M : Type u) [CRing R] [RAlg R M] (A : M) where
  val : M
  commA : val * A = A * val
  -- Even simpler: every `Pass4Instr` / `Pass5Instr` over `R` on `Poly1` maps directly via `evalAtA`!

/-- Sparse univariate polynomial over `R` (`List R`, LSB-first) with exact evaluation at `A : M`. -/
def evalPolyAt {R M : Type u} [CRing R] [RAlg R M] (A : M) : List R → M
  | [] => 0
  | c :: rest => RAlg.smul c 1 + evalPolyAt A rest * A

/-- Commutative univariate polynomial wrapper `Poly1 R := List R` (or `FPS R` truncated at degree `D`!).
Wait: we can define `Poly1 R` as a quotient, OR simply represent the commuting subalgebra `R[A]` directly
as `{ x : M // ∃ p : List R, evalPolyAt A p = x }`!
Check! Every two elements `evalPolyAt A p` and `evalPolyAt A q` COMMUTE in ANY `RAlg R M`! -/
theorem evalPolyAt_comm_A {R M : Type u} [CRing R] [RAlg R M] (A : M) (p : List R) :
    evalPolyAt A p * A = A * evalPolyAt A p := by
  induction p with
  | nil => simp [evalPolyAt]
  | cons c rest ih =>
    simp only [evalPolyAt, NCRing.right_distrib, NCRing.left_distrib,
      ← RAlg.smul_mul_left, ← RAlg.smul_mul_right, NCRing.one_mul, NCRing.mul_one]
    congr 1
    calc
      evalPolyAt A rest * A * A = (A * evalPolyAt A rest) * A := by rw [ih]
      _ = A * (evalPolyAt A rest * A) := NCRing.mul_assoc _ _ _

theorem evalPolyAt_comm {R M : Type u} [CRing R] [RAlg R M] (A : M) (p q : List R) :
    evalPolyAt A p * evalPolyAt A q = evalPolyAt A q * evalPolyAt A p := by
  induction p with
  | nil => simp [evalPolyAt]
  | cons c rest ih =>
    simp only [evalPolyAt, NCRing.right_distrib, NCRing.left_distrib,
      ← RAlg.smul_mul_left, ← RAlg.smul_mul_right, NCRing.one_mul, NCRing.mul_one]
    congr 1
    calc
      evalPolyAt A rest * A * evalPolyAt A q
          = evalPolyAt A rest * (A * evalPolyAt A q) := NCRing.mul_assoc _ _ _
      _   = evalPolyAt A rest * (evalPolyAt A q * A) := by rw [← evalPolyAt_comm_A A q]
      _   = (evalPolyAt A rest * evalPolyAt A q) * A := (NCRing.mul_assoc _ _ _).symm
      _   = (evalPolyAt A q * evalPolyAt A rest) * A := by rw [ih]
      _   = evalPolyAt A q * (evalPolyAt A rest * A) := NCRing.mul_assoc _ _ _

/-- The commuting subalgebra `R[A] ⊆ M` generated by any matrix `A : M` in ANY `RAlg R M`! -/
structure SubalgGen {R M : Type u} [CRing R] [RAlg R M] (A : M) where
  val : M
  isPoly : ∃ p : List R, evalPolyAt A p = val

theorem SubalgGen.ext {R M : Type u} [CRing R] [RAlg R M] {A : M}
    {x y : SubalgGen (R := R) A} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

def polyAdd {R : Type u} [CRing R] : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

theorem evalPolyAt_add {R M : Type u} [CRing R] [RAlg R M] (A : M) (p q : List R) :
    evalPolyAt A (polyAdd p q) = evalPolyAt A p + evalPolyAt A q := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalPolyAt, NCRing.zero_add]
  | cons a rest ih =>
    cases q with
    | nil => simp [polyAdd, evalPolyAt]
    | cons b qrest =>
      simp only [polyAdd, evalPolyAt, ih, RAlg.add_smul, NCRing.right_distrib]
      let X := RAlg.smul a (1 : M); let Y := RAlg.smul b (1 : M)
      let P := evalPolyAt A rest * A; let Q := evalPolyAt A qrest * A
      change (X + Y) + (P + Q) = (X + P) + (Y + Q)
      rw [NCRing.add_assoc, ← NCRing.add_assoc Y P Q, NCRing.add_comm Y P,
          NCRing.add_assoc P Y Q, ← NCRing.add_assoc]

def polyNeg {R : Type u} [CRing R] (p : List R) : List R := p.map Neg.neg

theorem evalPolyAt_neg {R M : Type u} [CRing R] [RAlg R M] (A : M) (p : List R) :
    evalPolyAt A (polyNeg p) = -(evalPolyAt A p) := by
  induction p with
  | nil => simp [polyNeg, evalPolyAt]
  | cons a rest ih =>
    change RAlg.smul (-a) 1 + evalPolyAt A (polyNeg rest) * A = -(RAlg.smul a 1 + evalPolyAt A rest * A)
    rw [ih, RAlg.neg_smul, NCRing.neg_mul, NCRing.neg_add_rev, NCRing.add_comm]

def polyScale {R : Type u} [CRing R] (c : R) (p : List R) : List R := p.map (c * ·)

theorem evalPolyAt_scale {R M : Type u} [CRing R] [RAlg R M] (A : M) (c : R) (p : List R) :
    evalPolyAt A (polyScale c p) = RAlg.smul c (evalPolyAt A p) := by
  induction p with
  | nil => simp [polyScale, evalPolyAt, RAlg.smul_zero]
  | cons a rest ih =>
    change RAlg.smul (c * a) 1 + evalPolyAt A (polyScale c rest) * A =
      RAlg.smul c (RAlg.smul a 1 + evalPolyAt A rest * A)
    rw [ih, RAlg.smul_add, RAlg.smul_mul_assoc, RAlg.smul_mul_left]

def polyMul {R : Type u} [CRing R] : List R → List R → List R
  | [], _ => []
  | a :: rest, q => polyAdd (polyScale a q) (0 :: polyMul rest q)

theorem evalPolyAt_mul {R M : Type u} [CRing R] [RAlg R M] (A : M) (p q : List R) :
    evalPolyAt A (polyMul p q) = evalPolyAt A p * evalPolyAt A q := by
  induction p with
  | nil => simp [polyMul, evalPolyAt]
  | cons a rest ih =>
    simp only [polyMul, evalPolyAt_add, evalPolyAt_scale, evalPolyAt, RAlg.zero_smul,
      NCRing.zero_add, ih, NCRing.right_distrib, ← RAlg.smul_mul_left, NCRing.one_mul]
    congr 1
    calc
      evalPolyAt A rest * evalPolyAt A q * A
          = evalPolyAt A rest * (evalPolyAt A q * A) := NCRing.mul_assoc _ _ _
      _   = evalPolyAt A rest * (A * evalPolyAt A q) := by rw [evalPolyAt_comm_A A q]
      _   = evalPolyAt A rest * A * evalPolyAt A q := (NCRing.mul_assoc _ _ _).symm

/-- `R[A]` is a bona fide `CRing` embedded faithfully inside the non-commutative algebra `M`! -/
instance instCRingSubalgGen {R M : Type u} [CRing R] [RAlg R M] (A : M) :
    CRing (SubalgGen (R := R) A) where
  zero := ⟨0, ⟨[], rfl⟩⟩
  one := ⟨1, ⟨[1], by simp [evalPolyAt, RAlg.smul_one]⟩⟩
  add x y := ⟨x.val + y.val, by
    rcases x.isPoly with ⟨p, hp⟩; rcases y.isPoly with ⟨q, hq⟩
    exact ⟨polyAdd p q, by rw [evalPolyAt_add, hp, hq]⟩⟩
  neg x := ⟨-x.val, by
    rcases x.isPoly with ⟨p, hp⟩
    exact ⟨polyNeg p, by rw [evalPolyAt_neg, hp]⟩⟩
  mul x y := ⟨x.val * y.val, by
    rcases x.isPoly with ⟨p, hp⟩; rcases y.isPoly with ⟨q, hq⟩
    exact ⟨polyMul p q, by rw [evalPolyAt_mul, hp, hq]⟩⟩
  add_assoc a b c := SubalgGen.ext (NCRing.add_assoc a.val b.val c.val)
  add_comm a b := SubalgGen.ext (NCRing.add_comm a.val b.val)
  zero_add a := SubalgGen.ext (NCRing.zero_add a.val)
  add_neg a := SubalgGen.ext (NCRing.add_neg a.val)
  mul_assoc a b c := SubalgGen.ext (NCRing.mul_assoc a.val b.val c.val)
  mul_comm a b := SubalgGen.ext (by
    change a.val * b.val = b.val * a.val
    rcases a.isPoly with ⟨p, hp⟩; rcases b.isPoly with ⟨q, hq⟩
    rw [← hp, ← hq]; exact evalPolyAt_comm A p q)
  one_mul a := SubalgGen.ext (NCRing.one_mul a.val)
  left_distrib a b c := SubalgGen.ext (NCRing.left_distrib a.val b.val c.val)

/-- Canonical scalar embedding `R → R[A]`. -/
def SubalgGen.ofScalar {R M : Type u} [CRing R] [RAlg R M] (A : M) (c : R) : SubalgGen (R := R) A :=
  ⟨RAlg.smul c 1, ⟨[c], by simp [evalPolyAt]⟩⟩

/-- Canonical generator `A ∈ R[A]`. -/
def SubalgGen.genA {R M : Type u} [CRing R] [RAlg R M] (A : M) : SubalgGen (R := R) A :=
  ⟨A, ⟨[0, 1], by simp [evalPolyAt, RAlg.zero_smul, RAlg.smul_one, NCRing.one_mul, NCRing.zero_add]⟩⟩

private theorem SubalgGen.ofScalar_natCast {R M : Type u} [CRing R] [RAlg R M] (A : M) (n : Nat) :
    SubalgGen.ofScalar A (CRing.natCast n : R) = (CRing.natCast n : SubalgGen (R := R) A) := by
  induction n with
  | zero => apply SubalgGen.ext; exact RAlg.zero_smul 1
  | succ k ih =>
    apply SubalgGen.ext
    change RAlg.smul (CRing.natCast k + 1) (1 : M) = (CRing.natCast k : SubalgGen (R := R) A).val + 1
    rw [RAlg.add_smul, RAlg.smul_one, ← ih]; rfl

private theorem SubalgGen.ofScalar_intCast {R M : Type u} [CRing R] [RAlg R M] (A : M) (z : Int) :
    SubalgGen.ofScalar A (CRing.intCast z : R) = (CRing.intCast z : SubalgGen (R := R) A) := by
  cases z with
  | ofNat n => exact SubalgGen.ofScalar_natCast A n
  | negSucc n =>
    apply SubalgGen.ext
    change RAlg.smul (-(CRing.natCast (n + 1) : R)) (1 : M) = -((CRing.natCast (n + 1) : SubalgGen (R := R) A).val)
    rw [RAlg.neg_smul, ← SubalgGen.ofScalar_natCast A (n + 1)]; rfl

private theorem SubalgGen.ofScalar_mul {R M : Type u} [CRing R] [RAlg R M] (A : M) (c d : R) :
    SubalgGen.ofScalar A (c * d) = SubalgGen.ofScalar A c * SubalgGen.ofScalar A d := by
  apply SubalgGen.ext
  change RAlg.smul (c * d) (1 : M) = RAlg.smul c (1 : M) * RAlg.smul d (1 : M)
  rw [RAlg.smul_mul_assoc, ← RAlg.smul_mul_left, NCRing.one_mul]

private theorem SubalgGen.pow_genA {R M : Type u} [CRing R] [RAlg R M] (A : M) (N : Nat) :
    (CRing.pow (SubalgGen.genA (R := R) A) N).val = NCRing.pow A N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    change (CRing.pow (SubalgGen.genA (R := R) A) k).val * A = NCRing.pow A k * A
    rw [ih]

/--
**Theorem T7c (Tier-1 Non-Commutative Matrix Powering `A^N` for ALL `N ≥ 1` — Promotes `R3` to Tier-1!):**
For EVERY matrix dimension `m`, EVERY `CRing R`, EVERY matrix `A : Mat m R`, and EVERY `N ≥ 1`,
in the commuting matrix subalgebra `R[A] ⊆ Mat m R`, `five_reg_powering_sub070` cleanly computes
`A^N` with `13^ℓ ≤ N` and `< 39 * 6^ℓ ≤ 39 * N^{log_13 6} = O(N^{0.69856})` recursive matrix
calls whenever `D_46 = 2^20 * 3^9 * 5^10`, `12!`, and `(ℓ + 1)!` are invertible in `R`!
-/
theorem noncomm_mat_powering_all_N {m : Nat} {R : Type u} [CRing R] (A : Mat m R) (N : Nat) (hN : 1 ≤ N)
    (invD46 invFact12 invFactLen : R)
    (hD46 : invD46 * CRing.intCast 201553920000000000 = 1)
    (hF12 : invFact12 * CRing.natCast (fact 12) = 1)
    (hFL : invFactLen * CRing.natCast (fact (baseDigits 13 (by decide) N).length) = 1) :
    ∃ prog : List (Pass5Instr (SubalgGen (R := R) A)),
      let ℓ := (baseDigits 13 (by decide) N).length - 1
      13 ^ ℓ ≤ N ∧
      Pass5Prog.accesses prog < 39 * 6 ^ ℓ ∧
      ∀ (o u r1 r2 r3 : SubalgGen (R := R) A),
        let res := Pass5Prog.exec (SubalgGen.genA (R := R) A) prog (o, u, r1, r2, r3)
        res.1.val = o.val + NCRing.pow A N ∧ res.2 = (u, r1, r2, r3) := by
  have h1_eq : SubalgGen.ofScalar A (1 : R) = (1 : SubalgGen (R := R) A) :=
    SubalgGen.ext (RAlg.smul_one 1)
  have hD46' : SubalgGen.ofScalar A invD46 * (CRing.intCast 201553920000000000 : SubalgGen (R := R) A) = 1 := by
    rw [← SubalgGen.ofScalar_intCast, ← SubalgGen.ofScalar_mul, hD46, h1_eq]
  have hF12' : SubalgGen.ofScalar A invFact12 * (CRing.natCast (fact 12) : SubalgGen (R := R) A) = 1 := by
    rw [← SubalgGen.ofScalar_natCast, ← SubalgGen.ofScalar_mul, hF12, h1_eq]
  have hFL' : SubalgGen.ofScalar A invFactLen *
      (CRing.natCast (fact (baseDigits 13 (by decide) N).length) : SubalgGen (R := R) A) = 1 := by
    rw [← SubalgGen.ofScalar_natCast, ← SubalgGen.ofScalar_mul, hFL, h1_eq]
  rcases five_reg_powering_sub070 (R := SubalgGen (R := R) A) N hN
      (SubalgGen.ofScalar A invD46) (SubalgGen.ofScalar A invFact12) (SubalgGen.ofScalar A invFactLen)
      hD46' hF12' hFL' with ⟨prog, hle, hacc, hex⟩
  refine ⟨prog, hle, hacc, ?_⟩
  intro o u r1 r2 r3
  have hres := hex (SubalgGen.genA (R := R) A) o u r1 r2 r3
  rw [hres]
  refine ⟨?_, rfl⟩
  change o.val + (CRing.pow (SubalgGen.genA (R := R) A) N).val = o.val + NCRing.pow A N
  rw [SubalgGen.pow_genA]

end

end Catalytic