module
-- SPDX-License-Identifier: Apache-2.0

public import Catalytic.CommRing
public import Catalytic.PrimeFieldTools
public import Catalytic.Pass2Soundness

/-!
# Theorem T10: Exact Characteristic-0 Two-Register Dichotomy (`RP^{pass}_K(2, t)`)
# with Literal `FPS (FPS K)` Completeness and Concrete `ℚ` Witness

Closes the characteristic-0 formalization gap between `T1d` (which only proved the large-prime
analogue `2 ≤ d < p` over prime fields) and Vinciguerra (`arXiv:2609.18692`, Theorem 3.5):

1. Defines zero-Mathlib `FieldK K` and `Char0Field K` (arbitrary commutative field of
   characteristic `0`), plus a concrete non-trivial witness `RatQ` (`ℚ`, `0 ≠ 1`).
2. Formalizes literal Definition 2.2 two-register passive programs `Pass2KInstr K` over any
   `CRing K`, together with symbolic polynomial execution `Pass2KProg.exec` and literal
   `K`-algebra execution `Pass2KProg.execAlg`.
3. Proves **Theorem `T10a` (`rp_pass_two_char0_iff`)**: for EVERY `Char0Field K`, EVERY `t ≥ 1`,
   and EVERY polynomial `f : List K`,
     `InRPPass2K K t f ↔ ∀ d : Nat, 2 ≤ d → f.getD d 0 ≠ 0 → d ≤ t - 1`
   (in particular, for `t ≥ 2`, `InRPPass2K K t f ↔ ∀ d ≥ t, f.getD d 0 = 0`, i.e. `deg f ≤ t - 1`,
   and for every monomial `x^d` with `d ≥ 2`, `InRPPass2K K t (monomialK d) ↔ d + 1 ≤ t`).
4. Proves **Theorem `T10b` (`pass2k_clean_iff_alg_exec`)** via the bivariate formal power series
   ring `FPS (FPS K)`: symbolic cleanliness `CleanlyComputes2K K prog f` holds if and only if
   literal `K`-algebra execution `Pass2KProg.execAlg` cleanly evaluates `f` over every
   commutative `K`-algebra `(R, φ)`, yielding the direct literal-ring Theorem 3.5 (`T10c`).
-/

namespace Catalytic

@[expose] public section

universe u

/-! ## 1. Zero-Mathlib Fields (`FieldK`), Characteristic-0 Fields (`Char0Field`), and `RatQ` -/

/-- Commutative field with explicit `inv` operation (zero Mathlib). -/
class FieldK (K : Type u) extends CRing K where
  inv : K → K
  mul_inv : ∀ a : K, a ≠ 0 → a * inv a = 1
  zero_ne_one : (0 : K) ≠ 1

namespace FieldK

variable {K : Type u} [FieldK K]

theorem inv_mul {a : K} (ha : a ≠ 0) : FieldK.inv a * a = 1 := by
  rw [CRing.mul_comm, FieldK.mul_inv a ha]

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have h1 : (a * b) * (FieldK.inv b * FieldK.inv a) = 0 := by rw [h, CRing.zero_mul]
  have h2 : (a * b) * (FieldK.inv b * FieldK.inv a) = 1 := by
    calc
      (a * b) * (FieldK.inv b * FieldK.inv a)
          = a * ((b * FieldK.inv b) * FieldK.inv a) := by
            rw [CRing.mul_assoc a b, ← CRing.mul_assoc b (FieldK.inv b)]
      _   = a * (1 * FieldK.inv a) := by rw [FieldK.mul_inv b hb]
      _   = a * FieldK.inv a := by rw [CRing.one_mul]
      _   = 1 := FieldK.mul_inv a ha
  exact FieldK.zero_ne_one (h1.symm.trans h2)

theorem mul_eq_zero_iff {a b : K} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · by_cases hb : b = 0
      · exact Or.inr hb
      · exact False.elim (mul_ne_zero ha hb h)
  · rintro (rfl | rfl)
    · exact CRing.zero_mul b
    · exact CRing.mul_zero a

theorem inv_ne_zero {a : K} (ha : a ≠ 0) : FieldK.inv a ≠ 0 := by
  intro h
  have h1 := FieldK.mul_inv a ha
  rw [h, CRing.mul_zero] at h1
  exact FieldK.zero_ne_one h1

theorem pow_ne_zero {a : K} (ha : a ≠ 0) (n : Nat) : CRing.pow a n ≠ 0 := by
  induction n with
  | zero => exact fun h => FieldK.zero_ne_one h.symm
  | succ k ih => exact mul_ne_zero ih ha

theorem eq_zero_of_mul_eq_zero_left {a b : K} (ha : a ≠ 0) (h : a * b = 0) : b = 0 :=
  (mul_eq_zero_iff.mp h).resolve_left ha

theorem neg_ne_zero {a : K} (ha : a ≠ 0) : -a ≠ 0 := by
  intro h
  have h1 : -(-a) = -(0 : K) := congrArg Neg.neg h
  rw [CRing.neg_neg, CRing.neg_zero] at h1
  exact ha h1

end FieldK

/-- Commutative field of characteristic `0` (zero Mathlib). -/
class Char0Field (K : Type u) extends FieldK K where
  char_zero : ∀ n : Nat, n ≠ 0 → (CRing.natCast n : K) ≠ 0

namespace Char0Field

variable {K : Type u} [Char0Field K]

theorem fact_ne_zero (n : Nat) : (CRing.natCast (fact n) : K) ≠ 0 := by
  apply Char0Field.char_zero
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [fact]
    exact Nat.mul_ne_zero (Nat.succ_ne_zero k) ih

theorem choose_ne_zero {n k : Nat} (hk : k ≤ n) : (CRing.natCast (choose n k) : K) ≠ 0 := by
  apply Char0Field.char_zero
  have hpos : ∀ a b, b ≤ a → 0 < choose a b := by
    intro a
    induction a with
    | zero =>
      intro b hb
      have hb0 : b = 0 := by omega
      rw [hb0]; exact Nat.zero_lt_one
    | succ m ih =>
      intro b hb
      cases b with
      | zero => exact Nat.zero_lt_one
      | succ b' =>
        simp only [choose]
        have h1 := ih b' (by omega)
        omega
  have := hpos n k hk
  omega

theorem intCast_ne_zero {z : Int} (hz : z ≠ 0) : (CRing.intCast z : K) ≠ 0 := by
  cases z with
  | ofNat n =>
    have hn : n ≠ 0 := by intro h0; apply hz; subst h0; rfl
    exact Char0Field.char_zero n hn
  | negSucc n =>
    exact FieldK.neg_ne_zero (Char0Field.char_zero (n + 1) (Nat.succ_ne_zero n))

end Char0Field

/-! ### Concrete Characteristic-0 Witness: `RatQ` (`ℚ` via `Quotient`, Zero Mathlib) -/

/-- Unreduced rational fraction `num / den` with `den > 0`. -/
structure RawRat where
  num : Int
  den : Nat
  den_pos : 0 < den

def RawRat.equiv (a b : RawRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem RawRat.equiv_refl (a : RawRat) : RawRat.equiv a a := rfl
theorem RawRat.equiv_symm {a b : RawRat} (h : RawRat.equiv a b) : RawRat.equiv b a := h.symm
theorem RawRat.equiv_trans {a b c : RawRat}
    (h1 : RawRat.equiv a b) (h2 : RawRat.equiv b c) : RawRat.equiv a c := by
  unfold RawRat.equiv at h1 h2 ⊢
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc
      (a.num * (c.den : Int)) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
      _   = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _   = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
      _   = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _   = (c.num * (a.den : Int)) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance instSetoidRawRat : Setoid RawRat where
  r := RawRat.equiv
  iseqv := ⟨RawRat.equiv_refl, RawRat.equiv_symm, RawRat.equiv_trans⟩

/-- Concrete rational field `ℚ` constructed from first principles with zero Mathlib. -/
def RatQ : Type := Quotient instSetoidRawRat

def RatQ.ofInt (z : Int) : RatQ := Quotient.mk _ ⟨z, 1, by decide⟩

def RawRat.add (a b : RawRat) : RawRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RawRat.neg (a : RawRat) : RawRat :=
  ⟨-a.num, a.den, a.den_pos⟩

def RawRat.mul (a b : RawRat) : RawRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RawRat.inv (a : RawRat) : RawRat :=
  if h : a.num = 0 then ⟨0, 1, by decide⟩
  else if 0 < a.num then ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩

theorem RawRat.add_resp {a1 a2 b1 b2 : RawRat}
    (ha : RawRat.equiv a1 a2) (hb : RawRat.equiv b1 b2) :
    RawRat.equiv (RawRat.add a1 b1) (RawRat.add a2 b2) := by
  unfold RawRat.equiv RawRat.add at *
  dsimp only
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc
      a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
          = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (b1.den : Int), Int.mul_comm (b1.den : Int) (a2.den : Int),
                Int.mul_assoc (a2.den : Int), ← Int.mul_assoc]
      _   = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _   = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (b1.den : Int) (b2.den : Int),
                ← Int.mul_assoc (a1.den : Int) (b2.den : Int), Int.mul_comm (a1.den : Int) (b2.den : Int),
                Int.mul_assoc (b2.den : Int), ← Int.mul_assoc]
  have h2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc
      b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
          = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int),
                ← Int.mul_assoc (a1.den : Int) (b2.den : Int), Int.mul_comm (a1.den : Int) (b2.den : Int),
                Int.mul_assoc (b2.den : Int), ← Int.mul_assoc]
      _   = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _   = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a1.den : Int) (a2.den : Int),
                ← Int.mul_assoc (b1.den : Int) (a2.den : Int), Int.mul_comm (b1.den : Int) (a2.den : Int),
                Int.mul_assoc (a2.den : Int), Int.mul_comm (b1.den : Int) (a1.den : Int), ← Int.mul_assoc]
  rw [h1, h2]

theorem RawRat.neg_resp {a1 a2 : RawRat} (ha : RawRat.equiv a1 a2) :
    RawRat.equiv (RawRat.neg a1) (RawRat.neg a2) := by
  unfold RawRat.equiv RawRat.neg at *
  dsimp only
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem RawRat.mul_resp {a1 a2 b1 b2 : RawRat}
    (ha : RawRat.equiv a1 a2) (hb : RawRat.equiv b1 b2) :
    RawRat.equiv (RawRat.mul a1 b1) (RawRat.mul a2 b2) := by
  unfold RawRat.equiv RawRat.mul at *
  dsimp only
  rw [Int.natCast_mul, Int.natCast_mul]
  calc
    a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc b1.num, Int.mul_comm b1.num (a2.den : Int),
              Int.mul_assoc (a2.den : Int), ← Int.mul_assoc]
    _   = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _   = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (a1.den : Int), Int.mul_comm (a1.den : Int) b2.num,
              Int.mul_assoc b2.num, ← Int.mul_assoc]

theorem RawRat.inv_resp {a1 a2 : RawRat} (ha : RawRat.equiv a1 a2) :
    RawRat.equiv (RawRat.inv a1) (RawRat.inv a2) := by
  unfold RawRat.equiv at ha
  have hd1 : (0 : Int) < (a1.den : Int) := by have := a1.den_pos; omega
  have hd2 : (0 : Int) < (a2.den : Int) := by have := a2.den_pos; omega
  have hzero : a1.num = 0 ↔ a2.num = 0 := by
    constructor
    · intro h1; rw [h1, Int.zero_mul] at ha
      have := Int.mul_eq_zero.mp ha.symm
      rcases this with h2 | h2; exact h2; omega
    · intro h2; rw [h2, Int.zero_mul] at ha
      have := Int.mul_eq_zero.mp ha
      rcases this with h1 | h1; exact h1; omega
  unfold RawRat.inv
  by_cases h1 : a1.num = 0
  · have h2 : a2.num = 0 := hzero.mp h1
    simp [h1, h2, RawRat.equiv]
  · have h2 : a2.num ≠ 0 := fun hz => h1 (hzero.mpr hz)
    simp only [h1, h2, ↓reduceDIte]
    have hpos : (0 < a1.num) ↔ (0 < a2.num) := by
      constructor
      · intro hp
        have hprod : 0 < a1.num * (a2.den : Int) := Int.mul_pos hp hd2
        rw [ha] at hprod
        exact Decidable.byContradiction fun hle => by
          have hnon : a2.num ≤ 0 := by omega
          have : a2.num * (a1.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hnon (by omega)
          omega
      · intro hp
        have hprod : 0 < a2.num * (a1.den : Int) := Int.mul_pos hp hd1
        rw [← ha] at hprod
        exact Decidable.byContradiction fun hle => by
          have hnon : a1.num ≤ 0 := by omega
          have : a1.num * (a2.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hnon (by omega)
          omega
    by_cases hp1 : 0 < a1.num
    · have hp2 : 0 < a2.num := hpos.mp hp1
      simp only [hp1, hp2, ↓reduceIte, RawRat.equiv]
      have ha1 : (a1.num.natAbs : Int) = a1.num := Int.natAbs_of_nonneg (by omega)
      have ha2 : (a2.num.natAbs : Int) = a2.num := Int.natAbs_of_nonneg (by omega)
      rw [ha1, ha2, Int.mul_comm (a1.den : Int) a2.num, Int.mul_comm (a2.den : Int) a1.num, ha]
    · have hp2 : ¬ (0 < a2.num) := fun h => hp1 (hpos.mpr h)
      simp only [hp1, hp2, ↓reduceIte, RawRat.equiv]
      have ha1 : (a1.num.natAbs : Int) = -a1.num := Int.ofNat_natAbs_of_nonpos (by omega)
      have ha2 : (a2.num.natAbs : Int) = -a2.num := Int.ofNat_natAbs_of_nonpos (by omega)
      rw [ha1, ha2, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.mul_comm (a1.den : Int) a2.num, Int.mul_comm (a2.den : Int) a1.num, ha]

instance : Zero RatQ := ⟨RatQ.ofInt 0⟩
instance : One RatQ := ⟨RatQ.ofInt 1⟩
instance : Add RatQ := ⟨Quotient.lift₂ (fun a b => Quotient.mk _ (RawRat.add a b))
  (fun _ _ _ _ ha hb => Quotient.sound (RawRat.add_resp ha hb))⟩
instance : Neg RatQ := ⟨Quotient.lift (fun a => Quotient.mk _ (RawRat.neg a))
  (fun _ _ ha => Quotient.sound (RawRat.neg_resp ha))⟩
instance : Mul RatQ := ⟨Quotient.lift₂ (fun a b => Quotient.mk _ (RawRat.mul a b))
  (fun _ _ _ _ ha hb => Quotient.sound (RawRat.mul_resp ha hb))⟩

def RatQ.inv : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk _ (RawRat.inv a))
    (fun _ _ ha => Quotient.sound (RawRat.inv_resp ha))

private theorem int_mul3_comm (a b c : Int) : a * b * c = a * c * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]

instance instCRingRatQ : CRing RatQ where
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
    change RawRat.equiv (RawRat.add (RawRat.add x y) z) (RawRat.add x (RawRat.add y z))
    unfold RawRat.equiv RawRat.add; dsimp only
    simp only [Int.natCast_mul, Int.add_mul]
    have t1 : x.num * ↑y.den * ↑z.den * (↑x.den * (↑y.den * ↑z.den)) =
              x.num * (↑y.den * ↑z.den) * (↑x.den * ↑y.den * ↑z.den) := by
      simp only [Int.mul_assoc]
    have t2 : y.num * ↑x.den * ↑z.den * (↑x.den * (↑y.den * ↑z.den)) =
              y.num * ↑z.den * ↑x.den * (↑x.den * ↑y.den * ↑z.den) := by
      rw [int_mul3_comm y.num ↑x.den ↑z.den]; simp only [Int.mul_assoc]
    have t3 : z.num * (↑x.den * ↑y.den) * (↑x.den * (↑y.den * ↑z.den)) =
              z.num * ↑y.den * ↑x.den * (↑x.den * ↑y.den * ↑z.den) := by
      rw [int_mul3_comm z.num ↑y.den ↑x.den]; simp only [Int.mul_assoc]
    rw [t1, t2, t3, Int.add_assoc]
  add_comm a b := by
    refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
    change RawRat.equiv (RawRat.add x y) (RawRat.add y x)
    unfold RawRat.equiv RawRat.add; dsimp only
    rw [Int.add_comm (x.num * ↑y.den), Nat.mul_comm x.den y.den]
  zero_add a := by
    refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
    change RawRat.equiv (RawRat.add ⟨0, 1, by decide⟩ x) x
    unfold RawRat.equiv RawRat.add; dsimp only
    simp [Int.zero_add, Nat.one_mul]
  add_neg a := by
    refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
    change RawRat.equiv (RawRat.add x (RawRat.neg x)) ⟨0, 1, by decide⟩
    unfold RawRat.equiv RawRat.add RawRat.neg; dsimp only
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
    change RawRat.equiv (RawRat.mul (RawRat.mul x y) z) (RawRat.mul x (RawRat.mul y z))
    unfold RawRat.equiv RawRat.mul; dsimp only
    rw [Int.mul_assoc x.num y.num z.num, Nat.mul_assoc x.den y.den z.den]
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
    change RawRat.equiv (RawRat.mul x y) (RawRat.mul y x)
    unfold RawRat.equiv RawRat.mul; dsimp only
    rw [Int.mul_comm x.num y.num, Nat.mul_comm x.den y.den]
  one_mul a := by
    refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
    change RawRat.equiv (RawRat.mul ⟨1, 1, by decide⟩ x) x
    unfold RawRat.equiv RawRat.mul; dsimp only
    simp [Int.one_mul, Nat.one_mul]
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
    change RawRat.equiv (RawRat.mul x (RawRat.add y z)) (RawRat.add (RawRat.mul x y) (RawRat.mul x z))
    unfold RawRat.equiv RawRat.mul RawRat.add; dsimp only
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    have t1 : x.num * (y.num * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
              x.num * y.num * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
      let xd : Int := x.den; let yd : Int := y.den; let zd : Int := z.den
      change x.num * (y.num * zd) * (xd * yd * (xd * zd)) = x.num * y.num * (xd * zd) * (xd * (yd * zd))
      calc
        x.num * (y.num * zd) * (xd * yd * (xd * zd))
            = (x.num * y.num) * (zd * (xd * yd * (xd * zd))) := by
              rw [← Int.mul_assoc x.num y.num, Int.mul_assoc (x.num * y.num)]
        _   = (x.num * y.num) * ((xd * zd) * (xd * (yd * zd))) := by
              congr 1
              calc
                zd * (xd * yd * (xd * zd))
                    = (zd * (xd * yd)) * (xd * zd) := (Int.mul_assoc _ _ _).symm
                _   = (xd * zd) * (zd * (xd * yd)) := Int.mul_comm _ _
                _   = (xd * zd) * (xd * (yd * zd)) := by
                      congr 1
                      rw [Int.mul_comm zd (xd * yd), Int.mul_assoc]
        _   = x.num * y.num * (xd * zd) * (xd * (yd * zd)) := (Int.mul_assoc _ _ _).symm
    have t2 : x.num * (z.num * (y.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
              x.num * z.num * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
      let xd : Int := x.den; let yd : Int := y.den; let zd : Int := z.den
      change x.num * (z.num * yd) * (xd * yd * (xd * zd)) = x.num * z.num * (xd * yd) * (xd * (yd * zd))
      calc
        x.num * (z.num * yd) * (xd * yd * (xd * zd))
            = (x.num * z.num) * (yd * (xd * yd * (xd * zd))) := by
              rw [← Int.mul_assoc x.num z.num, Int.mul_assoc (x.num * z.num)]
        _   = (x.num * z.num) * ((xd * yd) * (xd * (yd * zd))) := by
              congr 1
              calc
                yd * (xd * yd * (xd * zd))
                    = (yd * (xd * yd)) * (xd * zd) := (Int.mul_assoc _ _ _).symm
                _   = ((xd * yd) * yd) * (xd * zd) := by rw [Int.mul_comm yd (xd * yd)]
                _   = (xd * yd) * (yd * (xd * zd)) := Int.mul_assoc _ _ _
                _   = (xd * yd) * (xd * (yd * zd)) := by
                      congr 1
                      rw [← Int.mul_assoc, Int.mul_comm yd xd, Int.mul_assoc]
        _   = x.num * z.num * (xd * yd) * (xd * (yd * zd)) := (Int.mul_assoc _ _ _).symm
    rw [t1, t2]

private theorem RatQ.natCast_eq (n : Nat) :
    (CRing.natCast n : RatQ) = RatQ.ofInt (n : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (CRing.natCast k : RatQ) + RatQ.ofInt 1 = RatQ.ofInt ((k + 1 : Nat) : Int)
    rw [ih]
    apply Quotient.sound
    change RawRat.equiv (RawRat.add ⟨(k : Int), 1, by decide⟩ ⟨1, 1, by decide⟩) ⟨((k + 1 : Nat) : Int), 1, by decide⟩
    unfold RawRat.equiv RawRat.add; dsimp only
    simp [Nat.mul_one]

instance instFieldKRatQ : FieldK RatQ where
  inv := RatQ.inv
  zero_ne_one := by
    intro h
    have heq : RawRat.equiv ⟨0, 1, by decide⟩ ⟨1, 1, by decide⟩ := Quotient.exact h
    unfold RawRat.equiv at heq; dsimp only at heq
    omega
  mul_inv a := by
    refine Quotient.inductionOn a (fun x hx => ?_)
    have hnx : x.num ≠ 0 := by
      intro h0
      apply hx
      apply Quotient.sound
      change RawRat.equiv x ⟨0, 1, by decide⟩
      unfold RawRat.equiv; dsimp only
      rw [h0, Int.zero_mul, Int.zero_mul]
    apply Quotient.sound
    change RawRat.equiv (RawRat.mul x (RawRat.inv x)) ⟨1, 1, by decide⟩
    unfold RawRat.equiv RawRat.mul RawRat.inv; dsimp only
    simp only [hnx, ↓reduceDIte]
    by_cases hp : 0 < x.num
    · simp only [hp, ↓reduceIte, Int.natCast_mul]
      have ha : (x.num.natAbs : Int) = x.num := Int.natAbs_of_nonneg (by omega)
      rw [ha]; change x.num * (x.den : Int) * 1 = 1 * ((x.den : Int) * x.num)
      rw [Int.mul_one, Int.one_mul, Int.mul_comm]
    · simp only [hp, ↓reduceIte, Int.natCast_mul]
      have ha : (x.num.natAbs : Int) = -x.num := Int.ofNat_natAbs_of_nonpos (by omega)
      rw [ha]; change x.num * -(x.den : Int) * 1 = 1 * ((x.den : Int) * -x.num)
      rw [Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]

instance instChar0FieldRatQ : Char0Field RatQ where
  char_zero n hn := by
    rw [RatQ.natCast_eq]
    intro h
    have heq : RawRat.equiv ⟨(n : Int), 1, by decide⟩ ⟨0, 1, by decide⟩ := Quotient.exact h
    unfold RawRat.equiv at heq; dsimp only at heq
    omega

/-! ## 2. Literal Two-Register Passive-Output Model over Any `CRing K` -/

/--
Literal Vinciguerra Def. 2.2 passive-output 2-register instruction over a commutative ring `K`:
  * `addOut poly`:      `O ← O + ∑_k poly[k] * R^k`  (0 accesses)
  * `addWorkConst c`:   `R ← R + c`                  (0 accesses)
  * `addInputOut lam`:  `O ← O + lam * x`            (1 access)
  * `addInputWork lam`: `R ← R + lam * x`            (1 access)
-/
inductive Pass2KInstr (K : Type u) where
  | addOut (poly : List K) : Pass2KInstr K
  | addWorkConst (c : K) : Pass2KInstr K
  | addInputOut (lam : K) : Pass2KInstr K
  | addInputWork (lam : K) : Pass2KInstr K

def Pass2KProg.accesses {K : Type u} : List (Pass2KInstr K) → Nat
  | [] => 0
  | .addOut _ :: rest => Pass2KProg.accesses rest
  | .addWorkConst _ :: rest => Pass2KProg.accesses rest
  | .addInputOut _ :: rest => 1 + Pass2KProg.accesses rest
  | .addInputWork _ :: rest => 1 + Pass2KProg.accesses rest

def Pass2KProg.workAccesses {K : Type u} : List (Pass2KInstr K) → Nat
  | [] => 0
  | .addInputWork _ :: rest => 1 + Pass2KProg.workAccesses rest
  | _ :: rest => Pass2KProg.workAccesses rest

theorem Pass2KProg.workAccesses_le_accesses {K : Type u} (prog : List (Pass2KInstr K)) :
    Pass2KProg.workAccesses prog ≤ Pass2KProg.accesses prog := by
  induction prog with
  | nil => exact Nat.le_refl 0
  | cons i rest ih => cases i <;> simp only [Pass2KProg.workAccesses, Pass2KProg.accesses] <;> omega

/-- Exact symbolic coefficient `[R^dR x^dx] (∑_k poly[k] * (R + b + a * x)^k)` in `K`. -/
def polyAtShiftCoeffK {K : Type u} [CRing K] (poly : List K) (b a : K) (dR dx : Nat) : K :=
  let d := dR + dx
  (sumR poly.length (fun k => poly.getD k 0 * CRing.natCast (choose k d) * CRing.pow b (k - d))) *
    (CRing.natCast (choose d dx) * CRing.pow a dx)

structure State2K (K : Type u) where
  b : K
  a : K
  coeff : Nat → Nat → K

def Pass2KInstr.exec {K : Type u} [CRing K] (st : State2K K) : Pass2KInstr K → State2K K
  | .addOut poly =>
    { st with coeff := fun dR dx => st.coeff dR dx + polyAtShiftCoeffK poly st.b st.a dR dx }
  | .addWorkConst c =>
    { st with b := st.b + c }
  | .addInputOut lam =>
    { st with coeff := fun dR dx => st.coeff dR dx + if dR = 0 ∧ dx = 1 then lam else 0 }
  | .addInputWork lam =>
    { st with a := st.a + lam }

def Pass2KProg.execFrom {K : Type u} [CRing K] : List (Pass2KInstr K) → State2K K → State2K K
  | [], st => st
  | i :: rest, st => Pass2KProg.execFrom rest (i.exec st)

def Pass2KProg.exec {K : Type u} [CRing K] (prog : List (Pass2KInstr K)) : State2K K :=
  Pass2KProg.execFrom prog ⟨0, 0, fun _ _ => 0⟩

def CleanlyComputes2K (K : Type u) [CRing K] (prog : List (Pass2KInstr K)) (f : List K) : Prop :=
  let st := Pass2KProg.exec prog
  st.b = 0 ∧ st.a = 0 ∧
  ∀ dR dx : Nat, st.coeff dR dx = if dR = 0 then f.getD dx 0 else 0

def InRPPass2K (K : Type u) [CRing K] (t : Nat) (f : List K) : Prop :=
  ∃ prog : List (Pass2KInstr K), Pass2KProg.accesses prog ≤ t ∧ CleanlyComputes2K K prog f

def monomialK {K : Type u} [CRing K] (d : Nat) : List K :=
  List.replicate d 0 ++ [1]

theorem monomialK_getD {K : Type u} [CRing K] (d k : Nat) :
    (monomialK (K := K) d).getD k 0 = if k = d then 1 else 0 := by
  unfold monomialK
  by_cases hlt : k < d
  · have hne : k ≠ d := by omega
    simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [hlt])]
    simp [hlt]
  · by_cases heq : k = d
    · subst heq
      simp [List.getD_eq_getElem?_getD]
    · simp only [heq, ↓reduceIte]
      have hlen : (List.replicate d (0 : K) ++ [1]).length ≤ k := by simp; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

/-! ## 3. Cycle-Closure Decomposition & Monic Annihilator Polynomial over `K` -/

/-- Weighted shift sum `∑_{(a, h)} h * a^j` in `K`. -/
def evalWeightedK {K : Type u} [CRing K] (ws : List (K × K)) (j : Nat) : K :=
  match ws with
  | [] => 0
  | (a, h) :: rest => h * CRing.pow a j + evalWeightedK rest j

theorem evalWeightedK_append {K : Type u} [CRing K] (ws1 ws2 : List (K × K)) (j : Nat) :
    evalWeightedK (ws1 ++ ws2) j = evalWeightedK ws1 j + evalWeightedK ws2 j := by
  induction ws1 with
  | nil => simp [evalWeightedK, CRing.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨a, h⟩
    simp only [List.cons_append, evalWeightedK, ih, CRing.add_assoc]

/-- Monic polynomial `∏_{a ∈ A} (Z - a)` represented as coefficient list `[c_0, c_1, ...]`. -/
def prodLinearK {K : Type u} [CRing K] : List K → List K
  | [] => [1]
  | a :: rest =>
    let q := prodLinearK rest
    List.ofFn (fun idx : Fin (q.length + 1) =>
      let prev := if idx.val = 0 then (0 : K) else q.getD (idx.val - 1) 0
      let curr := q.getD idx.val 0
      prev + -(a * curr))

theorem prodLinearK_length {K : Type u} [CRing K] (A : List K) :
    (prodLinearK A).length = A.length + 1 := by
  induction A with
  | nil => rfl
  | cons a rest ih =>
    simp only [prodLinearK, List.length_ofFn, ih, List.length_cons]

theorem prodLinearK_leading {K : Type u} [CRing K] (A : List K) :
    (prodLinearK A).getD A.length 0 = 1 := by
  induction A with
  | nil => rfl
  | cons a rest ih =>
    simp only [prodLinearK, List.length_cons, List.getD_eq_getElem?_getD]
    have hlt : rest.length + 1 < (prodLinearK rest).length + 1 := by
      rw [prodLinearK_length]; omega
    rw [List.getElem?_ofFn]
    simp only [hlt, ↓reduceDIte, Option.getD_some]
    have hne0 : rest.length + 1 ≠ 0 := Nat.succ_ne_zero _
    have hge : (prodLinearK rest).length ≤ rest.length + 1 := by rw [prodLinearK_length]; omega
    have hnone : (prodLinearK rest)[rest.length + 1]? = none := List.getElem?_eq_none hge
    simp only [hne0, ↓reduceIte, Nat.add_sub_cancel, hnone, Option.getD_none, CRing.mul_zero,
               CRing.neg_zero, CRing.add_zero]
    rw [← List.getD_eq_getElem?_getD]
    exact ih

/-- Evaluate a polynomial `P : List K` at `x : K`. -/
def evalPolyK {K : Type u} [CRing K] (P : List K) (x : K) : K :=
  sumR P.length (fun j => P.getD j 0 * CRing.pow x j)

theorem evalPolyK_prodLinearK {K : Type u} [CRing K] (A : List K) (x : K) :
    evalPolyK (prodLinearK A) x =
      match A with
      | [] => 1
      | a :: rest => (x + -a) * evalPolyK (prodLinearK rest) x := by
  cases A with
  | nil => simp [prodLinearK, evalPolyK, sumR, CRing.pow, CRing.zero_add]
  | cons a rest =>
    unfold evalPolyK
    let q := prodLinearK rest
    have hlen : (prodLinearK (a :: rest)).length = q.length + 1 := by
      simp [prodLinearK, q]
    rw [hlen]
    have hterm : ∀ j < q.length + 1,
        (prodLinearK (a :: rest)).getD j 0 * CRing.pow x j =
        (if j = 0 then (0 : K) else q.getD (j - 1) 0) * CRing.pow x j +
        (-(a * q.getD j 0)) * CRing.pow x j := by
      intro j hj
      have hj' : j < (prodLinearK rest).length + 1 := hj
      simp only [prodLinearK, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj', ↓reduceDIte,
                 Option.getD_some, CRing.right_distrib]
      rfl
    rw [sumR_congr hterm, sumR_add]
    have hfirst :
        sumR (q.length + 1) (fun j => (if j = 0 then (0 : K) else q.getD (j - 1) 0) * CRing.pow x j) =
        x * sumR q.length (fun i => q.getD i 0 * CRing.pow x i) := by
      rw [sumR_succ_shift]
      simp only [↓reduceIte, CRing.zero_mul, CRing.zero_add, ← sumR_mul_left]
      refine sumR_congr (fun i _ => ?_)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, CRing.pow]
      rw [CRing.mul_comm (CRing.pow x i) x, ← CRing.mul_assoc, CRing.mul_comm (q.getD i 0) x,
          CRing.mul_assoc]
    have hsecond :
        sumR (q.length + 1) (fun j => (-(a * q.getD j 0)) * CRing.pow x j) =
        (-a) * sumR q.length (fun i => q.getD i 0 * CRing.pow x i) := by
      rw [sumR_succ]
      have hnone : q.getD q.length 0 = 0 := by
        simp [List.getD_eq_getElem?_getD]
      rw [hnone, CRing.mul_zero, CRing.neg_zero, CRing.zero_mul, CRing.add_zero, ← sumR_mul_left]
      refine sumR_congr (fun i _ => ?_)
      rw [CRing.neg_mul, CRing.neg_mul, CRing.mul_assoc]
    rw [hfirst, hsecond, ← CRing.right_distrib]

theorem evalPolyK_prodLinearK_zero_of_mem {K : Type u} [CRing K] (A : List K) (x : K) (hx : x ∈ A) :
    evalPolyK (prodLinearK A) x = 0 := by
  induction A with
  | nil => cases hx
  | cons a rest ih =>
    rw [evalPolyK_prodLinearK]
    dsimp only
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [CRing.add_neg, CRing.zero_mul]
    · rw [ih hmem, CRing.mul_zero]

/-- Weighted sum annihilated by `prodLinearK A` shifted by `m = d - A.length`. -/
theorem evalWeightedK_annihilated {K : Type u} [CRing K] (A : List K) (ws : List (K × K))
    (hmem : ∀ p ∈ ws, p.1 ∈ A) (m : Nat) :
    sumR (A.length + 1) (fun j => (prodLinearK A).getD j 0 * evalWeightedK ws (m + j)) = 0 := by
  induction ws with
  | nil =>
    refine sumR_eq_zero (fun j _ => by simp [evalWeightedK])
  | cons hd tl ih =>
    rcases hd with ⟨a, h⟩
    have ha : a ∈ A := hmem (a, h) (by simp)
    have htl : ∀ p ∈ tl, p.1 ∈ A := fun p hp => hmem p (by simp [hp])
    have hsplit : ∀ j < A.length + 1,
        (prodLinearK A).getD j 0 * evalWeightedK ((a, h) :: tl) (m + j) =
        (h * CRing.pow a m) * ((prodLinearK A).getD j 0 * CRing.pow a j) +
        (prodLinearK A).getD j 0 * evalWeightedK tl (m + j) := by
      intro j _
      simp only [evalWeightedK, CRing.left_distrib, CRing.pow_add]
      congr 1
      let P := (prodLinearK A).getD j 0
      let M := CRing.pow a m
      let J := CRing.pow a j
      change P * (h * (M * J)) = (h * M) * (P * J)
      calc
        P * (h * (M * J)) = (P * h) * (M * J) := (CRing.mul_assoc _ _ _).symm
        _ = (h * P) * (M * J) := by rw [CRing.mul_comm P h]
        _ = h * (P * (M * J)) := CRing.mul_assoc _ _ _
        _ = h * (M * (P * J)) := by
            rw [← CRing.mul_assoc P M J, CRing.mul_comm P M, CRing.mul_assoc M P J]
        _ = (h * M) * (P * J) := (CRing.mul_assoc _ _ _).symm
    rw [sumR_congr hsplit, sumR_add, ih htl, CRing.add_zero, sumR_mul_left]
    have hlen : A.length + 1 = (prodLinearK A).length := (prodLinearK_length A).symm
    have hzero : sumR (A.length + 1) (fun j => (prodLinearK A).getD j 0 * CRing.pow a j) = 0 := by
      rw [hlen]
      exact evalPolyK_prodLinearK_zero_of_mem A a ha
    rw [hzero, CRing.mul_zero]

private theorem execFrom_decompK {K : Type u} [CRing K] (prog : List (Pass2KInstr K))
    (st : State2K K) (d : Nat) (hd : 2 ≤ d) :
    ∃ (A : List K) (ws : List (K × K)),
      A.length ≤ max 1 (Pass2KProg.workAccesses prog) ∧
      ((Pass2KProg.execFrom prog st).a = st.a → ∀ p ∈ ws, p.1 ∈ A) ∧
      (∀ j ≤ d,
        (Pass2KProg.execFrom prog st).coeff (d - j) j =
          st.coeff (d - j) j + CRing.natCast (choose d j) * evalWeightedK ws j) := by
  have hraw : ∀ (p : List (Pass2KInstr K)) (s : State2K K),
      ∃ (vis : List K) (ws : List (K × K)),
        vis.length = Pass2KProg.workAccesses p + 1 ∧
        vis.head? = some s.a ∧
        vis.getLast? = some (Pass2KProg.execFrom p s).a ∧
        (∀ q ∈ ws, q.1 ∈ vis) ∧
        (∀ j ≤ d,
          (Pass2KProg.execFrom p s).coeff (d - j) j =
            s.coeff (d - j) j + CRing.natCast (choose d j) * evalWeightedK ws j) := by
    intro p
    induction p with
    | nil =>
      intro s
      refine ⟨[s.a], [], rfl, rfl, rfl, ?_, ?_⟩
      · intro q hq; cases hq
      · intro j _; simp [Pass2KProg.execFrom, evalWeightedK]
    | cons instr rest ih =>
      intro s
      cases instr with
      | addOut poly =>
        rcases ih (Pass2KInstr.exec s (.addOut poly)) with ⟨vis, ws, hlen, hhd, hlast, hmem, hcoeff⟩
        let h_cur : K := sumR poly.length
          (fun k => poly.getD k 0 * CRing.natCast (choose k d) * CRing.pow s.b (k - d))
        refine ⟨vis, (s.a, h_cur) :: ws, ?_, hhd, hlast, ?_, ?_⟩
        · simp [Pass2KProg.workAccesses, hlen]
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact List.mem_of_head? hhd
          · exact hmem q hq'
        · intro j hj
          have hc := hcoeff j hj
          change (Pass2KProg.execFrom rest (Pass2KInstr.exec s (.addOut poly))).coeff (d - j) j = _
          rw [hc]
          simp only [Pass2KInstr.exec, polyAtShiftCoeffK, evalWeightedK]
          have hdd : d - j + j = d := by omega
          rw [hdd, CRing.left_distrib, CRing.add_assoc]
          congr 1
          congr 1
          calc
            h_cur * (CRing.natCast (choose d j) * CRing.pow s.a j)
                = (h_cur * CRing.natCast (choose d j)) * CRing.pow s.a j := (CRing.mul_assoc _ _ _).symm
            _   = (CRing.natCast (choose d j) * h_cur) * CRing.pow s.a j := by rw [CRing.mul_comm h_cur]
            _   = CRing.natCast (choose d j) * (h_cur * CRing.pow s.a j) := CRing.mul_assoc _ _ _
      | addWorkConst c =>
        rcases ih (Pass2KInstr.exec s (.addWorkConst c)) with ⟨vis, ws, hlen, hhd, hlast, hmem, hcoeff⟩
        exact ⟨vis, ws, hlen, hhd, hlast, hmem, hcoeff⟩
      | addInputOut lam =>
        rcases ih (Pass2KInstr.exec s (.addInputOut lam)) with ⟨vis, ws, hlen, hhd, hlast, hmem, hcoeff⟩
        refine ⟨vis, ws, hlen, hhd, hlast, hmem, ?_⟩
        intro j hj
        have hc := hcoeff j hj
        change (Pass2KProg.execFrom rest (Pass2KInstr.exec s (.addInputOut lam))).coeff (d - j) j = _
        rw [hc]
        have hcond : ¬ (d - j = 0 ∧ j = 1) := by omega
        simp [Pass2KInstr.exec, hcond]
      | addInputWork lam =>
        rcases ih (Pass2KInstr.exec s (.addInputWork lam)) with ⟨vis, ws, hlen, hhd, hlast, hmem, hcoeff⟩
        refine ⟨s.a :: vis, ws, ?_, rfl, ?_, ?_, hcoeff⟩
        · simp [Pass2KProg.workAccesses, hlen]; omega
        · have hne : vis ≠ [] := by
            intro hnil; rw [hnil] at hlen; simp at hlen
          rw [List.getLast?_cons_of_ne_nil hne]
          exact hlast
        · intro q hq
          exact List.mem_cons_of_mem s.a (hmem q hq)
  rcases hraw prog st with ⟨vis, ws, hlen, hhd, hlast, hmem, hcoeff⟩
  by_cases hw0 : Pass2KProg.workAccesses prog = 0
  · refine ⟨vis, ws, ?_, fun _ => hmem, hcoeff⟩
    rw [hlen, hw0]; decide
  · refine ⟨vis.dropLast, ws, ?_, ?_, hcoeff⟩
    · rw [List.length_dropLast, hlen]
      have : 1 ≤ Pass2KProg.workAccesses prog := by omega
      omega
    · intro hclosed q hq
      have hne : vis ≠ [] := by intro hnil; rw [hnil] at hlen; simp at hlen
      have hdl_len : vis.dropLast.length = Pass2KProg.workAccesses prog := by
        rw [List.length_dropLast, hlen]; omega
      have hdl_ne : vis.dropLast ≠ [] := by
        intro hnil; rw [hnil] at hdl_len; simp at hdl_len; omega
      have hsplit : ∀ (L : List K) (h : L ≠ []), L = L.dropLast ++ [L.getLast h] := by
        intro L
        induction L with
        | nil => intro h; exact False.elim (h rfl)
        | cons x xs ihL =>
          intro _
          cases xs with
          | nil => rfl
          | cons y ys =>
            have hne' : y :: ys ≠ [] := List.cons_ne_nil _ _
            change x :: y :: ys = x :: (y :: ys).dropLast ++ [(y :: ys).getLast hne']
            rw [List.cons_append]
            congr 1
            exact ihL hne'
      have hvis_split := hsplit vis hne
      have hlast_eq : vis.getLast hne = st.a := by
        rw [List.getLast?_eq_some_getLast hne] at hlast
        have h1 : vis.getLast hne = (Pass2KProg.execFrom prog st).a := Option.some.inj hlast
        exact h1.trans hclosed
      have hmem_vis : q.1 ∈ vis.dropLast ++ [st.a] := by
        rw [← hlast_eq, ← hvis_split]; exact hmem q hq
      rcases List.mem_append.mp hmem_vis with h1 | h2
      · exact h1
      · have hqeq : q.1 = st.a := List.mem_singleton.mp h2
        rw [hqeq]
        have hhd_dl : vis.dropLast.head? = some st.a := by
          cases hdl : vis.dropLast with
          | nil => exact False.elim (hdl_ne hdl)
          | cons z zs =>
            rw [hdl] at hvis_split
            have hcat := congrArg List.head? hvis_split
            exact hcat.symm.trans hhd
        exact List.mem_of_head? hhd_dl

/-! ## 4. Theorem `T10a`: Exact Characteristic-0 Two-Register Dichotomy (`RP^{pass}_K(2, t)`) -/

/-- Necessity (`→`) of Theorem `T10a` over EVERY characteristic-0 field `K`. -/
theorem rp_pass_two_char0_only_if {K : Type u} [Char0Field K] (t : Nat) (ht : 1 ≤ t) (f : List K) :
    InRPPass2K K t f → ∀ d : Nat, 2 ≤ d → f.getD d 0 ≠ 0 → d ≤ t - 1 := by
  rintro ⟨prog, hacc, hb, ha, hcoeff⟩ d hd2 hfd
  apply Decidable.byContradiction
  intro hnot
  have htd : t ≤ d := by omega
  rcases execFrom_decompK prog ⟨0, 0, fun _ _ => 0⟩ d hd2 with ⟨A, ws, hAlen, hmem, hdecomp⟩
  have hwa : Pass2KProg.workAccesses prog ≤ t :=
    Nat.le_trans (Pass2KProg.workAccesses_le_accesses prog) hacc
  have hAd : A.length ≤ d := by omega
  have hmem' : ∀ p ∈ ws, p.1 ∈ A := hmem ha
  have hvanish : ∀ j < d, evalWeightedK ws j = 0 := by
    intro j hj
    have h1 := hdecomp j (by omega)
    have h2 := hcoeff (d - j) j
    have hne : d - j ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at h2
    change (Pass2KProg.execFrom prog ⟨0, 0, fun _ _ => 0⟩).coeff (d - j) j = 0 at h2
    rw [h2, CRing.zero_add] at h1
    exact FieldK.eq_zero_of_mul_eq_zero_left (Char0Field.choose_ne_zero (by omega)) h1.symm
  have hann := evalWeightedK_annihilated A ws hmem' (d - A.length)
  rw [sumR_succ A.length, prodLinearK_leading A, CRing.one_mul] at hann
  have hlow : sumR A.length (fun j => (prodLinearK A).getD j 0 * evalWeightedK ws (d - A.length + j)) = 0 := by
    refine sumR_eq_zero (fun j hj => ?_)
    rw [hvanish (d - A.length + j) (by omega), CRing.mul_zero]
  rw [hlow, CRing.zero_add] at hann
  have hsub : d - A.length + A.length = d := by omega
  rw [hsub] at hann
  have htop := hdecomp d (Nat.le_refl d)
  have h2 := hcoeff 0 d
  simp only [↓reduceIte] at h2
  have hd0 : d - d = 0 := Nat.sub_self d
  rw [hd0] at htop
  change (Pass2KProg.execFrom prog ⟨0, 0, fun _ _ => 0⟩).coeff 0 d = f.getD d 0 at h2
  rw [h2, CRing.zero_add, hann, CRing.mul_zero] at htop
  exact hfd htop

/-- Exact forward-difference polynomial added at shift `a` to compute `∑_{s=0}^{t-1} f[s] * x^s`. -/
def char0ShiftPoly {K : Type u} [Char0Field K] (t : Nat) (f : List K) (a : Nat) : List K :=
  List.ofFn (fun idx : Fin t =>
    let s := idx.val
    if a ≤ s then
      f.getD s 0 * FieldK.inv (CRing.natCast (fact s)) *
        CRing.intCast (altSign (s - a) * (choose s a : Int))
    else 0)

/-- Loop visiting shifts `a = 0, 1, ..., m` (using `m` work-input accesses). -/
def char0DiffLoop {K : Type u} [Char0Field K] (t : Nat) (f : List K) : Nat → List (Pass2KInstr K)
  | 0 => [.addOut (char0ShiftPoly t f 0)]
  | m + 1 => char0DiffLoop t f m ++ [.addInputWork 1, .addOut (char0ShiftPoly t f (m + 1))]

/-- Constructive `≤ t`-access passive 2-register program computing `f` over any `Char0Field K`. -/
def char0SynthProg {K : Type u} [Char0Field K] (t : Nat) (f : List K) : List (Pass2KInstr K) :=
  if t ≤ 1 then
    [.addOut [f.getD 0 0], .addInputOut (f.getD 1 0)]
  else
    char0DiffLoop t f (t - 1) ++ [.addInputWork (-(CRing.natCast (t - 1)))]

private theorem Pass2KProg.accesses_append {K : Type u} (p q : List (Pass2KInstr K)) :
    Pass2KProg.accesses (p ++ q) = Pass2KProg.accesses p + Pass2KProg.accesses q := by
  induction p with
  | nil => simp [Pass2KProg.accesses]
  | cons i rest ih =>
    cases i <;> simp [Pass2KProg.accesses, ih, Nat.add_assoc]

private theorem Pass2KProg.execFrom_append {K : Type u} [CRing K]
    (p q : List (Pass2KInstr K)) (st : State2K K) :
    Pass2KProg.execFrom (p ++ q) st = Pass2KProg.execFrom q (Pass2KProg.execFrom p st) := by
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih => exact ih (i.exec st)

private theorem char0DiffLoop_accesses {K : Type u} [Char0Field K] (t : Nat) (f : List K) (m : Nat) :
    Pass2KProg.accesses (char0DiffLoop t f m) = m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp [char0DiffLoop, Pass2KProg.accesses_append, Pass2KProg.accesses, ih]

theorem char0SynthProg_accesses {K : Type u} [Char0Field K] (t : Nat) (ht : 1 ≤ t) (f : List K) :
    Pass2KProg.accesses (char0SynthProg t f) = t := by
  unfold char0SynthProg
  by_cases h1 : t ≤ 1
  · have ht1 : t = 1 := by omega
    subst ht1
    rfl
  · simp only [h1, ↓reduceIte, Pass2KProg.accesses_append, char0DiffLoop_accesses, Pass2KProg.accesses]
    omega

private theorem pow_zero_eq_if {K : Type u} [CRing K] (k : Nat) :
    CRing.pow (0 : K) k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => rfl
  | succ m => simp [CRing.pow]

private theorem polyAtShiftCoeffK_b0 {K : Type u} [CRing K] (poly : List K) (a : K) (dR dx : Nat) :
    polyAtShiftCoeffK poly 0 a dR dx =
      poly.getD (dR + dx) 0 * (CRing.natCast (choose (dR + dx) dx) * CRing.pow a dx) := by
  unfold polyAtShiftCoeffK
  let d := dR + dx
  have hsum :
      sumR poly.length (fun k => poly.getD k 0 * CRing.natCast (choose k d) * CRing.pow (0 : K) (k - d)) =
      poly.getD d 0 := by
    have hterm : ∀ k < poly.length,
        poly.getD k 0 * CRing.natCast (choose k d) * CRing.pow (0 : K) (k - d) =
        if k = d then poly.getD d 0 else 0 := by
      intro k _
      by_cases hkd : k = d
      · subst hkd
        simp [choose_self]
      · by_cases hlt : k < d
        · have hcz : choose k d = 0 := choose_eq_zero_of_lt hlt
          simp [hkd, hcz]
        · have hgt : k - d ≠ 0 := by omega
          rw [pow_zero_eq_if]
          simp only [hgt, hkd, ↓reduceIte, CRing.mul_zero]
    rw [sumR_congr hterm]
    by_cases hlt : d < poly.length
    · exact sumR_single hlt (poly.getD d 0)
    · have hnone : poly[d]? = none := List.getElem?_eq_none (by omega)
      have hget : poly.getD d 0 = 0 := by simp [List.getD, hnone]
      rw [hget]
      exact sumR_eq_zero (fun k hk => by
        have hne : k ≠ d := by omega
        simp [hne])
  dsimp only
  exact congrArg (· * (CRing.natCast (choose (dR + dx) dx) * CRing.pow a dx)) hsum

private theorem char0DiffLoop_exec {K : Type u} [Char0Field K] (t : Nat) (f : List K) (m : Nat) :
    let st := Pass2KProg.execFrom (char0DiffLoop t f m) ⟨0, 0, fun _ _ => 0⟩
    st.b = 0 ∧ st.a = CRing.natCast m ∧
    ∀ dR dx : Nat,
      st.coeff dR dx =
        sumR (m + 1) (fun a =>
          (char0ShiftPoly t f a).getD (dR + dx) 0 *
            (CRing.natCast (choose (dR + dx) dx) * CRing.pow (CRing.natCast a) dx)) := by
  induction m with
  | zero =>
    refine ⟨rfl, rfl, ?_⟩
    intro dR dx
    simp [char0DiffLoop, Pass2KProg.execFrom, Pass2KInstr.exec, polyAtShiftCoeffK_b0, sumR]
  | succ k ih =>
    rcases ih with ⟨hb, ha, hcoeff⟩
    simp only [char0DiffLoop, Pass2KProg.execFrom_append]
    let st0 := Pass2KProg.execFrom (char0DiffLoop t f k) ⟨0, 0, fun _ _ => 0⟩
    change let st := Pass2KProg.execFrom [.addInputWork 1, .addOut (char0ShiftPoly t f (k + 1))] st0
           st.b = 0 ∧ st.a = CRing.natCast (k + 1) ∧ _
    simp only [Pass2KProg.execFrom, Pass2KInstr.exec]
    refine ⟨hb, ?_, ?_⟩
    · rw [ha]; rfl
    · intro dR dx
      rw [hcoeff dR dx, hb, ha, polyAtShiftCoeffK_b0, sumR_succ (k + 1)]
      rfl

private theorem intCast_sumIntK {K : Type u} [CRing K] (n : Nat) (g : Nat → Int) :
    (CRing.intCast (sumInt n g) : K) = sumR n (fun i => CRing.intCast (g i)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumInt_succ, CRing.intCast_add, ih, sumR_succ]

private theorem intCast_pow_natK {K : Type u} [CRing K] (a k : Nat) :
    (CRing.intCast ((a : Int) ^ k) : K) = CRing.pow (CRing.natCast a) k := by
  rw [← Int.natCast_pow, CRing.intCast_natCast, natCast_pow]

/-- Sufficiency (`←`) of Theorem `T10a` over EVERY characteristic-0 field `K`. -/
theorem rp_pass_two_char0_if {K : Type u} [Char0Field K] (t : Nat) (ht : 1 ≤ t) (f : List K) :
    (∀ d : Nat, 2 ≤ d → f.getD d 0 ≠ 0 → d ≤ t - 1) → InRPPass2K K t f := by
  intro hdeg
  refine ⟨char0SynthProg t f, by rw [char0SynthProg_accesses t ht f]; exact Nat.le_refl t, ?_⟩
  unfold char0SynthProg CleanlyComputes2K Pass2KProg.exec
  by_cases ht1 : t ≤ 1
  · simp only [ht1, ↓reduceIte, Pass2KProg.execFrom, Pass2KInstr.exec, CRing.zero_add]
    refine ⟨trivial, trivial, ?_⟩
    intro dR dx
    rw [polyAtShiftCoeffK_b0]
    cases dR with
    | zero =>
      cases dx with
      | zero => simp [choose, CRing.pow]
      | succ dx' =>
        cases dx' with
        | zero =>
          simp [List.getD_eq_getElem?_getD, CRing.zero_add]
        | succ dx'' =>
          have hfd : f.getD (dx'' + 2) 0 = 0 := Classical.byContradiction fun hne => by
            have hle := hdeg (dx'' + 2) (by omega) hne
            omega
          rw [List.getD_eq_getElem?_getD] at hfd
          simp [List.getD_eq_getElem?_getD, hfd]
    | succ dR' =>
      simp [List.getD_eq_getElem?_getD]
  · simp only [ht1, ↓reduceIte, Pass2KProg.execFrom_append]
    rcases char0DiffLoop_exec t f (t - 1) with ⟨hb, ha, hcoeff⟩
    let st0 := Pass2KProg.execFrom (char0DiffLoop t f (t - 1)) ⟨0, 0, fun _ _ => 0⟩
    change let st := Pass2KProg.execFrom [.addInputWork (-(CRing.natCast (t - 1)))] st0
           st.b = 0 ∧ st.a = 0 ∧ ∀ dR dx : Nat, st.coeff dR dx = if dR = 0 then f.getD dx 0 else 0
    simp only [Pass2KProg.execFrom, Pass2KInstr.exec]
    refine ⟨hb, by rw [ha, CRing.add_neg], ?_⟩
    intro dR dx
    rw [hcoeff dR dx]
    let d := dR + dx
    by_cases hdt : d < t
    · have hterm : ∀ a < t - 1 + 1,
          (char0ShiftPoly t f a).getD d 0 *
            (CRing.natCast (choose d dx) * CRing.pow (CRing.natCast a) dx) =
          if a ≤ d then
            (f.getD d 0 * FieldK.inv (CRing.natCast (fact d)) * CRing.natCast (choose d dx)) *
              CRing.intCast (altSign (d - a) * (choose d a : Int) * (a : Int) ^ dx)
          else 0 := by
        intro a _
        unfold char0ShiftPoly
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hdt, ↓reduceDIte, Option.getD_some]
        by_cases had : a ≤ d
        · simp only [had, ↓reduceIte]
          conv => rhs; rw [CRing.intCast_mul, intCast_pow_natK]
          let F := f.getD d 0 * FieldK.inv (CRing.natCast (fact d))
          let W : K := CRing.intCast (altSign (d - a) * (choose d a : Int))
          let C : K := CRing.natCast (choose d dx)
          let A : K := CRing.pow (CRing.natCast a) dx
          change F * W * (C * A) = F * C * (W * A)
          calc
            F * W * (C * A) = F * (W * (C * A)) := CRing.mul_assoc _ _ _
            _ = F * ((W * C) * A) := by rw [← CRing.mul_assoc W C A]
            _ = F * ((C * W) * A) := by rw [CRing.mul_comm W C]
            _ = F * (C * (W * A)) := by rw [CRing.mul_assoc C W A]
            _ = (F * C) * (W * A) := (CRing.mul_assoc _ _ _).symm
        · simp [had]
      rw [sumR_congr hterm]
      have hlen_t : d + 1 ≤ t - 1 + 1 := by omega
      rw [← sumR_extend hlen_t (fun a ha1 _ => by
        have hnot : ¬ (a ≤ d) := by omega
        simp [hnot])]
      have htrim :
          sumR (d + 1) (fun a =>
            if a ≤ d then
              (f.getD d 0 * FieldK.inv (CRing.natCast (fact d)) * CRing.natCast (choose d dx)) *
                CRing.intCast (altSign (d - a) * (choose d a : Int) * (a : Int) ^ dx)
            else 0) =
          (f.getD d 0 * FieldK.inv (CRing.natCast (fact d)) * CRing.natCast (choose d dx)) *
            CRing.intCast (sumInt (d + 1) (fun a => altSign (d - a) * (choose d a : Int) * (a : Int) ^ dx)) := by
        rw [intCast_sumIntK, ← sumR_mul_left]
        refine sumR_congr (fun a ha => by
          have had : a ≤ d := by omega
          simp [had])
      rw [htrim]
      have hid :
          sumInt (d + 1) (fun a => altSign (d - a) * (choose d a : Int) * (a : Int) ^ dx) =
          iterDiff d (fun y => (y : Int) ^ dx) 0 := by
        rw [iterDiff_eq_sum]
        refine sumInt_congr (fun a _ => by simp)
      rw [hid]
      by_cases hdR : dR = 0
      · subst hdR
        have hdeq : d = dx := Nat.zero_add dx
        rw [hdeq]
        have htop := (iterDiff_pow dx dx 0).2 rfl
        rw [htop, choose_self, CRing.natCast_one, CRing.mul_one, CRing.intCast_natCast,
            CRing.mul_assoc, FieldK.inv_mul (Char0Field.fact_ne_zero dx), CRing.mul_one]
        simp
      · have hlt : dx < d := by omega
        have hz := (iterDiff_pow dx d 0).1 hlt
        rw [hz, CRing.intCast_zero, CRing.mul_zero]
        simp [hdR]
    · have hzero :
          sumR (t - 1 + 1) (fun a =>
            (char0ShiftPoly t f a).getD d 0 *
              (CRing.natCast (choose d dx) * CRing.pow (CRing.natCast a) dx)) = 0 := by
        refine sumR_eq_zero (fun a _ => ?_)
        have hlen : (char0ShiftPoly t f a).length ≤ d := by
          unfold char0ShiftPoly; rw [List.length_ofFn]; omega
        have hget : (char0ShiftPoly t f a).getD d 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
        rw [hget, CRing.zero_mul]
      rw [hzero]
      by_cases hdR : dR = 0
      · subst hdR
        simp only [↓reduceIte]
        have hdx2 : 2 ≤ dx := by omega
        exact Classical.byContradiction fun hne => by
          have hle := hdeg dx hdx2 (fun h => hne h.symm)
          omega
      · simp [hdR]

/--
**Theorem `T10a` (Exact Characteristic-0 Two-Register Dichotomy — Vinciguerra Theorem 3.5):**
For EVERY characteristic-0 field `K`, EVERY access budget `t ≥ 1`, and EVERY polynomial `f : List K`,
  `InRPPass2K K t f  ↔  ∀ d : Nat, 2 ≤ d → f.getD d 0 ≠ 0 → d ≤ t - 1`.
-/
theorem rp_pass_two_char0_iff {K : Type u} [Char0Field K] (t : Nat) (ht : 1 ≤ t) (f : List K) :
    InRPPass2K K t f ↔ ∀ d : Nat, 2 ≤ d → f.getD d 0 ≠ 0 → d ≤ t - 1 :=
  ⟨rp_pass_two_char0_only_if t ht f, rp_pass_two_char0_if t ht f⟩

/-- Corollary (`t ≥ 2` degree-bound form): `InRPPass2K K t f ↔ ∀ d ≥ t, f.getD d 0 = 0`. -/
theorem rp_pass_two_char0_deg_iff {K : Type u} [Char0Field K] (t : Nat) (ht : 2 ≤ t) (f : List K) :
    InRPPass2K K t f ↔ ∀ d : Nat, t ≤ d → f.getD d 0 = 0 := by
  rw [rp_pass_two_char0_iff t (by omega) f]
  constructor
  · intro h d htd
    exact Classical.byContradiction fun hne => by
      have := h d (by omega) hne
      omega
  · intro h d _ hne
    exact Decidable.byContradiction fun hnot =>
      hne (h d (by omega))

/-- Monomial form of Vinciguerra Theorem 3.5 over ANY characteristic-0 field `K`:
for every `d ≥ 2` and `t ≥ 1`, `x^d ∈ RP^{pass}_K(2, t) ↔ d + 1 ≤ t`. -/
theorem rp_pass_two_char0_monomial_iff {K : Type u} [Char0Field K]
    (d t : Nat) (hd : 2 ≤ d) (ht : 1 ≤ t) :
    InRPPass2K K t (monomialK d) ↔ d + 1 ≤ t := by
  rw [rp_pass_two_char0_iff t ht (monomialK d)]
  constructor
  · intro h
    have h1 : (monomialK (K := K) d).getD d 0 ≠ 0 := by
      rw [monomialK_getD]
      simp only [↓reduceIte]
      exact fun hz => FieldK.zero_ne_one hz.symm
    have hle := h d hd h1
    omega
  · intro hle k _ hne
    rw [monomialK_getD] at hne
    by_cases hkd : k = d
    · subst hkd; omega
    · simp only [hkd, ↓reduceIte] at hne
      exact False.elim (hne rfl)

/-! ## 5. Theorem `T10b` & `T10c`: Literal `K`-Algebra Execution and `FPS (FPS K)` Completeness -/

/-- Ring homomorphism `φ : K → R` making a commutative ring `R` into a commutative `K`-algebra. -/
structure KHom (K : Type u) [CRing K] (R : Type u) [CRing R] where
  toFun : K → R
  map_zero : toFun 0 = 0
  map_one  : toFun 1 = 1
  map_add  : ∀ a b : K, toFun (a + b) = toFun a + toFun b
  map_mul  : ∀ a b : K, toFun (a * b) = toFun a * toFun b

def KHom.id (K : Type u) [CRing K] : KHom K K where
  toFun := fun a => a
  map_zero := rfl
  map_one  := rfl
  map_add  := fun _ _ => rfl
  map_mul  := fun _ _ => rfl

def FPS.constKHom {K R : Type u} [CRing K] [CRing R] (φ : KHom K R) : KHom K (FPS R) where
  toFun := fun a => FPS.const (φ.toFun a)
  map_zero := by rw [φ.map_zero]; exact FPS.const_zero
  map_one  := by rw [φ.map_one]; exact FPS.const_one
  map_add  := fun a b => by rw [φ.map_add, FPS.const_add]
  map_mul  := fun a b => by rw [φ.map_mul, FPS.const_mul]

section KAlg

variable {K R : Type u} [CRing K] [CRing R]

theorem KHom.map_pow (φ : KHom K R) (a : K) (n : Nat) :
    φ.toFun (CRing.pow a n) = CRing.pow (φ.toFun a) n := by
  induction n with
  | zero => exact φ.map_one
  | succ m ih => simp only [CRing.pow, φ.map_mul, ih]

theorem KHom.map_natCast (φ : KHom K R) (n : Nat) :
    φ.toFun (CRing.natCast n) = CRing.natCast n := by
  induction n with
  | zero => exact φ.map_zero
  | succ m ih =>
    change φ.toFun (CRing.natCast m + 1) = CRing.natCast m + 1
    rw [φ.map_add, ih, φ.map_one]

theorem KHom.map_sumR (φ : KHom K R) (n : Nat) (g : Nat → K) :
    φ.toFun (sumR n g) = sumR n (fun i => φ.toFun (g i)) := by
  induction n with
  | zero => exact φ.map_zero
  | succ m ih => rw [sumR_succ, φ.map_add, ih, sumR_succ]

/-- Direct literal evaluation of a polynomial `poly : List K` in any `K`-algebra `(R, φ)`. -/
def evalPolyKAlg (φ : KHom K R) (poly : List K) (t : R) : R :=
  sumR poly.length (fun k => φ.toFun (poly.getD k 0) * CRing.pow t k)

/-- Direct literal `K`-algebra execution of a single `Pass2KInstr K` (NO binomial formulas). -/
def Pass2KInstr.execAlg (φ : KHom K R) (x : R) : R × R → Pass2KInstr K → R × R
  | (o, r), .addOut poly      => (o + evalPolyKAlg φ poly r, r)
  | (o, r), .addWorkConst c   => (o, r + φ.toFun c)
  | (o, r), .addInputOut lam  => (o + φ.toFun lam * x, r)
  | (o, r), .addInputWork lam => (o, r + φ.toFun lam * x)

/-- Direct literal `K`-algebra execution of a `Pass2KProg`. -/
def Pass2KProg.execAlg (φ : KHom K R) (x : R) : List (Pass2KInstr K) → R × R → R × R
  | [], st => st
  | i :: rest, st => Pass2KProg.execAlg φ x rest (i.execAlg φ x st)

def evalState2KCoeff (φ : KHom K R) (D : Nat) (coeff : Nat → Nat → K) (u x : R) : R :=
  sumR (D + 1) (fun d =>
    sumR (d + 1) (fun dx =>
      φ.toFun (coeff (d - dx) dx) * (CRing.pow u (d - dx) * CRing.pow x dx)))

def Pass2KProg.maxDeg : List (Pass2KInstr K) → Nat
  | [] => 1
  | .addOut poly :: rest => max poly.length (Pass2KProg.maxDeg rest)
  | _ :: rest => Pass2KProg.maxDeg rest

omit [CRing K] in
private theorem Pass2KProg.maxDeg_pos (prog : List (Pass2KInstr K)) :
    1 ≤ Pass2KProg.maxDeg prog := by
  induction prog with
  | nil => exact Nat.le_refl 1
  | cons i rest ih =>
    cases i <;> simp only [Pass2KProg.maxDeg]
    · exact Nat.le_trans ih (Nat.le_max_right _ _)
    · exact ih
    · exact ih
    · exact ih

private theorem mul_five_reassocK (S C A X U : R) :
    S * (C * ((A * X) * U)) = (S * (C * A)) * (U * X) := by
  calc
    S * (C * ((A * X) * U))
        = S * (C * (A * (X * U))) := by rw [CRing.mul_assoc A X U]
    _   = S * (C * (A * (U * X))) := by rw [CRing.mul_comm X U]
    _   = S * ((C * A) * (U * X)) := by rw [← CRing.mul_assoc C A (U * X)]
    _   = (S * (C * A)) * (U * X) := (CRing.mul_assoc S (C * A) (U * X)).symm

theorem evalPolyKAlg_shift_eq_polyAtShiftCoeffK (φ : KHom K R)
    (poly : List K) (b a : K) (D : Nat) (hD : poly.length ≤ D + 1) (u x : R) :
    evalPolyKAlg φ poly (u + φ.toFun b + φ.toFun a * x) =
      evalState2KCoeff φ D (polyAtShiftCoeffK poly b a) u x := by
  have hbase : u + φ.toFun b + φ.toFun a * x = (u + φ.toFun a * x) + φ.toFun b := by
    calc
      u + φ.toFun b + φ.toFun a * x
          = u + (φ.toFun b + φ.toFun a * x) := CRing.add_assoc _ _ _
      _   = u + (φ.toFun a * x + φ.toFun b) := by rw [CRing.add_comm (φ.toFun b)]
      _   = (u + φ.toFun a * x) + φ.toFun b := (CRing.add_assoc _ _ _).symm
  unfold evalPolyKAlg evalState2KCoeff
  rw [hbase]
  have hterm : ∀ k < poly.length,
      φ.toFun (poly.getD k 0) * CRing.pow ((u + φ.toFun a * x) + φ.toFun b) k =
      sumR (D + 1) (fun d =>
        φ.toFun (poly.getD k 0 * CRing.natCast (choose k d) * CRing.pow b (k - d)) *
          CRing.pow (u + φ.toFun a * x) d) := by
    intro k hk
    rw [CRing.add_pow (u + φ.toFun a * x) (φ.toFun b) k, ← sumR_mul_left]
    have hle : k + 1 ≤ D + 1 := by omega
    rw [sumR_extend hle (fun d hd1 _ => by
      have hcz : choose k d = 0 := choose_eq_zero_of_lt (by omega)
      simp [hcz])]
    refine sumR_congr (fun d _ => ?_)
    rw [φ.map_mul, φ.map_mul, φ.map_natCast, φ.map_pow]
    calc
      φ.toFun (poly.getD k 0) *
          (CRing.natCast (choose k d) * (CRing.pow (u + φ.toFun a * x) d * CRing.pow (φ.toFun b) (k - d)))
          = (φ.toFun (poly.getD k 0) * CRing.natCast (choose k d)) *
              (CRing.pow (φ.toFun b) (k - d) * CRing.pow (u + φ.toFun a * x) d) := by
            rw [← CRing.mul_assoc, CRing.mul_comm (CRing.pow (u + φ.toFun a * x) d)]
      _   = (φ.toFun (poly.getD k 0) * CRing.natCast (choose k d) * CRing.pow (φ.toFun b) (k - d)) *
              CRing.pow (u + φ.toFun a * x) d := (CRing.mul_assoc _ _ _).symm
  rw [sumR_congr hterm, sumR_swap]
  refine sumR_congr (fun d _ => ?_)
  rw [sumR_mul_right, ← φ.map_sumR]
  rw [CRing.add_comm u (φ.toFun a * x), CRing.add_pow (φ.toFun a * x) u d, ← sumR_mul_left]
  refine sumR_congr (fun dx hdx => ?_)
  have hdd : d - dx + dx = d := by omega
  simp only [polyAtShiftCoeffK, hdd, φ.map_mul, φ.map_natCast, φ.map_pow, CRing.mul_pow]
  exact mul_five_reassocK _ _ _ _ _

theorem Pass2KProg.execAlg_from_eq_evalState2K (φ : KHom K R)
    (prog : List (Pass2KInstr K)) (D : Nat) (hD : Pass2KProg.maxDeg prog ≤ D)
    (st : State2K K) (o u x : R) :
    Pass2KProg.execAlg φ x prog
        (o + evalState2KCoeff φ D st.coeff u x, u + φ.toFun st.b + φ.toFun st.a * x) =
      let st' := Pass2KProg.execFrom prog st
      (o + evalState2KCoeff φ D st'.coeff u x, u + φ.toFun st'.b + φ.toFun st'.a * x) := by
  induction prog generalizing st with
  | nil => rfl
  | cons instr rest ih =>
    have hD_rest : Pass2KProg.maxDeg rest ≤ D := by
      cases instr <;> simp only [Pass2KProg.maxDeg] at hD
      · exact Nat.le_trans (Nat.le_max_right _ _) hD
      · exact hD
      · exact hD
      · exact hD
    cases instr with
    | addOut poly =>
      have hpoly : poly.length ≤ D + 1 := by
        simp only [Pass2KProg.maxDeg] at hD
        have := Nat.le_trans (Nat.le_max_left _ _) hD
        omega
      simp only [Pass2KProg.execAlg, Pass2KInstr.execAlg, Pass2KProg.execFrom, Pass2KInstr.exec]
      have hstep :
          (o + evalState2KCoeff φ D st.coeff u x) + evalPolyKAlg φ poly (u + φ.toFun st.b + φ.toFun st.a * x) =
          o + evalState2KCoeff φ D (fun dR dx => st.coeff dR dx + polyAtShiftCoeffK poly st.b st.a dR dx) u x := by
        rw [evalPolyKAlg_shift_eq_polyAtShiftCoeffK φ poly st.b st.a D hpoly u x, CRing.add_assoc]
        congr 1
        unfold evalState2KCoeff
        rw [← sumR_add]
        refine sumR_congr (fun d _ => ?_)
        rw [← sumR_add]
        refine sumR_congr (fun dx _ => ?_)
        rw [φ.map_add, CRing.right_distrib]
      rw [hstep]
      exact ih hD_rest { st with coeff := fun dR dx => st.coeff dR dx + polyAtShiftCoeffK poly st.b st.a dR dx }
    | addWorkConst c =>
      simp only [Pass2KProg.execAlg, Pass2KInstr.execAlg, Pass2KProg.execFrom, Pass2KInstr.exec]
      have hr :
          (u + φ.toFun st.b + φ.toFun st.a * x) + φ.toFun c =
          u + φ.toFun (st.b + c) + φ.toFun st.a * x := by
        rw [φ.map_add]
        calc
          (u + φ.toFun st.b + φ.toFun st.a * x) + φ.toFun c
              = (u + φ.toFun st.b) + (φ.toFun st.a * x + φ.toFun c) := CRing.add_assoc _ _ _
          _   = (u + φ.toFun st.b) + (φ.toFun c + φ.toFun st.a * x) := by
                rw [CRing.add_comm (φ.toFun st.a * x)]
          _   = ((u + φ.toFun st.b) + φ.toFun c) + φ.toFun st.a * x := (CRing.add_assoc _ _ _).symm
          _   = (u + (φ.toFun st.b + φ.toFun c)) + φ.toFun st.a * x := by
                rw [CRing.add_assoc u]
      rw [hr]
      exact ih hD_rest { st with b := st.b + c }
    | addInputWork lam =>
      simp only [Pass2KProg.execAlg, Pass2KInstr.execAlg, Pass2KProg.execFrom, Pass2KInstr.exec]
      have hr :
          (u + φ.toFun st.b + φ.toFun st.a * x) + φ.toFun lam * x =
          u + φ.toFun st.b + φ.toFun (st.a + lam) * x := by
        rw [φ.map_add, CRing.right_distrib, CRing.add_assoc]
      rw [hr]
      exact ih hD_rest { st with a := st.a + lam }
    | addInputOut lam =>
      have hD1 : 1 ≤ D := Nat.le_trans (Pass2KProg.maxDeg_pos rest) hD_rest
      simp only [Pass2KProg.execAlg, Pass2KInstr.execAlg, Pass2KProg.execFrom, Pass2KInstr.exec]
      have hlam :
          evalState2KCoeff φ D (fun dR dx => if dR = 0 ∧ dx = 1 then lam else 0) u x =
          φ.toFun lam * x := by
        unfold evalState2KCoeff
        have hinner : ∀ d < D + 1,
            sumR (d + 1) (fun dx =>
              φ.toFun (if d - dx = 0 ∧ dx = 1 then lam else 0) *
                (CRing.pow u (d - dx) * CRing.pow x dx)) =
            if d = 1 then φ.toFun lam * x else 0 := by
          intro d _
          by_cases hd1 : d = 1
          · subst hd1
            simp [sumR, CRing.pow, CRing.zero_add, CRing.one_mul, φ.map_zero]
          · simp only [hd1, ↓reduceIte]
            refine sumR_eq_zero (fun dx _ => ?_)
            have hcond : ¬ (d - dx = 0 ∧ dx = 1) := by omega
            simp [hcond, φ.map_zero]
        rw [sumR_congr hinner]
        exact sumR_single (by omega) (φ.toFun lam * x)
      have hstep :
          (o + evalState2KCoeff φ D st.coeff u x) + φ.toFun lam * x =
          o + evalState2KCoeff φ D (fun dR dx => st.coeff dR dx + if dR = 0 ∧ dx = 1 then lam else 0) u x := by
        rw [← hlam, CRing.add_assoc]
        congr 1
        unfold evalState2KCoeff
        rw [← sumR_add]
        refine sumR_congr (fun d _ => ?_)
        rw [← sumR_add]
        refine sumR_congr (fun dx _ => ?_)
        rw [φ.map_add, CRing.right_distrib]
      rw [hstep]
      exact ih hD_rest { st with coeff := fun dR dx => st.coeff dR dx + if dR = 0 ∧ dx = 1 then lam else 0 }

theorem Pass2KProg.execAlg_eq_evalState2K (φ : KHom K R)
    (prog : List (Pass2KInstr K)) (D : Nat) (hD : Pass2KProg.maxDeg prog ≤ D)
    (o u x : R) :
    Pass2KProg.execAlg φ x prog (o, u) =
      let st := Pass2KProg.exec prog
      (o + evalState2KCoeff φ D st.coeff u x, u + φ.toFun st.b + φ.toFun st.a * x) := by
  have hinit :
      (o, u) =
      (o + evalState2KCoeff φ D (fun _ _ => 0) u x,
       u + φ.toFun 0 + φ.toFun 0 * x) := by
    have hcz : evalState2KCoeff φ D (fun _ _ => 0) u x = 0 := by
      unfold evalState2KCoeff
      refine sumR_eq_zero (fun _ _ => sumR_eq_zero (fun _ _ => by simp [φ.map_zero]))
    simp [hcz, φ.map_zero]
  conv => lhs; rw [hinit]
  exact Pass2KProg.execAlg_from_eq_evalState2K φ prog D hD ⟨0, 0, fun _ _ => 0⟩ o u x

end KAlg

private theorem polyAtShiftCoeffK_zero_of_ge {K : Type u} [CRing K]
    (poly : List K) (b a : K) (dR dx : Nat) (hge : poly.length ≤ dR + dx) :
    polyAtShiftCoeffK poly b a dR dx = 0 := by
  have hz : sumR poly.length
      (fun k => poly.getD k 0 * CRing.natCast (choose k (dR + dx)) * CRing.pow b (k - (dR + dx))) = 0 :=
    sumR_eq_zero (fun k hk => by
      have hcz : choose k (dR + dx) = 0 := choose_eq_zero_of_lt (by omega)
      simp [hcz])
  unfold polyAtShiftCoeffK
  dsimp only
  rw [hz, CRing.zero_mul]

private theorem Pass2KProg.execFrom_coeff_zero_of_gt {K : Type u} [CRing K]
    (prog : List (Pass2KInstr K)) (D : Nat) (hD : Pass2KProg.maxDeg prog ≤ D)
    (st : State2K K) (hst : ∀ dR dx, D < dR + dx → st.coeff dR dx = 0) :
    ∀ dR dx, D < dR + dx → (Pass2KProg.execFrom prog st).coeff dR dx = 0 := by
  induction prog generalizing st with
  | nil => exact hst
  | cons instr rest ih =>
    have hD_rest : Pass2KProg.maxDeg rest ≤ D := by
      cases instr <;> simp only [Pass2KProg.maxDeg] at hD
      · exact Nat.le_trans (Nat.le_max_right _ _) hD
      · exact hD
      · exact hD
      · exact hD
    cases instr with
    | addOut poly =>
      have hpoly : poly.length ≤ D := by
        simp only [Pass2KProg.maxDeg] at hD
        exact Nat.le_trans (Nat.le_max_left _ _) hD
      exact ih hD_rest _ (fun dR dx hgt => by
        simp [Pass2KInstr.exec, hst dR dx hgt, polyAtShiftCoeffK_zero_of_ge poly st.b st.a dR dx (by omega)])
    | addWorkConst _ => exact ih hD_rest _ hst
    | addInputWork _ => exact ih hD_rest _ hst
    | addInputOut _ =>
      have hD1 : 1 ≤ D := Nat.le_trans (Pass2KProg.maxDeg_pos rest) hD_rest
      exact ih hD_rest _ (fun dR dx hgt => by
        have hcond : ¬ (dR = 0 ∧ dx = 1) := by omega
        simp [Pass2KInstr.exec, hst dR dx hgt, hcond])

theorem Pass2KProg.exec_coeff_zero_of_gt {K : Type u} [CRing K]
    (prog : List (Pass2KInstr K)) (dR dx : Nat) (hgt : Pass2KProg.maxDeg prog < dR + dx) :
    (Pass2KProg.exec prog).coeff dR dx = 0 :=
  Pass2KProg.execFrom_coeff_zero_of_gt prog (Pass2KProg.maxDeg prog) (Nat.le_refl _)
    ⟨0, 0, fun _ _ => 0⟩ (fun _ _ _ => rfl) dR dx hgt

private theorem fps2_monomial_coeffK {K : Type u} [CRing K] (a : K) (dR dx j i : Nat) :
    ((FPS.const (FPS.const a) *
      (CRing.pow (FPS.const FPS.var) dR * CRing.pow (FPS.var : FPS (FPS K)) dx)).coeff j).coeff i =
      if j = dx ∧ i = dR then a else 0 := by
  rw [FPS.const_pow, ← CRing.mul_assoc, ← FPS.const_mul, FPS.const_mul_coeff, FPS.var_pow_coeff]
  by_cases hj : j = dx
  · subst hj
    simp only [↓reduceIte, CRing.mul_one, true_and]
    rw [FPS.const_mul_coeff, FPS.var_pow_coeff]
    by_cases hi : i = dR <;> simp [hi]
  · simp only [hj, ↓reduceIte, CRing.mul_zero, false_and]
    rfl

private theorem evalState2KCoeff_fps2_coeff {K : Type u} [CRing K]
    (D : Nat) (coeff : Nat → Nat → K) (dR dx : Nat) :
    ((evalState2KCoeff (FPS.constKHom (FPS.constKHom (KHom.id K))) D coeff
        (FPS.const FPS.var) (FPS.var : FPS (FPS K))).coeff dx).coeff dR =
      if dR + dx ≤ D then coeff dR dx else 0 := by
  unfold evalState2KCoeff
  rw [FPS.sumR_coeff, FPS.sumR_coeff]
  have houter : ∀ d < D + 1,
      (sumR (d + 1) (fun dx' =>
        (FPS.constKHom (FPS.constKHom (KHom.id K))).toFun (coeff (d - dx') dx') *
          (CRing.pow (FPS.const FPS.var) (d - dx') * CRing.pow (FPS.var : FPS (FPS K)) dx'))
        |>.coeff dx).coeff dR =
      if d = dR + dx then coeff dR dx else 0 := by
    intro d _
    rw [FPS.sumR_coeff, FPS.sumR_coeff]
    have hinner : ∀ dx' < d + 1,
        (((FPS.constKHom (FPS.constKHom (KHom.id K))).toFun (coeff (d - dx') dx') *
          (CRing.pow (FPS.const FPS.var) (d - dx') * CRing.pow (FPS.var : FPS (FPS K)) dx')).coeff dx).coeff dR =
        if dx' = dx then (if d = dR + dx then coeff dR dx else 0) else 0 := by
      intro dx' _
      change ((FPS.const (FPS.const (coeff (d - dx') dx')) *
        (CRing.pow (FPS.const FPS.var) (d - dx') * CRing.pow (FPS.var : FPS (FPS K)) dx')).coeff dx).coeff dR = _
      rw [fps2_monomial_coeffK]
      by_cases h1 : dx' = dx
      · subst h1
        by_cases h2 : d = dR + dx'
        · subst h2
          have hsub : dR + dx' - dx' = dR := Nat.add_sub_cancel dR dx'
          simp [hsub]
        · have hne : dR ≠ d - dx' := by omega
          simp [h2, hne]
      · have hne : dx ≠ dx' := fun h => h1 h.symm
        simp [h1, hne]
    rw [sumR_congr hinner]
    by_cases hdx_lt : dx < d + 1
    · exact sumR_single hdx_lt _
    · have hne : d ≠ dR + dx := by omega
      simp only [hne, ↓reduceIte]
      exact sumR_eq_zero (fun dx' _ => by
        have hne' : dx' ≠ dx := by omega
        simp [hne'])
  rw [sumR_congr houter]
  by_cases hle : dR + dx ≤ D
  · simp only [hle, ↓reduceIte]
    exact sumR_single (by omega) _
  · simp only [hle, ↓reduceIte]
    exact sumR_eq_zero (fun d _ => by
      have hne : d ≠ dR + dx := by omega
      simp [hne])

private theorem evalPolyKAlg_fps2_coeff {K : Type u} [CRing K] (f : List K) (dR dx : Nat) :
    ((evalPolyKAlg (FPS.constKHom (FPS.constKHom (KHom.id K))) f
        (FPS.var : FPS (FPS K))).coeff dx).coeff dR =
      if dR = 0 then f.getD dx 0 else 0 := by
  unfold evalPolyKAlg
  rw [FPS.sumR_coeff, FPS.sumR_coeff]
  have hterm : ∀ k < f.length,
      (((FPS.constKHom (FPS.constKHom (KHom.id K))).toFun (f.getD k 0) *
        CRing.pow (FPS.var : FPS (FPS K)) k).coeff dx).coeff dR =
      if k = dx then (if dR = 0 then f.getD dx 0 else 0) else 0 := by
    intro k _
    change ((FPS.const (FPS.const (f.getD k 0)) * CRing.pow (FPS.var : FPS (FPS K)) k).coeff dx).coeff dR = _
    rw [FPS.const_mul_coeff, FPS.var_pow_coeff]
    by_cases hk : k = dx
    · subst hk
      simp only [↓reduceIte, CRing.mul_one]
      rfl
    · have hne : dx ≠ k := fun h => hk h.symm
      simp only [hk, hne, ↓reduceIte, CRing.mul_zero]
      rfl
  rw [sumR_congr hterm]
  by_cases hlt : dx < f.length
  · exact sumR_single hlt _
  · have hnone : f[dx]? = none := List.getElem?_eq_none (by omega)
    have hget : f.getD dx 0 = 0 := by simp [List.getD, hnone]
    have hrhs : (if dR = 0 then f.getD dx 0 else 0) = (0 : K) := by
      rw [hget]; split <;> rfl
    rw [hrhs]
    exact sumR_eq_zero (fun k _ => by
      have hne : k ≠ dx := by omega
      simp [hne])

/-- **Theorem `T10b` (Exact Bi-Directional Equivalence for `Pass2KProg` via `FPS (FPS K)`):** -/
theorem pass2k_clean_iff_alg_exec {K : Type u} [CRing K]
    (prog : List (Pass2KInstr K)) (f : List K) :
    CleanlyComputes2K K prog f ↔
      ∀ (R : Type u) [CRing R] (φ : KHom K R) (o u x : R),
        Pass2KProg.execAlg φ x prog (o, u) = (o + evalPolyKAlg φ f x, u) := by
  constructor
  · rintro ⟨hb, ha, hcoeff⟩ R _ φ o u x
    let D := max (Pass2KProg.maxDeg prog) f.length
    have hD : Pass2KProg.maxDeg prog ≤ D := Nat.le_max_left _ _
    have hfD : f.length ≤ D + 1 := by
      have := Nat.le_max_right (Pass2KProg.maxDeg prog) f.length
      omega
    rw [Pass2KProg.execAlg_eq_evalState2K φ prog D hD o u x]
    have hO : evalState2KCoeff φ D (Pass2KProg.exec prog).coeff u x = evalPolyKAlg φ f x := by
      unfold evalState2KCoeff evalPolyKAlg
      have hinner : ∀ d < D + 1,
          sumR (d + 1) (fun dx =>
            φ.toFun ((Pass2KProg.exec prog).coeff (d - dx) dx) *
              (CRing.pow u (d - dx) * CRing.pow x dx)) =
          φ.toFun (f.getD d 0) * CRing.pow x d := by
        intro d _
        have hterm : ∀ dx < d + 1,
            φ.toFun ((Pass2KProg.exec prog).coeff (d - dx) dx) *
              (CRing.pow u (d - dx) * CRing.pow x dx) =
            if dx = d then φ.toFun (f.getD d 0) * CRing.pow x d else 0 := by
          intro dx hdx
          rw [hcoeff (d - dx) dx]
          by_cases hEq : dx = d
          · subst hEq; simp [CRing.one_mul]
          · have hsub : d - dx ≠ 0 := by omega
            simp [hEq, hsub, φ.map_zero]
        rw [sumR_congr hterm]
        exact sumR_single (Nat.lt_succ_self d) _
      rw [sumR_congr hinner]
      symm
      exact sumR_extend hfD (fun d hd _ => by
        have hnone : f[d]? = none := List.getElem?_eq_none hd
        simp [List.getD, hnone, φ.map_zero])
    simp [hb, ha, φ.map_zero, hO]
  · intro hexec
    let R2 := FPS (FPS K)
    let φ2 : KHom K R2 := FPS.constKHom (FPS.constKHom (KHom.id K))
    let U : R2 := FPS.const FPS.var
    let X : R2 := FPS.var
    let D := Pass2KProg.maxDeg prog
    have hrun := hexec R2 φ2 0 U X
    rw [Pass2KProg.execAlg_eq_evalState2K φ2 prog D (Nat.le_refl D) 0 U X] at hrun
    have h1 : evalState2KCoeff φ2 D (Pass2KProg.exec prog).coeff U X = evalPolyKAlg φ2 f X := by
      have hfst := congrArg Prod.fst hrun
      simpa [CRing.zero_add] using hfst
    have h2 : U + φ2.toFun (Pass2KProg.exec prog).b + φ2.toFun (Pass2KProg.exec prog).a * X = U :=
      congrArg Prod.snd hrun
    have h2z : φ2.toFun (Pass2KProg.exec prog).b + φ2.toFun (Pass2KProg.exec prog).a * X = 0 := by
      apply CRing.add_left_cancel (a := U)
      rw [← CRing.add_assoc, h2, CRing.add_zero]
    have hb : (Pass2KProg.exec prog).b = 0 := by
      have hc := congrArg (fun s : R2 => (s.coeff 0).coeff 0) h2z
      have hcoeff :
          ((φ2.toFun (Pass2KProg.exec prog).b + φ2.toFun (Pass2KProg.exec prog).a * X).coeff 0).coeff 0 =
          (Pass2KProg.exec prog).b := by
        change (FPS.const (FPS.const (Pass2KProg.exec prog).b) |>.coeff 0).coeff 0 +
          ((FPS.const (FPS.const (Pass2KProg.exec prog).a) * X).coeff 0).coeff 0 = _
        rw [FPS.const_mul_coeff]
        have hx0 : (X.coeff 0 : FPS K) = 0 := rfl
        rw [hx0, CRing.mul_zero]
        change (Pass2KProg.exec prog).b + (0 : K) = _
        exact CRing.add_zero _
      rw [hcoeff] at hc
      exact hc
    have ha : (Pass2KProg.exec prog).a = 0 := by
      have hc := congrArg (fun s : R2 => (s.coeff 1).coeff 0) h2z
      have hcoeff :
          ((φ2.toFun (Pass2KProg.exec prog).b + φ2.toFun (Pass2KProg.exec prog).a * X).coeff 1).coeff 0 =
          (Pass2KProg.exec prog).a := by
        change (FPS.const (FPS.const (Pass2KProg.exec prog).b) |>.coeff 1).coeff 0 +
          ((FPS.const (FPS.const (Pass2KProg.exec prog).a) * X).coeff 1).coeff 0 = _
        rw [FPS.const_mul_coeff]
        have hx1 : (X.coeff 1 : FPS K) = 1 := rfl
        rw [hx1, CRing.mul_one]
        change (0 : K) + (Pass2KProg.exec prog).a = _
        exact CRing.zero_add _
      rw [hcoeff] at hc
      exact hc
    refine ⟨hb, ha, fun dR dx => ?_⟩
    have hce := congrArg (fun s : R2 => (s.coeff dx).coeff dR) h1
    rw [evalState2KCoeff_fps2_coeff, evalPolyKAlg_fps2_coeff] at hce
    by_cases hle : dR + dx ≤ D
    · simp only [hle, ↓reduceIte] at hce
      exact hce
    · have hgt : D < dR + dx := by omega
      simp only [hle, ↓reduceIte] at hce
      rw [Pass2KProg.exec_coeff_zero_of_gt prog dR dx hgt]
      exact hce

/--
**Theorem `T10c` (Direct Literal-Ring Vinciguerra Theorem 3.5 — Zero Symbolic Intermediates):**
Over EVERY characteristic-0 field `K`, every `t ≥ 1`, and every polynomial `f : List K`,
literal `K`-algebra execution of a `≤ t`-access passive 2-register program cleanly computes `f`
over every commutative `K`-algebra `(R, φ)` iff every `d ≥ 2` with `f[d] ≠ 0` satisfies `d ≤ t - 1`.
-/
theorem rp_pass_two_char0_literal_alg_iff {K : Type u} [Char0Field K]
    (t : Nat) (ht : 1 ≤ t) (f : List K) :
    (∃ prog : List (Pass2KInstr K), Pass2KProg.accesses prog ≤ t ∧
      ∀ (R : Type u) [CRing R] (φ : KHom K R) (o u x : R),
        Pass2KProg.execAlg φ x prog (o, u) = (o + evalPolyKAlg φ f x, u)) ↔
      ∀ d : Nat, 2 ≤ d → f.getD d 0 ≠ 0 → d ≤ t - 1 := by
  have hEq :
      (∃ prog : List (Pass2KInstr K), Pass2KProg.accesses prog ≤ t ∧
        ∀ (R : Type u) [CRing R] (φ : KHom K R) (o u x : R),
          Pass2KProg.execAlg φ x prog (o, u) = (o + evalPolyKAlg φ f x, u)) ↔
      InRPPass2K K t f := by
    constructor
    · rintro ⟨prog, hacc, hexec⟩
      exact ⟨prog, hacc, (pass2k_clean_iff_alg_exec prog f).2 hexec⟩
    · rintro ⟨prog, hacc, hclean⟩
      exact ⟨prog, hacc, (pass2k_clean_iff_alg_exec prog f).1 hclean⟩
  exact hEq.trans (rp_pass_two_char0_iff t ht f)

end

end Catalytic
