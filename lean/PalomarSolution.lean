module
-- SPDX-License-Identifier: Apache-2.0

public import Catalytic
public import Solution
import all Catalytic.BilinearFrobenius
import all Catalytic.BalancedProduct

/-!
# Palomar Comparator Solution (`catalytic-register-frontiers`)

Complete kernel-checked implementation of all 28 Palomar Registry Comparator theorems (`T1`–`T13`),
discharged directly from the verified `Catalytic.*` and `Solution` proof library.
The definition block below matches the standalone Comparator specification verbatim.
-/

namespace Catalytic.Palomar
@[expose] public section
universe u

class CRing (R : Type u) extends Add R, Mul R, Neg R, Zero R, One R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_neg : ∀ a : R, a + (-a) = 0
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
def CRing.natCast {R : Type u} [CRing R] : Nat → R
  | 0 => 0 | n + 1 => CRing.natCast n + 1
def CRing.intCast {R : Type u} [CRing R] : Int → R
  | Int.ofNat n => CRing.natCast n | Int.negSucc n => -(CRing.natCast (n + 1))
def CRing.pow {R : Type u} [CRing R] (a : R) : Nat → R
  | 0 => 1 | n + 1 => CRing.pow a n * a
class Char2CRing (R : Type u) extends CRing R where
  add_self : ∀ a : R, a + a = 0

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
def fact : Nat → Nat | 0 => 1 | n + 1 => (n + 1) * fact n
def choose : Nat → Nat → Nat
  | _, 0 => 1 | 0, _ + 1 => 0 | n + 1, k + 1 => choose n k + choose n (k + 1)
def sumNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with | 0 => 0 | m + 1 => sumNat m f + f m
def digitSumFuel (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if 2 ≤ p then (if n = 0 then 0 else n % p + digitSumFuel p fuel (n / p)) else n
def digitSum (p n : Nat) : Nat := digitSumFuel p (n + 1) n
def baseDigitsFuel (δ : Nat) : Nat → Nat → List Nat
  | 0, N => [N]
  | fuel + 1, N => if N < δ then [N] else (N % δ) :: baseDigitsFuel δ fuel (N / δ)
def baseDigits (δ N : Nat) : List Nat := baseDigitsFuel δ (N + 1) N

-- Two-register passive programs over `𝔽_p` (Vinciguerra Def. 2.2)
inductive Pass2Instr where
  | addOut (poly : List Nat) | addWorkConst (c : Nat)
  | addInputOut (lam : Nat)  | addInputWork (lam : Nat)
def Pass2Prog.accesses : List Pass2Instr → Nat
  | [] => 0
  | .addOut _ :: rest | .addWorkConst _ :: rest => Pass2Prog.accesses rest
  | .addInputOut _ :: rest | .addInputWork _ :: rest => 1 + Pass2Prog.accesses rest
def polyAtShiftCoeff (poly : List Nat) (b a dR dx : Nat) : Nat :=
  let d := dR + dx
  (sumNat poly.length (fun k => poly.getD k 0 * choose k d * b ^ (k - d))) * (choose d dx * a ^ dx)
structure State2 where
  b : Nat
  a : Nat
  coeff : Nat → Nat → Nat
def Pass2Instr.exec (p : Nat) (st : State2) : Pass2Instr → State2
  | .addOut poly =>
    { st with coeff := fun dR dx => (st.coeff dR dx + polyAtShiftCoeff poly st.b st.a dR dx) % p }
  | .addWorkConst c => { st with b := (st.b + c) % p }
  | .addInputOut lam =>
    { st with coeff := fun dR dx => (st.coeff dR dx + if dR = 0 ∧ dx = 1 then lam else 0) % p }
  | .addInputWork lam => { st with a := (st.a + lam) % p }
def Pass2Prog.execFrom (p : Nat) : List Pass2Instr → State2 → State2
  | [], st => st | i :: rest, st => Pass2Prog.execFrom p rest (i.exec p st)
def Pass2Prog.exec (p : Nat) (prog : List Pass2Instr) : State2 :=
  Pass2Prog.execFrom p prog ⟨0, 0, fun _ _ => 0⟩
def CleanlyComputes2 (p : Nat) (prog : List Pass2Instr) (f : List Nat) : Prop :=
  let st := Pass2Prog.exec p prog
  st.b % p = 0 ∧ st.a % p = 0 ∧
  ∀ dR dx : Nat, st.coeff dR dx % p = (if dR = 0 then f.getD dx 0 else 0) % p
def InRPPass2 (p t : Nat) (f : List Nat) : Prop :=
  ∃ prog : List Pass2Instr, Pass2Prog.accesses prog ≤ t ∧ CleanlyComputes2 p prog f
def monomial (d : Nat) : List Nat := List.replicate d 0 ++ [1]
def sumR {R : Type u} [CRing R] : Nat → (Nat → R) → R
  | 0, _ => 0 | n + 1, f => sumR n f + f n
def evalPolyR {R : Type u} [CRing R] (poly : List Nat) (t : R) : R :=
  sumR poly.length (fun k => CRing.natCast (poly.getD k 0) * CRing.pow t k)
def Pass2Instr.execRing {R : Type u} [CRing R] (x : R) : R × R → Pass2Instr → R × R
  | (o, r), .addOut poly      => (o + evalPolyR poly r, r)
  | (o, r), .addWorkConst c   => (o, r + CRing.natCast c)
  | (o, r), .addInputOut lam  => (o + CRing.natCast lam * x, r)
  | (o, r), .addInputWork lam => (o, r + CRing.natCast lam * x)
def Pass2Prog.execRing {R : Type u} [CRing R] (x : R) : List Pass2Instr → R × R → R × R
  | [], st => st | i :: rest, st => Pass2Prog.execRing x rest (i.execRing x st)

-- Strictly bilinear passive programs (`T2`)
inductive BilinInstr (n : Nat) where
  | mulAdd (dst a b : Fin n) | addInput (dst : Fin n)
def BilinProg.accesses {n : Nat} : List (BilinInstr n) → Nat
  | [] => 0 | .mulAdd _ _ _ :: rest => BilinProg.accesses rest | .addInput _ :: rest => 1 + BilinProg.accesses rest
def BilinProg.bilinOps {n : Nat} : List (BilinInstr n) → Nat
  | [] => 0 | .mulAdd _ _ _ :: rest => 1 + BilinProg.bilinOps rest | .addInput _ :: rest => BilinProg.bilinOps rest
def BilinInstr.isValidPassive {n : Nat} : BilinInstr n → Prop
  | .mulAdd dst a b => dst ≠ a ∧ dst ≠ b ∧ a.val ≠ 0 ∧ b.val ≠ 0 | .addInput _ => True
def BilinInstr.exec {n : Nat} {R : Type u} [CRing R] (x : R) (st : Fin n → R) :
    BilinInstr n → (Fin n → R)
  | .mulAdd dst a b => fun i => if i = dst then st dst + st a * st b else st i
  | .addInput dst   => fun i => if i = dst then st dst + x else st i
def BilinProg.exec {n : Nat} {R : Type u} [CRing R] (x : R) :
    List (BilinInstr n) → (Fin n → R) → (Fin n → R)
  | [], st => st | instr :: rest, st => BilinProg.exec x rest (instr.exec x st)

-- Three- and four-register passive powering and streaming (`T3a`–`T3i`)
inductive Pass3InstrR (R : Type u) where
  | addOut (terms : List (Nat × Nat × R)) | addWorkV (coeff : R) (deg : Nat) | addInputU (alpha : R)
def Pass3Prog.accesses {R : Type u} : List (Pass3InstrR R) → Nat
  | [] => 0
  | .addOut _ :: rest | .addWorkV _ _ :: rest => Pass3Prog.accesses rest
  | .addInputU _ :: rest => 1 + Pass3Prog.accesses rest
def evalBivar {R : Type u} [CRing R] (u v : R) : List (Nat × Nat × R) → R
  | [] => 0 | (a, b, c) :: rest => c * (CRing.pow u a * CRing.pow v b) + evalBivar u v rest
def Pass3InstrR.exec {R : Type u} [CRing R] (x : R) (st : R × R × R) : Pass3InstrR R → R × R × R
  | .addOut terms => (st.1 + evalBivar st.2.1 st.2.2 terms, st.2.1, st.2.2)
  | .addWorkV c d => (st.1, st.2.1, st.2.2 + c * CRing.pow st.2.1 d)
  | .addInputU α  => (st.1, st.2.1 + α * x, st.2.2)
def Pass3Prog.exec {R : Type u} [CRing R] (x : R) : List (Pass3InstrR R) → (R × R × R) → (R × R × R)
  | [], st => st | i :: rest, st => Pass3Prog.exec x rest (i.exec x st)
inductive Work3Instr (R : Type u) where
  | addX (dst : Fin 3) (c : R) | addPoly (dst : Fin 3) (terms : List (Nat × Nat × R))
def Work3Prog.accesses {R : Type u} : List (Work3Instr R) → Nat
  | [] => 0 | .addX _ _ :: rest => 1 + Work3Prog.accesses rest | .addPoly _ _ :: rest => Work3Prog.accesses rest
def Work3Instr.exec {R : Type u} [CRing R] (x : R) (st : R × R × R) : Work3Instr R → R × R × R
  | .addX dst c => match dst.val with
    | 0 => (st.1 + c * x, st.2.1, st.2.2) | 1 => (st.1, st.2.1 + c * x, st.2.2) | _ => (st.1, st.2.1, st.2.2 + c * x)
  | .addPoly dst terms => match dst.val with
    | 0 => (st.1 + evalBivar st.2.1 st.2.2 terms, st.2.1, st.2.2)
    | 1 => (st.1, st.2.1 + evalBivar st.2.2 st.1 terms, st.2.2)
    | _ => (st.1, st.2.1, st.2.2 + evalBivar st.1 st.2.1 terms)
inductive Pass4Instr (R : Type u) where
  | work (w : Work3Instr R) | outAddPow (coeff : R) (deg : Nat)
def Pass4Prog.accesses {R : Type u} : List (Pass4Instr R) → Nat
  | [] => 0
  | .work w :: rest => Work3Prog.accesses [w] + Pass4Prog.accesses rest
  | .outAddPow _ _ :: rest => Pass4Prog.accesses rest
def Pass4Instr.exec {R : Type u} [CRing R] (x : R) (st : R × R × R × R) : Pass4Instr R → R × R × R × R
  | .work w => let w' := w.exec x st.2; (st.1, w'.1, w'.2.1, w'.2.2)
  | .outAddPow coeff d => (st.1 + coeff * CRing.pow st.2.1 d, st.2.1, st.2.2.1, st.2.2.2)
def Pass4Prog.exec {R : Type u} [CRing R] (x : R) : List (Pass4Instr R) → (R × R × R × R) → (R × R × R × R)
  | [], st => st | i :: rest, st => Pass4Prog.exec x rest (i.exec x st)
instance instCRingFinFun {n : Nat} {R : Type u} [CRing R] : CRing (Fin n → R) where
  zero := fun _ => 0
  one := fun _ => 1
  add f g i := f i + g i
  mul f g i := f i * g i
  neg f i := -(f i)
  add_assoc a b c := funext fun i => CRing.add_assoc (a i) (b i) (c i)
  add_comm a b := funext fun i => CRing.add_comm (a i) (b i)
  zero_add a := funext fun i => CRing.zero_add (a i)
  add_neg a := funext fun i => CRing.add_neg (a i)
  mul_assoc a b c := funext fun i => CRing.mul_assoc (a i) (b i) (c i)
  mul_comm a b := funext fun i => CRing.mul_comm (a i) (b i)
  one_mul a := funext fun i => CRing.one_mul (a i)
  left_distrib a b c := funext fun i => CRing.left_distrib (a i) (b i) (c i)
def sumFin {n : Nat} {R : Type u} [CRing R] (v : Fin n → R) : R :=
  sumR n (fun j => if h : j < n then v ⟨j, h⟩ else 0)

-- Balanced zero-workspace bilinear product (`T4`)
inductive CatOp where
  | addInput (dst : Nat) (sign : Int) (varIdx : Nat) | addProd (dst a b : Nat) (sign : Int)
def CatOp.isStrictValid : CatOp → Prop
  | .addInput _ s _ => s = 1 ∨ s = -1
  | .addProd dst a b s => (s = 1 ∨ s = -1) ∧ dst ≠ a ∧ dst ≠ b ∧ a ≠ b
def CatOp.usesOnly (regs : List Nat) : CatOp → Prop
  | .addInput dst _ _ => dst ∈ regs
  | .addProd dst a b _ => dst ∈ regs ∧ a ∈ regs ∧ b ∈ regs
def CatOp.exec {R : Type u} [CRing R] (xs : Nat → R) (st : Nat → R) : CatOp → (Nat → R)
  | .addInput dst s v  => fun r => if r = dst then st dst + CRing.intCast s * xs v else st r
  | .addProd dst a b s => fun r => if r = dst then st dst + CRing.intCast s * (st a * st b) else st r
def CatProg.exec {R : Type u} [CRing R] (xs : Nat → R) : List CatOp → (Nat → R) → (Nat → R)
  | [], st => st | op :: rest, st => CatProg.exec xs rest (op.exec xs st)
def rangeProd {R : Type u} [CRing R] (xs : Nat → R) (offset : Nat) : Nat → R
  | 0 => 1 | n + 1 => rangeProd xs offset n * xs (offset + n)

-- Four-register passive (`T6b`), char-p 3-access (`T8a`), NCRing Ben-Or–Cleve (`T8c`), Quantum Kickback (`T9b`)
inductive Pass4FullInstrR (R : Type u) where
  | addOut (terms : List (Nat × Nat × Nat × R)) | addY2 (coeff : R) | addY3 (c12 c3 : R) | addInputY1 (alpha : R)
def Pass4FullProg.accesses {R : Type u} : List (Pass4FullInstrR R) → Nat
  | [] => 0 | .addInputY1 _ :: rest => 1 + Pass4FullProg.accesses rest | _ :: rest => Pass4FullProg.accesses rest
def evalTrivar {R : Type u} [CRing R] (y1 y2 y3 : R) : List (Nat × Nat × Nat × R) → R
  | [] => 0
  | (e1, e2, e3, c) :: rest => c * (CRing.pow y1 e1 * (CRing.pow y2 e2 * CRing.pow y3 e3)) + evalTrivar y1 y2 y3 rest
def Pass4FullInstrR.exec {R : Type u} [CRing R] (x : R) (st : R × R × R × R) : Pass4FullInstrR R → R × R × R × R
  | .addOut terms => (st.1 + evalTrivar st.2.1 st.2.2.1 st.2.2.2 terms, st.2.1, st.2.2.1, st.2.2.2)
  | .addY2 c => (st.1, st.2.1, st.2.2.1 + c * CRing.pow st.2.1 2, st.2.2.2)
  | .addY3 c12 c3 => (st.1, st.2.1, st.2.2.1, st.2.2.2 + (c12 * (st.2.1 * st.2.2.1) + c3 * CRing.pow st.2.1 3))
  | .addInputY1 α => (st.1, st.2.1 + α * x, st.2.2.1, st.2.2.2)
def Pass4FullProg.exec {R : Type u} [CRing R] (x : R) : List (Pass4FullInstrR R) → (R × R × R × R) → (R × R × R × R)
  | [], st => st | i :: rest, st => Pass4FullProg.exec x rest (i.exec x st)
inductive Pass3CharPInstr (R : Type u) where
  | addOut (terms : List (Nat × Nat × R)) | addUFromV (c : R) | addInputU (α : R) | addInputV (α : R)
def Pass3CharPProg.accesses {R : Type u} : List (Pass3CharPInstr R) → Nat
  | [] => 0 | .addInputU _ :: rest | .addInputV _ :: rest => 1 + Pass3CharPProg.accesses rest | _ :: rest => Pass3CharPProg.accesses rest
def Pass3CharPInstr.exec {R : Type u} [CRing R] (x : R) (st : R × R × R) : Pass3CharPInstr R → R × R × R
  | .addOut terms => (st.1 + evalBivar st.2.1 st.2.2 terms, st.2.1, st.2.2)
  | .addUFromV c => (st.1, st.2.1 + c * st.2.2, st.2.2)
  | .addInputU α => (st.1, st.2.1 + α * x, st.2.2)
  | .addInputV α => (st.1, st.2.1, st.2.2 + α * x)
def Pass3CharPProg.exec {R : Type u} [CRing R] (x : R) : List (Pass3CharPInstr R) → (R × R × R) → (R × R × R)
  | [], st => st | i :: rest, st => Pass3CharPProg.exec x rest (i.exec x st)
class NCRing (M : Type u) extends Add M, Mul M, Neg M, Zero M, One M where
  add_assoc : ∀ a b c : M, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : M, a + b = b + a
  zero_add : ∀ a : M, 0 + a = a
  add_neg : ∀ a : M, a + (-a) = 0
  mul_assoc : ∀ a b c : M, (a * b) * c = a * (b * c)
  one_mul : ∀ a : M, 1 * a = a
  mul_one : ∀ a : M, a * 1 = a
  left_distrib : ∀ a b c : M, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : M, (a + b) * c = a * c + b * c
inductive BOC3Op where
  | mulInputLeft (dst ctrl : Fin 3) (varIdx : Nat) (pos : Bool)
def BOC3Op.isValid : BOC3Op → Prop | .mulInputLeft dst ctrl _ _ => dst ≠ ctrl
def BOC3Op.exec {M : Type u} [NCRing M] (xs : Nat → M) (st : Fin 3 → M) : BOC3Op → (Fin 3 → M)
  | .mulInputLeft dst ctrl v pos =>
    fun r => if r = dst then (if pos then st dst + xs v * st ctrl else st dst + -(xs v * st ctrl)) else st r
def BOC3Prog.exec {M : Type u} [NCRing M] (xs : Nat → M) : List BOC3Op → (Fin 3 → M) → (Fin 3 → M)
  | [], st => st | op :: rest, st => BOC3Prog.exec xs rest (op.exec xs st)
def ncRangeProd {M : Type u} [NCRing M] (xs : Nat → M) (offset : Nat) : Nat → M
  | 0 => 1 | n + 1 => ncRangeProd xs offset n * xs (offset + n)
structure AddChar (R C : Type u) [CRing R] [CRing C] where
  toFun : R → C
  map_zero : toFun 0 = 1
  map_add : ∀ a b : R, toFun (a + b) = toFun a * toFun b
def applyPermUnitary {S C : Type u} (U_inv : S → S) (ψ : S → C) : S → C := fun s => ψ (U_inv s)

-- Characteristic-0 fields (`T11a`), weighted-homogeneous partitions (`T12b`), and non-commutative finite differences (`T13a`)
class FieldK (K : Type u) extends CRing K where
  inv : K → K
  mul_inv : ∀ a : K, a ≠ 0 → a * inv a = 1
  zero_ne_one : (0 : K) ≠ 1
class Char0Field (K : Type u) extends FieldK K where
  char_zero : ∀ n : Nat, n ≠ 0 → (CRing.natCast n : K) ≠ 0
def wPart : List Nat → Nat → Nat
  | [], _ => 1
  | d :: rest, D => if d = 0 then 0 else sumNat (D / d + 1) (fun l => wPart rest (D - l * d))
def wPartTarget (ds : List Nat) (D : Nat) : Nat := sumNat (D + 1) (fun k => wPart ds k)
def NCRing.natCast {M : Type u} [NCRing M] : Nat → M
  | 0 => 0 | n + 1 => NCRing.natCast n + 1
def NCRing.pow {M : Type u} [NCRing M] (a : M) : Nat → M
  | 0 => 1 | n + 1 => NCRing.pow a n * a
def listProdNC {M : Type u} [NCRing M] : List M → M
  | [] => 1 | a :: rest => a * listProdNC rest
def multiDiffNC {M : Type u} [NCRing M] : List M → (M → M) → M → M
  | [], f, u => f u | y :: rest, f, u => multiDiffNC rest f (u + y) + -(multiDiffNC rest f u)

end

/-! ## Private Equivalence Bridges to `Catalytic.*` -/

universe u

@[instance_reducible]
private def toCatCRing {R : Type u} (inst : CRing R) : Catalytic.CRing R where
  add := inst.add
  mul := inst.mul
  neg := inst.neg
  zero := inst.zero
  one := inst.one
  add_assoc := inst.add_assoc
  add_comm := inst.add_comm
  zero_add := inst.zero_add
  add_neg := inst.add_neg
  mul_assoc := inst.mul_assoc
  mul_comm := inst.mul_comm
  one_mul := inst.one_mul
  left_distrib := inst.left_distrib

@[instance_reducible]
private def toCatChar2CRing {R : Type u} (inst : Char2CRing R) : Catalytic.Char2CRing R where
  toCRing := toCatCRing inst.toCRing
  add_self := inst.add_self

private theorem natCast_eq {R : Type u} (inst : CRing R) :
    ∀ n : Nat, @CRing.natCast R inst n = @Catalytic.CRing.natCast R (toCatCRing inst) n
  | 0 => rfl
  | n + 1 => congrArg (fun z => @Add.add R inst.toAdd z (@One.one R inst.toOne)) (natCast_eq inst n)

private theorem intCast_eq {R : Type u} (inst : CRing R) :
    ∀ z : Int, @CRing.intCast R inst z = @Catalytic.CRing.intCast R (toCatCRing inst) z
  | Int.ofNat n => natCast_eq inst n
  | Int.negSucc n => congrArg (@Neg.neg R inst.toNeg) (natCast_eq inst (n + 1))

private theorem pow_eq {R : Type u} (inst : CRing R) (a : R) :
    ∀ n : Nat, @CRing.pow R inst a n = @Catalytic.CRing.pow R (toCatCRing inst) a n
  | 0 => rfl
  | n + 1 => congrArg (fun z => @Mul.mul R inst.toMul z a) (pow_eq inst a n)

private theorem fact_eq : ∀ n, fact n = Catalytic.fact n
  | 0 => rfl
  | n + 1 => congrArg ((n + 1) * ·) (fact_eq n)

private theorem choose_eq : ∀ n k, choose n k = Catalytic.choose n k
  | n, 0 => by cases n <;> rfl
  | 0, _ + 1 => rfl
  | n + 1, k + 1 => by
    simp only [choose, Catalytic.choose, choose_eq n k, choose_eq n (k + 1)]

private theorem sumNat_eq (n : Nat) (f : Nat → Nat) : sumNat n f = Catalytic.sumNat n f := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumNat, Catalytic.sumNat, ih]

private theorem digitSumFuel_eq (p : Nat) :
    ∀ fuel n : Nat, n < fuel → digitSumFuel p fuel n = Catalytic.digitSum p n
  | 0, _, h => by omega
  | fuel + 1, n, h => by
    unfold digitSumFuel
    by_cases hp : 2 ≤ p
    · by_cases hn : n = 0
      · subst hn
        simp [Catalytic.digitSum_zero]
      · simp only [hp, ↓reduceIte, hn]
        rw [Catalytic.digitSum_eq hp n hn]
        have hlt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
        rw [digitSumFuel_eq p fuel (n / p) (by omega)]
    · simp only [hp, ↓reduceIte]
      unfold Catalytic.digitSum
      simp [hp]

private theorem digitSum_eq (p n : Nat) : digitSum p n = Catalytic.digitSum p n :=
  digitSumFuel_eq p (n + 1) n (Nat.lt_succ_self n)

private theorem baseDigitsFuel_eq (δ : Nat) (hδ : 2 ≤ δ) :
    ∀ fuel N : Nat, N < fuel → baseDigitsFuel δ fuel N = Catalytic.baseDigits δ hδ N
  | 0, _, h => by omega
  | fuel + 1, N, h => by
    unfold baseDigitsFuel Catalytic.baseDigits
    by_cases hlt : N < δ
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, ↓reduceDIte]
      have hdiv : N / δ < N := Nat.div_lt_self (by omega) (by omega)
      rw [baseDigitsFuel_eq δ hδ fuel (N / δ) (by omega)]

private theorem baseDigits_eq (δ : Nat) (hδ : 2 ≤ δ) (N : Nat) :
    baseDigits δ N = Catalytic.baseDigits δ hδ N :=
  baseDigitsFuel_eq δ hδ (N + 1) N (Nat.lt_succ_self N)

private def p2ToCat : Pass2Instr → Catalytic.Pass2Instr
  | .addOut poly => .addOut poly
  | .addWorkConst c => .addWorkConst c
  | .addInputOut lam => .addInputOut lam
  | .addInputWork lam => .addInputWork lam

private def p2FromCat : Catalytic.Pass2Instr → Pass2Instr
  | .addOut poly => .addOut poly
  | .addWorkConst c => .addWorkConst c
  | .addInputOut lam => .addInputOut lam
  | .addInputWork lam => .addInputWork lam

private theorem p2_accesses_to (prog : List Pass2Instr) :
    Catalytic.Pass2Prog.accesses (prog.map p2ToCat) = Pass2Prog.accesses prog := by
  induction prog with
  | nil => rfl
  | cons i rest ih => cases i <;> simp [p2ToCat, Pass2Prog.accesses, Catalytic.Pass2Prog.accesses, ih]

private theorem p2_accesses_from (prog : List Catalytic.Pass2Instr) :
    Pass2Prog.accesses (prog.map p2FromCat) = Catalytic.Pass2Prog.accesses prog := by
  induction prog with
  | nil => rfl
  | cons i rest ih => cases i <;> simp [p2FromCat, Pass2Prog.accesses, Catalytic.Pass2Prog.accesses, ih]

private theorem polyAtShiftCoeff_eq (poly : List Nat) (b a dR dx : Nat) :
    polyAtShiftCoeff poly b a dR dx = Catalytic.polyAtShiftCoeff poly b a dR dx := by
  unfold polyAtShiftCoeff Catalytic.polyAtShiftCoeff
  dsimp only
  have h1 : sumNat poly.length (fun k => poly.getD k 0 * choose k (dR + dx) * b ^ (k - (dR + dx))) =
      Catalytic.sumNat poly.length (fun k => poly.getD k 0 * Catalytic.choose k (dR + dx) * b ^ (k - (dR + dx))) := by
    rw [sumNat_eq]
    congr 1; funext k; rw [choose_eq]
  rw [h1, choose_eq]

private theorem p2_execFrom_to (p : Nat) (prog : List Pass2Instr)
    (st : State2) (cst : Catalytic.State2)
    (hb : st.b = cst.b) (ha : st.a = cst.a) (hc : st.coeff = cst.coeff) :
    let r1 := Pass2Prog.execFrom p prog st
    let r2 := Catalytic.Pass2Prog.execFrom p (prog.map p2ToCat) cst
    r1.b = r2.b ∧ r1.a = r2.a ∧ r1.coeff = r2.coeff := by
  induction prog generalizing st cst with
  | nil => exact ⟨hb, ha, hc⟩
  | cons i rest ih =>
    cases i with
    | addOut poly =>
      apply ih
      · exact hb
      · exact ha
      · funext dR dx
        simp [Pass2Instr.exec, Catalytic.Pass2Instr.exec, p2ToCat, hb, ha, hc, polyAtShiftCoeff_eq]
    | addWorkConst c =>
      apply ih
      · simp [Pass2Instr.exec, Catalytic.Pass2Instr.exec, p2ToCat, hb]
      · exact ha
      · exact hc
    | addInputOut lam =>
      apply ih
      · exact hb
      · exact ha
      · funext dR dx; simp [Pass2Instr.exec, Catalytic.Pass2Instr.exec, p2ToCat, hc]
    | addInputWork lam =>
      apply ih
      · exact hb
      · simp [Pass2Instr.exec, Catalytic.Pass2Instr.exec, p2ToCat, ha]
      · exact hc

private theorem p2_to_from (prog : List Catalytic.Pass2Instr) :
    (prog.map p2FromCat).map p2ToCat = prog := by
  induction prog with
  | nil => rfl
  | cons i rest ih => cases i <;> simp [p2FromCat, p2ToCat, ih]

private theorem clean2_iff_to (p : Nat) (prog : List Pass2Instr) (f : List Nat) :
    CleanlyComputes2 p prog f ↔ Catalytic.CleanlyComputes2 p (prog.map p2ToCat) f := by
  have h := p2_execFrom_to p prog ⟨0, 0, fun _ _ => 0⟩ ⟨0, 0, fun _ _ => 0⟩ rfl rfl rfl
  rcases h with ⟨hb, ha, hc⟩
  unfold CleanlyComputes2 Catalytic.CleanlyComputes2 Pass2Prog.exec Catalytic.Pass2Prog.exec
  dsimp only
  rw [hb, ha, hc]

private theorem inRPPass2_iff (p t : Nat) (f : List Nat) :
    InRPPass2 p t f ↔ Catalytic.InRPPass2 p t f := by
  constructor
  · rintro ⟨prog, hacc, hcl⟩
    refine ⟨prog.map p2ToCat, ?_, (clean2_iff_to p prog f).mp hcl⟩
    rw [p2_accesses_to]; exact hacc
  · rintro ⟨prog, hacc, hcl⟩
    refine ⟨prog.map p2FromCat, ?_, ?_⟩
    · rw [p2_accesses_from]; exact hacc
    · rw [clean2_iff_to, p2_to_from]; exact hcl

private theorem sumR_eq {R : Type u} (inst : CRing R) (n : Nat) (f : Nat → R) :
    @sumR R inst n f = @Catalytic.sumR R (toCatCRing inst) n f := by
  induction n with
  | zero => rfl
  | succ m ih => exact congrArg (fun z => @Add.add R inst.toAdd z (f m)) ih

private theorem evalPolyR_eq {R : Type u} (inst : CRing R) (poly : List Nat) (t : R) :
    @evalPolyR R inst poly t = @Catalytic.evalPolyR R (toCatCRing inst) poly t := by
  unfold evalPolyR Catalytic.evalPolyR
  rw [sumR_eq inst]
  congr 1; funext k
  rw [natCast_eq inst, pow_eq inst]

private theorem p2_execRing_eq {R : Type u} (inst : CRing R) (x : R)
    (prog : List Pass2Instr) (st : R × R) :
    @Pass2Prog.execRing R inst x prog st =
      @Catalytic.Pass2Prog.execRing R (toCatCRing inst) x (prog.map p2ToCat) st := by
  induction prog generalizing st with
  | nil => rfl
  | cons i rest ih =>
    rcases st with ⟨o, r⟩
    cases i with
    | addOut poly =>
      simp only [List.map, p2ToCat, Pass2Prog.execRing, Catalytic.Pass2Prog.execRing,
        Pass2Instr.execRing, Catalytic.Pass2Instr.execRing]
      rw [evalPolyR_eq inst]
      exact ih _
    | addWorkConst c =>
      simp only [List.map, p2ToCat, Pass2Prog.execRing, Catalytic.Pass2Prog.execRing,
        Pass2Instr.execRing, Catalytic.Pass2Instr.execRing]
      rw [natCast_eq inst]
      exact ih _
    | addInputOut lam =>
      simp only [List.map, p2ToCat, Pass2Prog.execRing, Catalytic.Pass2Prog.execRing,
        Pass2Instr.execRing, Catalytic.Pass2Instr.execRing]
      rw [natCast_eq inst]
      exact ih _
    | addInputWork lam =>
      simp only [List.map, p2ToCat, Pass2Prog.execRing, Catalytic.Pass2Prog.execRing,
        Pass2Instr.execRing, Catalytic.Pass2Instr.execRing]
      rw [natCast_eq inst]
      exact ih _

private def bilinFromCat {n : Nat} : Catalytic.BilinInstr n → BilinInstr n
  | .mulAdd d a b => .mulAdd d a b
  | .addInput d => .addInput d

private theorem bilin_accesses {n : Nat} (p : List (Catalytic.BilinInstr n)) :
    BilinProg.accesses (p.map bilinFromCat) = Catalytic.BilinProg.accesses p := by
  induction p with
  | nil => rfl
  | cons i rest ih => cases i <;> simp [bilinFromCat, BilinProg.accesses, Catalytic.BilinProg.accesses, ih]

private theorem bilin_ops {n : Nat} (p : List (Catalytic.BilinInstr n)) :
    BilinProg.bilinOps (p.map bilinFromCat) = Catalytic.BilinProg.bilinOps p := by
  induction p with
  | nil => rfl
  | cons i rest ih => cases i <;> simp [bilinFromCat, BilinProg.bilinOps, Catalytic.BilinProg.bilinOps, ih]

private theorem bilin_exec {n : Nat} {R : Type u} (inst : CRing R) (x : R)
    (p : List (Catalytic.BilinInstr n)) (st : Fin n → R) :
    @BilinProg.exec n R inst x (p.map bilinFromCat) st =
      @Catalytic.BilinProg.exec n R (toCatCRing inst) x p st := by
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih =>
    cases i <;> exact ih _

private def pass3FromCat {R : Type u} : Catalytic.Pass3InstrR R → Pass3InstrR R
  | .addOut terms => .addOut terms
  | .addWorkV c d => .addWorkV c d
  | .addInputU a => .addInputU a

private theorem pass3_accesses {R : Type u} (p : List (Catalytic.Pass3InstrR R)) :
    Pass3Prog.accesses (p.map pass3FromCat) = Catalytic.Pass3Prog.accesses p := by
  induction p with
  | nil => rfl
  | cons i rest ih => cases i <;> simp [pass3FromCat, Pass3Prog.accesses, Catalytic.Pass3Prog.accesses, ih]

private theorem evalBivar_eq {R : Type u} (inst : CRing R) (u v : R) :
    ∀ terms : List (Nat × Nat × R),
      @evalBivar R inst u v terms = @Catalytic.evalBivar R (toCatCRing inst) u v terms
  | [] => rfl
  | (a, b, c) :: rest => by
    simp only [evalBivar, Catalytic.evalBivar]
    rw [pow_eq inst u a, pow_eq inst v b, evalBivar_eq inst u v rest]

private theorem pass3_exec {R : Type u} (inst : CRing R) (x : R)
    (p : List (Catalytic.Pass3InstrR R)) (st : R × R × R) :
    @Pass3Prog.exec R inst x (p.map pass3FromCat) st =
      @Catalytic.Pass3Prog.exec R (toCatCRing inst) x p st := by
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | addOut terms =>
      simp only [List.map, pass3FromCat, Pass3Prog.exec, Catalytic.Pass3Prog.exec,
        Pass3InstrR.exec, Catalytic.Pass3InstrR.exec]
      rw [evalBivar_eq inst]
      exact ih _
    | addWorkV c d =>
      simp only [List.map, pass3FromCat, Pass3Prog.exec, Catalytic.Pass3Prog.exec,
        Pass3InstrR.exec, Catalytic.Pass3InstrR.exec]
      rw [pow_eq inst]
      exact ih _
    | addInputU a =>
      exact ih _

private def work3FromCat {R : Type u} : Catalytic.Work3Instr R → Work3Instr R
  | .addX d c => .addX d c
  | .addPoly d t => .addPoly d t

private def pass4FromCat {R : Type u} : Catalytic.Pass4Instr R → Pass4Instr R
  | .work w => .work (work3FromCat w)
  | .outAddPow c d => .outAddPow c d

private theorem pass4_accesses {R : Type u} (p : List (Catalytic.Pass4Instr R)) :
    Pass4Prog.accesses (p.map pass4FromCat) = Catalytic.Pass4Prog.accesses p := by
  induction p with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | work w => cases w <;> simp [pass4FromCat, work3FromCat, Pass4Prog.accesses,
        Catalytic.Pass4Prog.accesses, Work3Prog.accesses, Catalytic.Work3Prog.accesses, ih]
    | outAddPow _ _ => simp [pass4FromCat, Pass4Prog.accesses, Catalytic.Pass4Prog.accesses, ih]

private theorem work3_exec {R : Type u} (inst : CRing R) (x : R) (st : R × R × R)
    (w : Catalytic.Work3Instr R) :
    @Work3Instr.exec R inst x st (work3FromCat w) =
      @Catalytic.Work3Instr.exec R (toCatCRing inst) x st w := by
  cases w with
  | addX d c => rfl
  | addPoly d terms =>
    simp only [work3FromCat, Work3Instr.exec, Catalytic.Work3Instr.exec, evalBivar_eq inst]
    rfl

private theorem pass4_exec {R : Type u} (inst : CRing R) (x : R)
    (p : List (Catalytic.Pass4Instr R)) (st : R × R × R × R) :
    @Pass4Prog.exec R inst x (p.map pass4FromCat) st =
      @Catalytic.Pass4Prog.exec R (toCatCRing inst) x p st := by
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | work w =>
      simp only [List.map, pass4FromCat, Pass4Prog.exec, Catalytic.Pass4Prog.exec,
        Pass4Instr.exec, Catalytic.Pass4Instr.exec]
      rw [work3_exec inst]
      exact ih _
    | outAddPow c d =>
      simp only [List.map, pass4FromCat, Pass4Prog.exec, Catalytic.Pass4Prog.exec,
        Pass4Instr.exec, Catalytic.Pass4Instr.exec]
      rw [pow_eq inst]
      exact ih _

private def catOpFromCat : Catalytic.CatOp → CatOp
  | .addInput d s v => .addInput d s v
  | .addProd d a b s => .addProd d a b s

private theorem catProg_exec {R : Type u} (inst : CRing R) (xs : Nat → R)
    (p : List Catalytic.CatOp) (st : Nat → R) :
    @CatProg.exec R inst xs (p.map catOpFromCat) st =
      @Catalytic.CatProg.exec R (toCatCRing inst) xs p st := by
  induction p generalizing st with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | addInput d s v =>
      simp only [List.map, catOpFromCat, CatProg.exec, Catalytic.CatProg.exec,
        CatOp.exec, Catalytic.CatOp.exec]
      rw [intCast_eq inst]
      exact ih _
    | addProd d a b s =>
      simp only [List.map, catOpFromCat, CatProg.exec, Catalytic.CatProg.exec,
        CatOp.exec, Catalytic.CatOp.exec]
      rw [intCast_eq inst]
      exact ih _

private theorem rangeProd_eq {R : Type u} (inst : CRing R) (xs : Nat → R) (offset : Nat) :
    ∀ n : Nat, @rangeProd R inst xs offset n = @Catalytic.rangeProd R (toCatCRing inst) xs offset n
  | 0 => rfl
  | n + 1 => congrArg (fun z => @Mul.mul R inst.toMul z (xs (offset + n))) (rangeProd_eq inst xs offset n)

/-! ## 7. Verified Proofs of All 17 Headline Challenge Theorems -/

public theorem t1_digit_sum_dichotomy :
    ∀ (p t : Nat), IsPrime p → 1 ≤ t → ∀ (f : List Nat),
      InRPPass2 p t f ↔
        ∀ d : Nat, 2 ≤ d → f.getD d 0 % p ≠ 0 →
          digitSum p d ≤ min (p - 1) (t - 1) := by
  intro p t hp ht f
  rw [inRPPass2_iff]
  have h := Catalytic.Solution.t1_digit_sum_dichotomy p t hp ht f
  simpa [digitSum_eq] using h

public theorem t1a_two_access_frobenius_collapse :
    ∀ (p m : Nat), IsPrime p → InRPPass2 p 2 (monomial (p ^ m)) := by
  intro p m hp
  rw [inRPPass2_iff]
  exact Catalytic.Solution.t1a_two_access_frobenius_collapse p m hp

public theorem t1b_f2_saturation :
    ∀ (t : Nat), ¬ InRPPass2 2 t (monomial 3) := by
  intro t
  rw [inRPPass2_iff]
  exact Catalytic.Solution.t1b_f2_saturation t

public theorem t1c_impossibility_threshold :
    ∀ (p d t : Nat), IsPrime p → 2 ≤ d → 1 ≤ t → p ≤ digitSum p d →
      ¬ InRPPass2 p t (monomial d) := by
  intro p d t hp hd ht hs
  rw [inRPPass2_iff]
  rw [digitSum_eq] at hs
  exact Catalytic.Solution.t1c_impossibility_threshold p d t hp hd ht hs

public theorem t1d_vinciguerra_recovery :
    ∀ (p d t : Nat), IsPrime p → 2 ≤ d → d < p → 1 ≤ t →
      (InRPPass2 p t (monomial d) ↔ d + 1 ≤ t) := by
  intro p d t hp hd hdp ht
  rw [inRPPass2_iff]
  exact Catalytic.Solution.t1d_vinciguerra_recovery p d t hp hd hdp ht

public theorem t1s_pass2_ring_soundness :
    ∀ (p : Nat) (prog : List Pass2Instr) (f : List Nat), CleanlyComputes2 p prog f →
      ∀ (R : Type) [CRing R], (CRing.natCast p : R) = 0 →
        ∀ o u x : R, Pass2Prog.execRing x prog (o, u) = (o + evalPolyR f x, u) := by
  intro p prog f hcl R inst hchar o u x
  have hcl' := (clean2_iff_to p prog f).mp hcl
  have hchar' : @Catalytic.CRing.natCast R (toCatCRing inst) p = 0 := by
    rw [← natCast_eq inst]; exact hchar
  have hres := @Catalytic.Solution.t1s_pass2_ring_soundness |>.2 p (prog.map p2ToCat) f hcl' R (toCatCRing inst) hchar' o u x
  rw [p2_execRing_eq inst, evalPolyR_eq inst]
  exact hres

public theorem t2_bilinear_frobenius_collapse :
    ∀ (k : Nat), 1 ≤ k →
      ∃ prog : List (BilinInstr (k + 1)),
        BilinProg.accesses prog = 2 ∧
        BilinProg.bilinOps prog = 4 * k - 2 ∧
        (∀ instr ∈ prog, instr.isValidPassive) ∧
        ∀ (R : Type) [Char2CRing R] (x : R) (init : Fin (k + 1) → R),
          let final := BilinProg.exec x prog init
          final ⟨0, Nat.zero_lt_succ k⟩ = init ⟨0, Nat.zero_lt_succ k⟩ + CRing.pow x (2 ^ k) ∧
          ∀ i : Fin (k + 1), i.val ≠ 0 → final i = init i := by
  intro k hk
  rcases Catalytic.Solution.t2_bilinear_frobenius_collapse k hk with ⟨hacc, hops, hval, hclean⟩
  refine ⟨(Catalytic.frobBilinProg k hk).map bilinFromCat, ?_, ?_, ?_, ?_⟩
  · rw [bilin_accesses]; exact hacc
  · rw [bilin_ops]; exact hops
  · intro instr hmem
    rcases List.mem_map.mp hmem with ⟨ci, hci, rfl⟩
    have hv := hval ci hci
    cases ci <;> exact hv
  · intro R inst x init
    have hc := @hclean R (toCatChar2CRing inst) x init
    dsimp only at hc ⊢
    rw [bilin_exec inst.toCRing, pow_eq inst.toCRing]
    exact hc

public theorem t3a_three_reg_5call_x7 :
    ∀ (R : Type) [CRing R] (inv576 : R), inv576 * CRing.intCast 576 = 1 →
      ∃ prog : List (Pass3InstrR R),
        Pass3Prog.accesses prog = 5 ∧
        ∀ x o u v : R, Pass3Prog.exec x prog (o, u, v) = (o + CRing.pow x 7, u, v) := by
  intro R inst inv576 hinv
  have hinv' : inv576 * @Catalytic.CRing.intCast R (toCatCRing inst) 576 = 1 := by
    rw [← intCast_eq inst]; exact hinv
  rcases @Catalytic.Solution.t3a_three_reg_5call_x7 R (toCatCRing inst) inv576 hinv' with ⟨hacc, hex⟩
  refine ⟨(@Catalytic.Pass3Prog.scaleOut R (toCatCRing inst) inv576 Catalytic.prog5_x7).map pass3FromCat, ?_, ?_⟩
  · rw [pass3_accesses]; exact hacc
  · intro x o u v
    rw [pass3_exec inst, pow_eq inst]
    exact hex x o u v

public theorem t3b_three_reg_6call_x9 :
    ∀ (R : Type) [CRing R] (invD : R), invD * CRing.intCast 382500000 = 1 →
      ∃ prog : List (Pass3InstrR R),
        Pass3Prog.accesses prog = 6 ∧
        ∀ x o u v : R, Pass3Prog.exec x prog (o, u, v) = (o + CRing.pow x 9, u, v) := by
  intro R inst invD hinv
  have hinv' : invD * @Catalytic.CRing.intCast R (toCatCRing inst) 382500000 = 1 := by
    rw [← intCast_eq inst]; exact hinv
  rcases @Catalytic.Solution.t3b_three_reg_6call_x9 R (toCatCRing inst) invD hinv' with ⟨hacc, hex⟩
  refine ⟨(@Catalytic.Pass3Prog.scaleOut R (toCatCRing inst) invD Catalytic.prog6_x9).map pass3FromCat, ?_, ?_⟩
  · rw [pass3_accesses]; exact hacc
  · intro x o u v
    rw [pass3_exec inst, pow_eq inst]
    exact hex x o u v

public theorem t3c_three_reg_7call_x11 :
    ∀ (R : Type) [CRing R] (invD : R), invD * CRing.intCast 68724637549388656012800 = 1 →
      ∃ prog : List (Pass3InstrR R),
        Pass3Prog.accesses prog = 7 ∧
        ∀ x o u v : R, Pass3Prog.exec x prog (o, u, v) = (o + CRing.pow x 11, u, v) := by
  intro R inst invD hinv
  have hinv' : invD * @Catalytic.CRing.intCast R (toCatCRing inst) 68724637549388656012800 = 1 := by
    rw [← intCast_eq inst]; exact hinv
  rcases @Catalytic.Solution.t3c_three_reg_7call_x11 R (toCatCRing inst) invD hinv' with ⟨hacc, hex⟩
  refine ⟨(@Catalytic.Pass3Prog.scaleOut R (toCatCRing inst) invD Catalytic.prog7_x11).map pass3FromCat, ?_, ?_⟩
  · rw [pass3_accesses]; exact hacc
  · intro x o u v
    rw [pass3_exec inst, pow_eq inst]
    exact hex x o u v

public theorem t3d_three_reg_8call_x13 :
    ∀ (R : Type) [CRing R] (invD : R), invD * CRing.intCast 2656207148788801777680 = 1 →
      ∃ prog : List (Pass3InstrR R),
        Pass3Prog.accesses prog = 8 ∧
        ∀ x o u v : R, Pass3Prog.exec x prog (o, u, v) = (o + CRing.pow x 13, u, v) := by
  intro R inst invD hinv
  have hinv' : invD * @Catalytic.CRing.intCast R (toCatCRing inst) 2656207148788801777680 = 1 := by
    rw [← intCast_eq inst]; exact hinv
  rcases @Catalytic.Solution.t3d_three_reg_8call_x13 R (toCatCRing inst) invD hinv' with ⟨hacc, hex⟩
  refine ⟨(@Catalytic.Pass3Prog.scaleOut R (toCatCRing inst) invD Catalytic.prog8_x13).map pass3FromCat, ?_, ?_⟩
  · rw [pass3_accesses]; exact hacc
  · intro x o u v
    rw [pass3_exec inst, pow_eq inst]
    exact hex x o u v

public theorem t3e_exponent_chain :
    (8 ^ 37 < 13 ^ 30) ∧ (11 ^ 30 < 7 ^ 37) ∧
    (7 ^ 16 < 11 ^ 13) ∧ (9 ^ 13 < 6 ^ 16) ∧
    (6 ^ 11 < 9 ^ 9)   ∧ (7 ^ 9 < 5 ^ 11) ∧
    (5 ^ 6 < 7 ^ 5)    ∧ (5 ^ 5 < 4 ^ 6) ∧
    (15 ^ 30 < 9 ^ 37) :=
  Catalytic.Solution.t3e_exponent_chain

public theorem t3f_global_integer_optimality :
    (8 ^ 37 < 13 ^ 30) ∧
    (∀ t : Nat, 4 ≤ t → t ≠ 8 → (2 * t - 3) ^ 30 < t ^ 37) :=
  Catalytic.Solution.t3f_global_integer_optimality

public theorem t3g_three_reg_9call_x15 :
    ∀ (R : Type) [CRing R] (invD : R),
      invD * CRing.intCast 876702103804656272895371895753963647960420947968000 = 1 →
      ∃ prog : List (Pass3InstrR R),
        Pass3Prog.accesses prog = 9 ∧
        ∀ x o u v : R, Pass3Prog.exec x prog (o, u, v) = (o + CRing.pow x 15, u, v) := by
  intro R inst invD hinv
  have hinv' : invD * @Catalytic.CRing.intCast R (toCatCRing inst) 876702103804656272895371895753963647960420947968000 = 1 := by
    rw [← intCast_eq inst]; exact hinv
  rcases @Catalytic.Solution.t3g_three_reg_9call_x15 R (toCatCRing inst) invD hinv' with ⟨hacc, hex⟩
  refine ⟨(@Catalytic.Pass3Prog.scaleOut R (toCatCRing inst) invD Catalytic.prog9_x15).map pass3FromCat, ?_, ?_⟩
  · rw [pass3_accesses]; exact hacc
  · intro x o u v
    rw [pass3_exec inst, pow_eq inst]
    exact hex x o u v

public theorem t3h_four_reg_powering :
    (∀ (R : Type) [CRing R] (N : Nat), 1 ≤ N →
      ∀ (invD8 invFact12 invFactLen : R),
      invD8 * CRing.intCast 2656207148788801777680 = 1 →
      invFact12 * CRing.natCast (fact 12) = 1 →
      invFactLen * CRing.natCast (fact (baseDigits 13 N).length) = 1 →
      ∃ prog : List (Pass4Instr R),
        let ℓ := (baseDigits 13 N).length - 1
        13 ^ ℓ ≤ N ∧
        3 * Pass4Prog.accesses prog < 104 * 8 ^ ℓ ∧
        ∀ x o u r1 r2 : R,
          Pass4Prog.exec x prog (o, u, r1, r2) = (o + CRing.pow x N, u, r1, r2)) ∧
    (∀ (R : Type) [CRing R] (N : Nat), 1 ≤ N →
      ∀ (invFact6 invFactLen : R),
      invFact6 * CRing.natCast (fact 6) = 1 →
      invFactLen * CRing.natCast (fact (baseDigits 7 N).length) = 1 →
      ∃ prog : List (Pass4Instr R),
        let ℓ := (baseDigits 7 N).length - 1
        7 ^ ℓ ≤ N ∧
        3 * Pass4Prog.accesses prog < 70 * 5 ^ ℓ ∧
        ∀ x o u r1 r2 : R,
          Pass4Prog.exec x prog (o, u, r1, r2) = (o + CRing.pow x N, u, r1, r2)) := by
  constructor
  · intro R inst N hN invD8 invF12 invFL hD8 hF12 hFL
    have hD8' : invD8 * @Catalytic.CRing.intCast R (toCatCRing inst) 2656207148788801777680 = 1 := by
      rw [← intCast_eq inst]; exact hD8
    have hF12' : invF12 * @Catalytic.CRing.natCast R (toCatCRing inst) (Catalytic.fact 12) = 1 := by
      rw [← fact_eq, ← natCast_eq inst]; exact hF12
    have hFL' : invFL * @Catalytic.CRing.natCast R (toCatCRing inst) (Catalytic.fact (Catalytic.baseDigits 13 (by decide) N).length) = 1 := by
      rw [← baseDigits_eq 13 (by decide) N, ← fact_eq, ← natCast_eq inst]; exact hFL
    have hmain := Catalytic.Solution.t3h_four_reg_powering.1
    rcases @hmain R (toCatCRing inst) N hN invD8 invF12 invFL hD8' hF12' hFL' with
      ⟨prog, hle, hacc, hex⟩
    refine ⟨prog.map pass4FromCat, ?_, ?_, ?_⟩
    · rw [baseDigits_eq 13 (by decide) N]; exact hle
    · rw [baseDigits_eq 13 (by decide) N, pass4_accesses]; exact hacc
    · intro x o u r1 r2
      rw [pass4_exec inst, pow_eq inst]
      exact hex x o u r1 r2
  · intro R inst N hN invF6 invFL hF6 hFL
    have hF6' : invF6 * @Catalytic.CRing.natCast R (toCatCRing inst) (Catalytic.fact 6) = 1 := by
      rw [← fact_eq, ← natCast_eq inst]; exact hF6
    have hFL' : invFL * @Catalytic.CRing.natCast R (toCatCRing inst) (Catalytic.fact (Catalytic.baseDigits 7 (by decide) N).length) = 1 := by
      rw [← baseDigits_eq 7 (by decide) N, ← fact_eq, ← natCast_eq inst]; exact hFL
    have hmain := Catalytic.Solution.t3h_four_reg_powering.2
    rcases @hmain R (toCatCRing inst) N hN invF6 invFL hF6' hFL' with
      ⟨prog, hle, hacc, hex⟩
    refine ⟨prog.map pass4FromCat, ?_, ?_, ?_⟩
    · rw [baseDigits_eq 7 (by decide) N]; exact hle
    · rw [baseDigits_eq 7 (by decide) N, pass4_accesses]; exact hacc
    · intro x o u r1 r2
      rw [pass4_exec inst, pow_eq inst]
      exact hex x o u r1 r2

public theorem t3i_streaming_frequency_moment :
    ∀ (R : Type) [CRing R] (n D : Nat), 1 ≤ D →
      ∀ (invD8 invFact12 invFactLen : R),
      invD8 * CRing.intCast 2656207148788801777680 = 1 →
      invFact12 * CRing.natCast (fact 12) = 1 →
      invFactLen * CRing.natCast (fact (baseDigits 13 D).length) = 1 →
      ∃ prog : List (Pass4Instr (Fin n → R)),
        let ℓ := (baseDigits 13 D).length - 1
        13 ^ ℓ ≤ D ∧
        3 * Pass4Prog.accesses prog < 104 * 8 ^ ℓ ∧
        ∀ f o u r1 r2 : Fin n → R,
          let res := Pass4Prog.exec f prog (o, u, r1, r2)
          (∀ i : Fin n, res.1 i = o i + CRing.pow (f i) D) ∧
          res.2 = (u, r1, r2) ∧
          sumFin res.1 = sumFin o + sumFin (fun i => CRing.pow (f i) D) := by
  intro R inst n D hD invD8 invF12 invFL hD8 hF12 hFL
  have hD8' : invD8 * @Catalytic.CRing.intCast R (toCatCRing inst) 2656207148788801777680 = 1 := by
    rw [← intCast_eq inst]; exact hD8
  have hF12' : invF12 * @Catalytic.CRing.natCast R (toCatCRing inst) (Catalytic.fact 12) = 1 := by
    rw [← fact_eq, ← natCast_eq inst]; exact hF12
  have hFL' : invFL * @Catalytic.CRing.natCast R (toCatCRing inst) (Catalytic.fact (Catalytic.baseDigits 13 (by decide) D).length) = 1 := by
    rw [← baseDigits_eq 13 (by decide) D, ← fact_eq, ← natCast_eq inst]; exact hFL
  rcases @Catalytic.Solution.t3i_streaming_frequency_moment R (toCatCRing inst) n D hD invD8 invF12 invFL hD8' hF12' hFL' with
    ⟨prog, hle, hacc, hex⟩
  refine ⟨prog.map pass4FromCat, ?_, ?_, ?_⟩
  · rw [baseDigits_eq 13 (by decide) D]; exact hle
  · rw [baseDigits_eq 13 (by decide) D, pass4_accesses]; exact hacc
  · intro f o u r1 r2
    have hfinInst : toCatCRing (@instCRingFinFun n R inst) = @Catalytic.instCRingFinFun n R (toCatCRing inst) := rfl
    have hExec : @Pass4Prog.exec (Fin n → R) (@instCRingFinFun n R inst) f (prog.map pass4FromCat) (o, u, r1, r2) =
        @Catalytic.Pass4Prog.exec (Fin n → R) (@Catalytic.instCRingFinFun n R (toCatCRing inst)) f prog (o, u, r1, r2) := by
      rw [← hfinInst]
      exact pass4_exec (@instCRingFinFun n R inst) f prog (o, u, r1, r2)
    rcases hex f o u r1 r2 with ⟨hpt, hrest, hsum⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hExec, pow_eq inst]
      exact hpt i
    · rw [hExec]; exact hrest
    · rw [hExec]
      unfold sumFin
      rw [sumR_eq inst, sumR_eq inst, sumR_eq inst]
      have hf : (fun j => if h : j < n then @CRing.pow R inst (f ⟨j, h⟩) D else 0) =
          (fun j => if h : j < n then @Catalytic.CRing.pow R (toCatCRing inst) (f ⟨j, h⟩) D else 0) := by
        funext j; by_cases h : j < n <;> simp [h, pow_eq inst]
      rw [hf]
      exact hsum

public theorem t4_balanced_multilinear_product :
    ∀ (k target : Nat) (sign : Int) (pool : List Nat) (offset : Nat),
      (sign = 1 ∨ sign = -1) → (k = 0 ∨ k + 1 ≤ pool.length) → (target :: pool).Nodup →
      let regs := if k = 0 then [target] else target :: pool.take (k + 1)
      ∃ prog : List CatOp, 3 * prog.length + 4 = 7 * (2 ^ k) ^ 2 ∧ regs.length ≤ k + 2 ∧
        (∀ op ∈ prog, op.isStrictValid ∧ op.usesOnly regs) ∧
        ∀ (R : Type) [CRing R] (xs st : Nat → R), CatProg.exec xs prog st =
          (fun r => if r = target then st target + CRing.intCast sign * rangeProd xs offset (2 ^ k) else st r) := by
  intro k target sign pool offset hsign hpool hnd
  rcases Catalytic.Solution.t4_balanced_multilinear_product k target sign pool offset hsign hpool hnd with
    ⟨hlen, hreglen, hval, hclean⟩
  refine ⟨(Catalytic.balancedProdProg k target sign pool offset).map catOpFromCat, ?_, hreglen, ?_, ?_⟩
  · rw [List.length_map]; exact hlen
  · intro op hmem
    rcases List.mem_map.mp hmem with ⟨cop, hcop, rfl⟩
    rcases hval cop hcop with ⟨hv, hu⟩
    cases cop <;> exact ⟨hv, hu⟩
  · intro R inst xs st
    rw [catProg_exec inst, intCast_eq inst, rangeProd_eq inst]
    exact @hclean R (toCatCRing inst) xs st

/-! ### Private Bridges & Verified Proofs for `v2.0.0` Palomar Theorems (`T6b`, `T6c`, `T7a`, `T8a`, `T8c`, `T9b`) -/

private def pass4FullFromCat {R : Type u} : Catalytic.Pass4FullInstrR R → Pass4FullInstrR R
  | .addOut terms => .addOut terms
  | .addY2 c => .addY2 c
  | .addY3 c12 c3 => .addY3 c12 c3
  | .addInputY1 α => .addInputY1 α

private theorem pass4Full_accesses {R : Type u} (p : List (Catalytic.Pass4FullInstrR R)) :
    Pass4FullProg.accesses (p.map pass4FullFromCat) = Catalytic.Pass4FullProg.accesses p := by
  induction p with
  | nil => rfl
  | cons i rest ih => cases i <;> simp [pass4FullFromCat, Pass4FullProg.accesses, Catalytic.Pass4FullProg.accesses, ih]

private theorem evalTrivar_eq {R : Type u} (inst : CRing R) (y1 y2 y3 : R) :
    ∀ terms : List (Nat × Nat × Nat × R),
      @evalTrivar R inst y1 y2 y3 terms = @Catalytic.evalTrivar R (toCatCRing inst) y1 y2 y3 terms
  | [] => rfl
  | (e1, e2, e3, c) :: rest => by
    simp only [evalTrivar, Catalytic.evalTrivar]
    rw [pow_eq inst y1 e1, pow_eq inst y2 e2, pow_eq inst y3 e3, evalTrivar_eq inst y1 y2 y3 rest]

private theorem pass4Full_exec {R : Type u} (inst : CRing R) (x : R)
    (p : List (Catalytic.Pass4FullInstrR R)) (st : R × R × R × R) :
    @Pass4FullProg.exec R inst x (p.map pass4FullFromCat) st =
      @Catalytic.Pass4FullProg.exec R (toCatCRing inst) x p st := by
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | addOut terms =>
      simp only [List.map, pass4FullFromCat, Pass4FullProg.exec, Catalytic.Pass4FullProg.exec,
        Pass4FullInstrR.exec, Catalytic.Pass4FullInstrR.exec]
      rw [evalTrivar_eq inst]; exact ih _
    | addY2 c =>
      simp only [List.map, pass4FullFromCat, Pass4FullProg.exec, Catalytic.Pass4FullProg.exec,
        Pass4FullInstrR.exec, Catalytic.Pass4FullInstrR.exec]
      rw [pow_eq inst]; exact ih _
    | addY3 c12 c3 =>
      simp only [List.map, pass4FullFromCat, Pass4FullProg.exec, Catalytic.Pass4FullProg.exec,
        Pass4FullInstrR.exec, Catalytic.Pass4FullInstrR.exec]
      rw [pow_eq inst]; exact ih _
    | addInputY1 α => exact ih _

private def pass3CharPFromCat {R : Type u} : Catalytic.Pass3CharPInstr R → Pass3CharPInstr R
  | .addOut terms => .addOut terms
  | .addUFromV c => .addUFromV c
  | .addInputU α => .addInputU α
  | .addInputV α => .addInputV α

private theorem pass3CharP_accesses {R : Type u} (p : List (Catalytic.Pass3CharPInstr R)) :
    Pass3CharPProg.accesses (p.map pass3CharPFromCat) = Catalytic.Pass3CharPProg.accesses p := by
  induction p with
  | nil => rfl
  | cons i rest ih => cases i <;> simp [pass3CharPFromCat, Pass3CharPProg.accesses, Catalytic.Pass3CharPProg.accesses, ih]

private theorem pass3CharP_exec {R : Type u} (inst : CRing R) (x : R)
    (p : List (Catalytic.Pass3CharPInstr R)) (st : R × R × R) :
    @Pass3CharPProg.exec R inst x (p.map pass3CharPFromCat) st =
      @Catalytic.Pass3CharPProg.exec R (toCatCRing inst) x p st := by
  induction p generalizing st with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | addOut terms =>
      simp only [List.map, pass3CharPFromCat, Pass3CharPProg.exec, Catalytic.Pass3CharPProg.exec,
        Pass3CharPInstr.exec, Catalytic.Pass3CharPInstr.exec]
      rw [evalBivar_eq inst]; exact ih _
    | addUFromV _ => exact ih _
    | addInputU _ => exact ih _
    | addInputV _ => exact ih _

@[instance_reducible]
private def toCatNCRing {M : Type u} (inst : NCRing M) : Catalytic.NCRing M where
  add := inst.add; mul := inst.mul; neg := inst.neg; zero := inst.zero; one := inst.one
  add_assoc := inst.add_assoc; add_comm := inst.add_comm; zero_add := inst.zero_add
  add_neg := inst.add_neg; mul_assoc := inst.mul_assoc; one_mul := inst.one_mul
  mul_one := inst.mul_one; left_distrib := inst.left_distrib; right_distrib := inst.right_distrib

private def bocFromCat : Catalytic.BOC3Op → BOC3Op
  | .mulInputLeft d c v p => .mulInputLeft d c v p

private theorem boc_exec {M : Type u} (inst : NCRing M) (xs : Nat → M)
    (p : List Catalytic.BOC3Op) (st : Fin 3 → M) :
    @BOC3Prog.exec M inst xs (p.map bocFromCat) st =
      @Catalytic.BOC3Prog.exec M (toCatNCRing inst) xs p st := by
  induction p generalizing st with
  | nil => rfl
  | cons op rest ih => cases op; exact ih _

private theorem ncRangeProd_eq {M : Type u} (inst : NCRing M) (xs : Nat → M) (offset : Nat) :
    ∀ n : Nat, @ncRangeProd M inst xs offset n = @Catalytic.ncRangeProd M (toCatNCRing inst) xs offset n
  | 0 => rfl
  | n + 1 => congrArg (fun z => @Mul.mul M inst.toMul z (xs (offset + n))) (ncRangeProd_eq inst xs offset n)

public theorem t6b_four_reg_6call_x13 :
    ∀ (R : Type) [CRing R] (invD : R), invD * CRing.intCast 201553920000000000 = 1 →
      ∃ prog : List (Pass4FullInstrR R), Pass4FullProg.accesses prog = 6 ∧
        ∀ x o y1 y2 y3 : R, Pass4FullProg.exec x prog (o, y1, y2, y3) = (o + CRing.pow x 13, y1, y2, y3) := by
  intro R inst invD hinv
  have hinv' : invD * @Catalytic.CRing.intCast R (toCatCRing inst) 201553920000000000 = 1 := by
    rw [← intCast_eq inst]; exact hinv
  rcases @Catalytic.Solution.t6b_four_reg_6call_x13 R (toCatCRing inst) invD hinv' with ⟨hacc, hex⟩
  refine ⟨(@Catalytic.Pass4FullProg.scaleOut R (toCatCRing inst) invD Catalytic.prog4r_6call_x13).map pass4FullFromCat, ?_, ?_⟩
  · rw [pass4Full_accesses]; exact hacc
  · intro x o y1 y2 y3
    rw [pass4Full_exec inst, pow_eq inst]
    exact hex x o y1 y2 y3

public theorem t6c_four_reg_exponent_shatter :
    (6 ^ 10 < 13 ^ 7) ∧ (19 ^ 7 < 8 ^ 10) ∧ (8 ^ 24 < 19 ^ 17) ∧ (7 ^ 17 < 4 ^ 24) ∧
    (6 ^ 73 < 13 ^ 51) ∧ (∀ t : Nat, 4 ≤ t → t ≠ 6 → (3 * t - 5) ^ 51 < t ^ 73) :=
  Catalytic.Solution.t6c_four_reg_exponent_shatter

public theorem t7a_three_reg_trotter_x13 :
    ∀ (R : Type) [CRing R] (invD : R), invD * CRing.intCast 17705420793446400000000 = 1 →
      ∃ prog : List (Pass3InstrR R), Pass3Prog.accesses prog = 8 ∧
        ∀ x o u v : R, Pass3Prog.exec x prog (o, u, v) = (o + CRing.pow x 13, u, v) := by
  intro R inst invD hinv
  have hinv' : invD * @Catalytic.CRing.intCast R (toCatCRing inst) 17705420793446400000000 = 1 := by
    rw [← intCast_eq inst]; exact hinv
  rcases (@Catalytic.Solution.t7a_three_reg_trotter_quad_family R (toCatCRing inst)).2.1 invD hinv' with ⟨hacc, hex⟩
  refine ⟨(@Catalytic.Pass3Prog.scaleOut R (toCatCRing inst) invD Catalytic.prog3r_8call_x13_trotter).map pass3FromCat, ?_, ?_⟩
  · rw [pass3_accesses]; exact hacc
  · intro x o u v
    rw [pass3_exec inst, pow_eq inst]
    exact hex x o u v

public theorem t8a_charP_three_reg_3call_frobenius_sum :
    ∀ (R : Type) [CRing R] (p : Nat), IsPrime p → (CRing.natCast p : R) = 0 → ∀ a b : Nat,
      ∃ prog : List (Pass3CharPInstr R), Pass3CharPProg.accesses prog = 3 ∧
        ∀ x o u v : R, Pass3CharPProg.exec x prog (o, u, v) = (o + CRing.pow x (p ^ a + p ^ b), u, v) := by
  intro R inst p hp hchar a b
  have hchar' : @Catalytic.CRing.natCast R (toCatCRing inst) p = 0 := by
    rw [← natCast_eq inst]; exact hchar
  rcases @Catalytic.Solution.t8a_charP_three_reg_3call_frobenius_sum R (toCatCRing inst) p hp hchar' a b with ⟨hacc, hex⟩
  refine ⟨(@Catalytic.prog3CallCharP R (toCatCRing inst) (p ^ a) (p ^ b)).map pass3CharPFromCat, ?_, ?_⟩
  · rw [pass3CharP_accesses]; exact hacc
  · intro x o u v
    rw [pass3CharP_exec inst, pow_eq inst]
    exact hex x o u v

public theorem t8c_ben_or_cleve_three_reg_ncring :
    ∀ (M : Type) [NCRing M] (k : Nat) (dst ctrl aux : Fin 3) (offset : Nat) (pos : Bool),
      dst ≠ ctrl → dst ≠ aux → ctrl ≠ aux →
      ∃ prog : List BOC3Op, prog.length = 4 ^ k ∧ (∀ op ∈ prog, op.isValid) ∧
        ∀ (xs : Nat → M) (st : Fin 3 → M), BOC3Prog.exec xs prog st =
          fun r => if r = dst then (if pos then st dst + ncRangeProd xs offset (2 ^ k) * st ctrl
                                    else st dst + -(ncRangeProd xs offset (2 ^ k) * st ctrl)) else st r := by
  intro M inst k dst ctrl aux offset pos hdc hda hca
  rcases @Catalytic.Solution.t8c_ben_or_cleve_three_reg_ncring M (toCatNCRing inst) k dst ctrl aux offset pos hdc hda hca with
    ⟨hlen, hval, hex⟩
  refine ⟨(Catalytic.bocProdProg k dst ctrl aux offset pos).map bocFromCat, ?_, ?_, ?_⟩
  · rw [List.length_map]; exact hlen
  · intro op hmem
    rcases List.mem_map.mp hmem with ⟨cop, hcop, rfl⟩
    cases cop; exact hval _ hcop
  · intro xs st
    rw [boc_exec inst, ncRangeProd_eq inst]
    exact hex xs st

public theorem t9b_quantum_catalytic_phase_kickback :
    ∀ (R W C : Type) [CRing R] [CRing C] (χ : AddChar R C) (f : R) (U U_inv : R × W → R × W),
      (∀ o w, U (o, w) = (o + f, w)) → (∀ s, U_inv (U s) = s) → (∀ s, U (U_inv s) = s) →
      ∀ (ψ_cat : W → C) (o : R) (w : W),
        applyPermUnitary U_inv (fun p => χ.toFun (-p.1) * ψ_cat p.2) (o, w) =
          χ.toFun f * (χ.toFun (-o) * ψ_cat w) := by
  intro R W C instR instC χ f U U_inv hU hL hR
  letI : Catalytic.CRing R := toCatCRing instR
  letI : Catalytic.CRing C := toCatCRing instC
  let χ' : Catalytic.AddChar R C := ⟨χ.toFun, χ.map_zero, χ.map_add⟩
  intro ψ_cat o w
  exact (Catalytic.Solution.t9b_quantum_catalytic_phase_kickback R W C χ' f U U_inv hU hL hR).1 ψ_cat o w

@[instance_reducible]
private def toCatFieldK {K : Type u} (inst : FieldK K) : Catalytic.FieldK K where
  toCRing := toCatCRing inst.toCRing
  inv := inst.inv
  mul_inv := inst.mul_inv
  zero_ne_one := inst.zero_ne_one

@[instance_reducible]
private def toCatChar0Field {K : Type u} (inst : Char0Field K) : Catalytic.Char0Field K where
  toFieldK := toCatFieldK inst.toFieldK
  char_zero := fun n hn => by
    rw [← natCast_eq inst.toCRing]
    exact inst.char_zero n hn

public theorem t11a_uniform_three_reg_all_t :
    ∀ (K : Type) [Char0Field K] (t : Nat), 5 ≤ t →
      ∃ prog : List (Pass3InstrR K), Pass3Prog.accesses prog = t ∧
        ∀ x o u v : K, Pass3Prog.exec x prog (o, u, v) = (o + CRing.pow x t, u, v) := by
  intro K inst t ht
  rcases @Catalytic.Solution.t11a_uniform_three_reg_all_t K (toCatChar0Field inst) t ht with ⟨hacc, hex⟩
  refine ⟨(@Catalytic.uniformProg3 K (toCatFieldK inst.toFieldK) t).map pass3FromCat, ?_, ?_⟩
  · rw [pass3_accesses]; exact hacc
  · intro x o u v
    rw [pass3_exec inst.toCRing, pow_eq inst.toCRing]
    exact hex x o u v

private def pass4SharpInstrToFull {R : Type u} [CRing R] :
    Catalytic.Pass4SharpInstr R → Pass4FullInstrR R
  | .addOut terms => .addOut terms
  | .addWorkW [(_, _, c12), (_, _, c3)] => .addY3 c12 c3
  | .addWorkW [(_, _, c12)] => .addY3 c12 0
  | .addWorkW _ => .addY3 0 0
  | .addWorkV c _ => .addY2 c
  | .addInputU α => .addInputY1 α

private def isSharpFull {R : Type u} : List (Catalytic.Pass4SharpInstr R) → Prop
  | [] => True
  | .addOut _ :: rest => isSharpFull rest
  | .addWorkW [(1, 1, _), (3, 0, _)] :: rest => isSharpFull rest
  | .addWorkW [(1, 1, _)] :: rest => isSharpFull rest
  | .addWorkV _ 2 :: rest => isSharpFull rest
  | .addInputU _ :: rest => isSharpFull rest
  | _ :: _ => False

private theorem pass4Sharp_accesses {R : Type u} [CRing R] (p : List (Catalytic.Pass4SharpInstr R)) :
    Pass4FullProg.accesses (p.map pass4SharpInstrToFull) = Catalytic.Pass4SharpProg.accesses p := by
  induction p with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | addOut _ => exact ih
    | addWorkW ts =>
      cases ts with
      | nil => exact ih
      | cons t1 r1 =>
        cases r1 with
        | nil => exact ih
        | cons t2 r2 => cases r2 <;> exact ih
    | addWorkV _ _ => exact ih
    | addInputU _ => exact congrArg (1 + ·) ih

private theorem pass4Sharp_exec {R : Type u} (inst : CRing R) (x : R) :
    ∀ (p : List (Catalytic.Pass4SharpInstr R)), isSharpFull p →
      ∀ (st : R × R × R × R),
        Pass4FullProg.exec x (p.map pass4SharpInstrToFull) st =
          @Catalytic.Pass4SharpProg.exec R (toCatCRing inst) x p st := by
  letI : CRing R := inst
  letI : Catalytic.CRing R := toCatCRing inst
  have htriv : ∀ (y1 y2 y3 : R) (ts : List (Nat × Nat × Nat × R)),
      evalTrivar y1 y2 y3 ts = @Catalytic.evalTrivarS R (toCatCRing inst) y1 y2 y3 ts := by
    intro y1 y2 y3 ts
    induction ts with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨e1, e2, e3, c⟩
      change c * (CRing.pow y1 e1 * (CRing.pow y2 e2 * CRing.pow y3 e3)) + evalTrivar y1 y2 y3 tl =
        c * (Catalytic.CRing.pow y1 e1 * (Catalytic.CRing.pow y2 e2 * Catalytic.CRing.pow y3 e3)) +
          @Catalytic.evalTrivarS R (toCatCRing inst) y1 y2 y3 tl
      rw [pow_eq inst, pow_eq inst, pow_eq inst, ih]
  intro p hp
  induction p with
  | nil => intro _; rfl
  | cons i rest ih =>
    intro ⟨o, u, v, w⟩
    cases i with
    | addOut ts =>
      have hrest := ih hp
      change Pass4FullProg.exec x (rest.map pass4SharpInstrToFull) (o + evalTrivar u v w ts, u, v, w) =
        @Catalytic.Pass4SharpProg.exec R (toCatCRing inst) x rest
          (o + @Catalytic.evalTrivarS R (toCatCRing inst) u v w ts, u, v, w)
      rw [htriv]; exact hrest _
    | addWorkW ts =>
      match ts, hp with
      | [(1, 1, c12), (3, 0, c3)], hrest =>
        have hstep : w + (c12 * (u * v) + c3 * CRing.pow u 3) =
            w + @Catalytic.evalBivarS R (toCatCRing inst) u v [(1, 1, c12), (3, 0, c3)] := by
          change w + (c12 * (u * v) + c3 * CRing.pow u 3) =
            w + (c12 * (Catalytic.CRing.pow u 1 * Catalytic.CRing.pow v 1) +
              (c3 * (Catalytic.CRing.pow u 3 * Catalytic.CRing.pow v 0) + 0))
          rw [Catalytic.CRing.pow_one, Catalytic.CRing.pow_one,
              Catalytic.CRing.pow_zero, Catalytic.CRing.mul_one, Catalytic.CRing.add_zero, pow_eq inst]
        change Pass4FullProg.exec x (rest.map pass4SharpInstrToFull)
            (o, u, v, w + (c12 * (u * v) + c3 * CRing.pow u 3)) =
          @Catalytic.Pass4SharpProg.exec R (toCatCRing inst) x rest
            (o, u, v, w + @Catalytic.evalBivarS R (toCatCRing inst) u v [(1, 1, c12), (3, 0, c3)])
        rw [hstep]; exact ih hrest _
      | [(1, 1, c12)], hrest =>
        have hstep : w + (c12 * (u * v) + 0 * CRing.pow u 3) =
            w + @Catalytic.evalBivarS R (toCatCRing inst) u v [(1, 1, c12)] := by
          change w + (c12 * (u * v) + 0 * CRing.pow u 3) =
            w + (c12 * (Catalytic.CRing.pow u 1 * Catalytic.CRing.pow v 1) + 0)
          rw [Catalytic.CRing.pow_one, Catalytic.CRing.pow_one, Catalytic.CRing.zero_mul]
        change Pass4FullProg.exec x (rest.map pass4SharpInstrToFull)
            (o, u, v, w + (c12 * (u * v) + 0 * CRing.pow u 3)) =
          @Catalytic.Pass4SharpProg.exec R (toCatCRing inst) x rest
            (o, u, v, w + @Catalytic.evalBivarS R (toCatCRing inst) u v [(1, 1, c12)])
        rw [hstep]; exact ih hrest _
    | addWorkV c d =>
      match d, hp with
      | 2, hrest =>
        change Pass4FullProg.exec x (rest.map pass4SharpInstrToFull) (o, u, v + c * CRing.pow u 2, w) =
          @Catalytic.Pass4SharpProg.exec R (toCatCRing inst) x rest (o, u, v + c * Catalytic.CRing.pow u 2, w)
        rw [pow_eq inst]; exact ih hrest _
    | addInputU α =>
      exact ih hp _

public theorem t12a_four_reg_4call_x7_char_ne_2_3 :
    ∀ (R : Type) [CRing R] (inv486 : R), inv486 * CRing.intCast 486 = 1 →
      ∃ prog : List (Pass4FullInstrR R), Pass4FullProg.accesses prog = 4 ∧
        ∀ x o y1 y2 y3 : R, Pass4FullProg.exec x prog (o, y1, y2, y3) = (o + CRing.pow x 7, y1, y2, y3) := by
  intro R inst inv486 hinv
  have hinv' : inv486 * @Catalytic.CRing.intCast R (toCatCRing inst) 486 = 1 := by
    rw [← intCast_eq inst]; exact hinv
  rcases @Catalytic.Solution.t12a_four_reg_4call_x7_char_ne_2_3 R (toCatCRing inst) inv486 hinv' with ⟨hacc, hex⟩
  let pcat := @Catalytic.Pass4SharpIntProg.scaleOut R (toCatCRing inst) inv486 Catalytic.prog4_r4_x7
  have hsf : isSharpFull pcat := by
    simp [pcat, Catalytic.prog4_r4_x7, Catalytic.Pass4SharpIntProg.scaleOut,
          Catalytic.Pass4SharpIntInstr.scaleOut, isSharpFull]
  refine ⟨pcat.map pass4SharpInstrToFull, ?_, ?_⟩
  · rw [pass4Sharp_accesses]; exact hacc
  · intro x o y1 y2 y3
    rw [pass4Sharp_exec inst x pcat hsf, pow_eq inst]
    exact hex x o y1 y2 y3

private theorem wPart_eq_cat (ds : List Nat) : ∀ D : Nat, wPart ds D = Catalytic.wPart ds D := by
  induction ds with
  | nil => intro _; rfl
  | cons d rest ih =>
    intro D
    unfold wPart Catalytic.wPart
    by_cases hd : d = 0
    · simp [hd]
    · simp only [hd, ↓reduceIte]
      have hsn : ∀ (n : Nat) (f g : Nat → Nat), (∀ i < n, f i = g i) →
          sumNat n f = Catalytic.sumNat n g := by
        intro n f g h
        induction n with
        | zero => rfl
        | succ k ihk =>
          change sumNat k f + f k = Catalytic.sumNat k g + g k
          rw [ihk (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k)]
      exact hsn _ _ _ (fun l _ => ih (D - l * d))

private theorem wPartTarget_eq_cat (ds : List Nat) (D : Nat) :
    wPartTarget ds D = Catalytic.wPartTarget ds D := by
  unfold wPartTarget Catalytic.wPartTarget
  have hsn : ∀ (n : Nat) (f g : Nat → Nat), (∀ i < n, f i = g i) →
      sumNat n f = Catalytic.sumNat n g := by
    intro n f g h
    induction n with
    | zero => rfl
    | succ k ihk =>
      change sumNat k f + f k = Catalytic.sumNat k g + g k
      rw [ihk (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k)]
  exact hsn _ _ _ (fun k _ => wPart_eq_cat ds k)

public theorem t12b_weighted_simplex_barrier :
    (∀ (ds : List Nat), (∀ x ∈ ds, 0 < x) → ∀ (t D : Nat), 1 ≤ t →
      wPartTarget ds D ≤ t * wPart ds D → D ≤ (ds.length + 1) * (t - 1)) ∧
    (4 ^ 7 < 7 ^ 5 ∧ ∀ (d1 d2 t D : Nat), 0 < d1 → 0 < d2 → 13 ≤ t →
      wPartTarget [d1, d2] D ≤ t * wPart [d1, d2] D → D ≤ 3 * t - 3 ∧ D ^ 5 < t ^ 7) := by
  refine ⟨fun ds hpos t D ht hdim => ?_, Catalytic.Solution.t12b_weighted_simplex_barrier.2.1,
          fun d1 d2 t D hd1 hd2 ht hdim => ?_⟩
  · rw [wPartTarget_eq_cat, wPart_eq_cat] at hdim
    exact Catalytic.Solution.t12b_weighted_simplex_barrier.1 ds hpos t D ht hdim
  · rw [wPartTarget_eq_cat, wPart_eq_cat] at hdim
    exact Catalytic.Solution.t12b_weighted_simplex_barrier.2.2 d1 d2 t D hd1 hd2 ht hdim

public theorem t12c_trotter_optimality_all_r_ge_5 :
    ∀ (r t : Nat), 5 ≤ r → 6 ≤ t →
      ∃ p q : Nat, 0 < q ∧ 4 ^ p < t ^ q ∧ ((r - 1) * t - (2 * r - 3)) ^ q < (2 * r - 1) ^ p :=
  Catalytic.Solution.t12c_trotter_optimality_all_r_ge_5

public theorem t13a_noncomm_cook_mertz_diff :
    ∀ (M : Type) [NCRing M] (ys : List M), (∀ a ∈ ys, ∀ b ∈ ys, a * b = b * a) →
      ∀ u : M,
        (∀ m : Nat, m < ys.length → multiDiffNC ys (fun z => NCRing.pow z m) u = 0) ∧
        multiDiffNC ys (fun z => NCRing.pow z ys.length) u = NCRing.natCast (fact ys.length) * listProdNC ys := by
  intro M inst ys hcomm u
  have hncNat : ∀ n : Nat, @NCRing.natCast M inst n = @Catalytic.NCRing.natCast M (toCatNCRing inst) n := by
    intro n; induction n with | zero => rfl | succ k ih => exact congrArg (· + (1 : M)) ih
  have hncPow : ∀ (a : M) (n : Nat), @NCRing.pow M inst a n = @Catalytic.NCRing.pow M (toCatNCRing inst) a n := by
    intro a n; induction n with | zero => rfl | succ k ih => exact congrArg (· * a) ih
  have hprod : ∀ L : List M, @listProdNC M inst L = @Catalytic.listProdNC M (toCatNCRing inst) L := by
    intro L; induction L with | nil => rfl | cons hd tl ih => exact congrArg (hd * ·) ih
  have hdiff : ∀ (L : List M) (f g : M → M), (∀ z, f z = g z) → ∀ v : M,
      @multiDiffNC M inst L f v = @Catalytic.multiDiffNC M (toCatNCRing inst) L g v := by
    intro L f g hfg
    induction L with
    | nil => intro v; exact hfg v
    | cons y rest ih =>
      intro v
      change @multiDiffNC M inst rest f (v + y) + -(@multiDiffNC M inst rest f v) =
        @Catalytic.multiDiffNC M (toCatNCRing inst) rest g (v + y) +
          -(@Catalytic.multiDiffNC M (toCatNCRing inst) rest g v)
      rw [ih (v + y), ih v]
  have hfact : ∀ n : Nat, fact n = Catalytic.fact n := by
    intro n; induction n with | zero => rfl | succ k ih => exact congrArg ((k + 1) * ·) ih
  rcases @Catalytic.Solution.t13a_noncomm_cook_mertz_diff M (toCatNCRing inst) ys hcomm u with ⟨h0, htop⟩
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [hdiff ys _ _ (fun z => hncPow z m) u]; exact h0 m hm
  · rw [hdiff ys _ _ (fun z => hncPow z ys.length) u, hncNat, hfact, hprod]; exact htop

end Catalytic.Palomar
