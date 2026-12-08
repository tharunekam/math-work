prelude
import WitegConfigBudget
import Init.Data.Rat.Lemmas
import Init.Data.List.Nat.Range
import Init.Data.List.Impl
import Init.Data.AC
import Init.Omega

namespace WitegForest.BudgetGeometric
open Fraction ConfigBudget
set_option format.width 200

/-- The same rational recursion as the geometric sum of terminal costs. -/
def geom (r : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => geom r n + r^n

def budget (K I : Nat) (r s : Rat) : Rat :=
  2*(1/(1-r))*(s/(1-s)) + 2*(1/(1-r)-geom r (I+1)) + 2*(1/2:Rat)^K*geom r (I+1)

private theorem pow_reciprocal (x : Rat) (n : Nat) : (1/x)^n = 1/(x^n) := by
  induction n with
  | zero => simp only [Rat.pow_zero]; decide +kernel
  | succ n ih =>
    rw [Rat.pow_succ,ih,Rat.pow_succ]
    simp only [Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]
    exact Rat.mul_comm _ _

private theorem reciprocal_append (a b : List Nat) :
    reciprocalSum (a++b) = reciprocalSum a + reciprocalSum b := by
  induction a with
  | nil => exact (Rat.zero_add _).symm
  | cons v vs ih => simp only [List.cons_append,reciprocalSum,ih,Rat.add_assoc]

theorem finite_powers (w n : Nat) :
    reciprocalSum ((List.range n).map (w^·)) = geom (1/(w:Rat)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,reciprocal_append,ih,geom,pow_reciprocal]
    simp only [List.map_cons,List.map_nil,reciprocalSum,Rat.add_zero,value_eq_div,Rat.natCast_pow]
    rfl

private theorem sub_one_cast {n : Nat} (h : 1<n) : (n:Rat)-1 = ((n-1:Nat):Rat) := by
  have hn : n-1+1=n := by omega
  have hcast : ((n-1:Nat):Rat)+1=(n:Rat) := (Rat.natCast_add (n-1) 1).symm.trans (congrArg (fun k : Nat => (k:Rat)) hn)
  rw [←hcast,Rat.add_sub_cancel]

private theorem reciprocal_constants {n : Nat} (h : 1<n) :
    1/(1-1/(n:Rat))=(n:Rat)/((n-1:Nat):Rat) ∧
    (1/(n:Rat))/(1-1/(n:Rat))=1/((n-1:Nat):Rat) := by
  let x : Rat := n
  let m : Rat := (n-1:Nat)
  have xn : x ≠ 0 := fun hx => by have := Rat.natCast_eq_zero_iff.mp hx; omega
  have mn : m ≠ 0 := fun hm => by have := Rat.natCast_eq_zero_iff.mp hm; omega
  have diff : x-1=m := sub_one_cast h
  have prod : (1-1/x)*x=m := by
    rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.one_mul, Rat.neg_mul, Rat.div_mul_cancel xn]
    simpa only [Rat.sub_eq_add_neg] using diff
  have inv : (1-1/x)⁻¹=x/m := by
    apply Rat.inv_eq_of_mul_eq_one
    rw [Rat.div_def x m, ← Rat.mul_assoc,prod, Rat.mul_inv_cancel m mn]
  constructor
  · change 1/(1-1/x) = x/m
    rw [Rat.div_def,Rat.one_mul,inv]
  · change (1/x)/(1-1/x) = 1/m
    rw [Rat.div_def _ (1-1/x),inv,Rat.div_def x m,←Rat.mul_assoc,Rat.div_mul_cancel xn,Rat.div_def]

/-- The search formula for arbitrary cutoffs, including its finite reciprocal sum. -/
def explicitBudget (w Z K I : Nat) : Rat :=
  let s := reciprocalSum ((List.range (I+1)).map (w^·))
  value ⟨2*w,(w-1)*(Z-1)⟩ + value ⟨2,1⟩*(value ⟨w,w-1⟩-s) + value ⟨2,2^K⟩*s

theorem explicit_eq {w Z : Nat} (hw : 1<w) (hZ : 1<Z) (K I : Nat) :
    explicitBudget w Z K I = budget K I (1/(w:Rat)) (1/(Z:Rat)) := by
  unfold explicitBudget budget
  rw [finite_powers,(reciprocal_constants hw).1,(reciprocal_constants hZ).2,pow_reciprocal]
  have invone : (1:Rat)⁻¹=1 := by decide +kernel
  simp only [value_eq_div,Rat.natCast_mul,Rat.natCast_pow,Rat.div_def,
    Rat.natCast_ofNat,Rat.inv_mul_rev,Rat.one_mul,invone,Rat.mul_one]
  have swap (a b c : Rat) : a*(b*c)=b*(a*c) := by
    rw [←Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]
  simp only [Rat.mul_comm, swap]

theorem budgetValue_eq {w Z : Nat} (hw : 1<w) (hZ : 1<Z) :
    budgetValue w Z = budget (kLimit Z) (iLimit w Z) (1/(w:Rat)) (1/(Z:Rat)) :=
  explicit_eq hw hZ (kLimit Z) (iLimit w Z)

def correctionValue (Z : Nat) : Mode → Rat
  | .ordinary => 0
  | .parity => 4/(3*(Z:Rat))
  | .sixHoles => (1365/1024:Rat)*(1/(Z:Rat))

theorem correction_eq (Z : Nat) (mode : Mode) : value (correction Z mode) = correctionValue Z mode := by
  cases mode with
  | ordinary => change value ⟨0,1⟩ = 0; decide +kernel
  | parity =>
    change value ⟨4,3*Z⟩ = 4/(3*(Z:Rat))
    rw [value_eq_div,Rat.natCast_mul]
    rfl
  | sixHoles =>
    change value ⟨1365,1024*Z⟩ = (1365/1024:Rat)*(1/(Z:Rat))
    rw [value_eq_div,Rat.natCast_mul]
    simp only [Rat.div_def,Rat.inv_mul_rev,Rat.one_mul]
    change 1365*((Z:Rat)⁻¹*(1024:Rat)⁻¹) = (1365*(1024:Rat)⁻¹)*(Z:Rat)⁻¹
    rw [Rat.mul_assoc, Rat.mul_comm (Z:Rat)⁻¹]

theorem tailCap_eq (w e : Nat) (mode : Mode) (ok : (makeConfig w e mode).valid = true) :
    let Z := 2^e
    value (makeConfig w e mode).tailCap =
      (1-(budget (kLimit Z) (iLimit w Z) (1/(w:Rat)) (1/(Z:Rat)) - correctionValue Z mode))⁻¹ := by
  obtain ⟨hw,hZ,_⟩ := (valid_iff w e mode).mp ok
  exact (corrected_budget w e mode ok).2.trans (by rw [budgetValue_eq hw hZ,correction_eq])

#print axioms correction_eq
#print axioms tailCap_eq
#print axioms pow_reciprocal
#print axioms reciprocal_append
#print axioms finite_powers
#print axioms sub_one_cast
#print axioms reciprocal_constants
#print axioms explicit_eq
#print axioms budgetValue_eq
end WitegForest.BudgetGeometric
