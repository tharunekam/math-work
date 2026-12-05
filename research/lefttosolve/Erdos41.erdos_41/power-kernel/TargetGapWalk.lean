module
prelude
public import TargetGapDominance

@[expose] public section
namespace Erdos41.TargetGapWalk
open TargetGapCertificate TargetGapDominance

structure Step where
  gap : Nat
  plus : Bool
  deriving Repr, DecidableEq

def count (b : Bool) : List Step → Nat
  | [] => 0
  | t::ts => (if t.plus=b then 1 else 0)+count b ts

def mass (F : Nat) (b : Bool) : List Step → Nat
  | [] => 0
  | t::ts => (if t.plus=b then weight F t.gap else 0)+mass F b ts

theorem mass_le (F e : Nat) (b : Bool) (ts : List Step)
    (all : ∀ t∈ts, e≤t.gap ∧ t.gap≤F) :
    mass F b ts≤count b ts*weight F e := by
  induction ts with
  | nil => simp [mass,count]
  | cons t ts ih =>
    have element := all t (by simp)
    have rest := ih (fun x hx => all x (List.mem_cons_of_mem t hx))
    by_cases same : t.plus=b
    · simp only [mass,count,if_pos same,Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add (weight_le F e t.gap element.1 element.2) rest
    · simpa only [mass,count,if_neg same,Nat.zero_add] using rest

def total (F : Nat) (s : State) (ts : List Step) : Int :=
  s.value*((3^(F-s.gap):Nat):Int)+(mass F true ts:Nat)-(mass F false ts:Nat)

/-- Every nonzero prefix fits its sign budgets and its remaining gaps are
at least the next gap. Capacities are explicit throughout the walk. -/
def feasible (c : Config) (F : Nat) (s : State) : List Step → Prop
  | [] => s.gap≤F
  | t::ts => 0<s.remaining ∧ s.gap≤t.gap ∧
    (∀ u∈t::ts, t.gap≤u.gap ∧ u.gap≤F) ∧
    (if 0<s.value then count false (t::ts) else count true (t::ts))≤opposite c s ∧
    allowed c s t.gap t.plus=true ∧ (next s t.gap t.plus).value≠0 ∧
    feasible c F (next s t.gap t.plus) ts

private theorem split_pow (d e F : Nat) (de : d≤e) (ef : e≤F) :
    (3:Nat)^(F-d)=3^(e-d)*3^(F-e) := by
  have eq : (e-d)+(F-e)=F-d := by omega
  exact (congrArg (fun k => (3:Nat)^k) eq.symm).trans (Nat.pow_add ..)

theorem total_step (F : Nat) (s : State) (t : Step) (ts : List Step)
    (de : s.gap≤t.gap) (ef : t.gap≤F) :
    total F s (t::ts)=total F (next s t.gap t.plus) ts := by
  have sc : s.value*((3^(F-s.gap):Nat):Int) =
      (s.value*((3^(t.gap-s.gap):Nat):Int))*((3^(F-t.gap):Nat):Int) := by
    rw [split_pow s.gap t.gap F de ef,Int.natCast_mul,Int.mul_assoc]
  cases flag : t.plus <;>
    simp only [total,mass,next,flag,if_true,if_false,Bool.false_eq_true,Bool.true_eq_false,
      Nat.zero_add,weight,Int.natCast_add,Int.natCast_mul,Int.add_mul,Int.neg_mul,sc] <;> omega

private theorem final_margin (c : Config) (s : State) (F : Nat) (cap : s.gap≤F)
    (pos : 0<margin c s) : c.numerator*3^F≤c.denominator*(total F s []).natAbs := by
  have bound : c.numerator*3^s.gap≤c.denominator*s.value.natAbs :=
    Nat.le_of_lt (Nat.sub_pos_iff_lt.mp pos)
  have pieces := Nat.mul_le_mul_right (3^(F-s.gap)) bound
  have eq : 3^F=(3:Nat)^s.gap*3^(F-s.gap) :=
    (congrArg (fun k => (3:Nat)^k) (Nat.add_sub_of_le cap).symm).trans (Nat.pow_add ..)
  simpa only [total,mass,Int.natCast_zero,Int.add_zero,Int.sub_zero,Int.natAbs_mul,
    Int.natAbs_natCast,eq,Nat.mul_assoc] using pieces

/-- Main soundness theorem for a checked target-gap tree, allowing all
natural continuation gaps, every admissible sign pattern and repetitions. -/
theorem separates (c : Config) (F : Nat) (s : State) (ts : List Step)
    (proof : Certified c s) (fits : feasible c F s ts) :
    c.numerator*3^F≤c.denominator*(total F s ts).natAbs := by
  induction ts generalizing s with
  | nil => exact final_margin c s F fits (margin_positive proof)
  | cons t ts ih =>
    obtain ⟨remaining,ord,bounded,cap,allow,nz,rest⟩ := fits
    have ef := (bounded t (by simp)).2
    cases edge : far c s t.gap with
    | false =>
      rw [total_step F s t ts ord ef]
      exact ih _ (follow proof t.gap t.plus remaining ord edge allow nz) rest
    | true =>
      apply far_separates c s t.gap F _ _ ord ef (margin_positive proof) edge
      by_cases pos : 0<s.value
      · rw [if_pos pos] at cap ⊢
        exact Nat.le_trans (mass_le F t.gap false (t::ts) bounded) (Nat.mul_le_mul_right _ cap)
      · rw [if_neg pos] at cap ⊢
        exact Nat.le_trans (mass_le F t.gap true (t::ts) bounded) (Nat.mul_le_mul_right _ cap)

end Erdos41.TargetGapWalk
#print axioms Erdos41.TargetGapWalk.separates
