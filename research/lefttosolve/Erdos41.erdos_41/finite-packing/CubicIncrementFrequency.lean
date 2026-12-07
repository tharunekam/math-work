module
prelude
public import AdditiveGrid2048
public import CubicPriceFrequency
public import SmoothStretchCrossing

@[expose] public section
namespace Erdos41.CubicIncrementFrequency
open CrossingHorizon SmoothStretchCrossing

/-- Each rank segment, wherever it begins, contains a whole run of
forward gaps greater than the cube of the corresponding rank distance. -/
theorem increment_run (a : Nat → Nat) (rising : Increasing a)
    (unique : ListTripleBridge.Unique (fun x => ∃i,a i=x))
    (base N : Nat) (long : 2252937086318400≤N) :
    ∃i,0<i ∧ i+N/2048≤N ∧
      ∀j,i≤j → j≤i+N/2048 → j^3<a (base+j)-a base := by
  let f := segment a base
  have order : Increasing f := segment_increasing a rising base
  have inj (i j : Nat) (eq : f i=f j) : i=j := by
    by_cases h : i<j
    · exact False.elim ((Nat.ne_of_lt (order i j h)) eq)
    · by_cases g : j<i
      · exact False.elim ((Nat.ne_of_lt (order j i g)) eq.symm)
      · omega
  exact AdditiveGrid2048.every_prefix f (fun _ _ h => mono order h) inj
    (segment_unique a rising unique base) N long

/-- The outside index starts at zero; the actual forward displacement is d+1. -/
def succeeds (a : Nat → Nat) (base d : Nat) : Bool :=
  decide ((d+1)^3<a (base+(d+1))-a base)

private theorem full_block (p : Nat → Bool) (s l : Nat)
    (all : ∀d,d<l → p (s+d)=true) :
    CubicPriceFrequency.count p (s+l)=CubicPriceFrequency.count p s+l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have last := all l (Nat.lt_succ_self l)
    rw [Nat.add_succ,CubicPriceFrequency.count,last,if_pos rfl]
    rw [ih (fun d h => all d (by omega))]
    omega

theorem each_base (a : Nat → Nat) (rising : Increasing a)
    (unique : ListTripleBridge.Unique (fun x => ∃i,a i=x)) (base N : Nat)
    (long : 2252937086318400≤N) :
    N/2048+1≤CubicPriceFrequency.count (succeeds a base) N := by
  obtain ⟨i,ip,limit,win⟩ := increment_run a rising unique base N long
  have block := full_block (succeeds a base) (i-1) (N/2048+1) (by
    intro d hd
    apply decide_eq_true
    exact win ((i-1+d)+1) (by omega) (by omega))
  have tail := CubicPriceFrequency.count_mono (succeeds a base)
    (i-1+(N/2048+1)) N (by omega)
  omega

/-- Count all ordered pairs with starting ranks base,...,base+width-1
and rank distances 1,...,N whose forward value difference exceeds its rank cube. -/
def pairs (a : Nat → Nat) (base N : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => pairs a base N t+CubicPriceFrequency.count (succeeds a (base+t)) N

theorem rectangle (a : Nat → Nat) (rising : Increasing a)
    (unique : ListTripleBridge.Unique (fun x => ∃i,a i=x))
    (base N width : Nat) (long : 2252937086318400≤N) :
    width*(N/2048+1)≤pairs a base N width := by
  induction width with
  | zero => simp [pairs]
  | succ w ih =>
    rw [Nat.succ_mul,pairs]
    exact Nat.add_le_add ih (each_base a rising unique (base+w) N long)

end Erdos41.CubicIncrementFrequency
#print axioms Erdos41.CubicIncrementFrequency.increment_run
#print axioms Erdos41.CubicIncrementFrequency.each_base
#print axioms Erdos41.CubicIncrementFrequency.rectangle
