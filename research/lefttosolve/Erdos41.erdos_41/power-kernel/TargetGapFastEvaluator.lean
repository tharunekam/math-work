module
prelude
public import TargetGapArithmetic

@[expose] public section
namespace Erdos41.TargetGapEvaluator
open TargetGapCertificate

def seek (c : Config) (s : State) : Nat → Nat → Nat
  | 0,e => e
  | budget+1,e => if far c s e then e else seek c s budget (e+1)

def evaluate (c : Config) (limit : Nat) : Nat → State → Bool
  | 0,s => decide (0<margin c s) && decide (s.remaining=0)
  | k+1,s => decide (0<margin c s) && (decide (s.remaining=0) ||
      (let stop:=seek c s limit s.gap
       decide (s.gap≤stop) && far c s stop && (options c s stop).all (evaluate c limit k)))

private theorem terminal (c : Config) (s : State) (stop : Nat) (pos : 0<margin c s) (done_ : s.remaining=0) :
    Certified c s := by
  exact Certified.node s stop [] (by simp [envelope,pos,done_]) (by simp)

theorem sound (c : Config) (limit k : Nat) (s : State) (valid : evaluate c limit k s=true) :
    Certified c s := by
  induction k generalizing s with
  | zero =>
    simp only [evaluate,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact terminal c s limit valid.1 valid.2
  | succ k ih =>
    simp only [evaluate,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
    by_cases done_ : s.remaining=0
    · exact terminal c s limit valid.1 done_
    · rcases valid.2 with eq|more
      · contradiction
      · exact Certified.node s (seek c s limit s.gap) (options c s (seek c s limit s.gap)) (arithmetic c s _ valid.1 done_ more.1.1 more.1.2)
          (fun t ht => ih t (more.2 t ht))

end Erdos41.TargetGapEvaluator
#print axioms Erdos41.TargetGapEvaluator.sound
