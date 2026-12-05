module
prelude
public import TargetGapCertificate

@[expose] public section
namespace Erdos41.TargetGapEvaluator
open TargetGapCertificate

def options (c : Config) (s : State) (stop : Nat) : List State :=
  if s.remaining=0 then [] else
    (List.range (stop-s.gap)).flatMap fun d =>
      let e:=s.gap+d
      if far c s e then [] else
        [false,true].flatMap fun sign =>
          if allowed c s e sign && decide ((next s e sign).value≠0) then [next s e sign] else []

theorem arithmetic (c : Config) (s : State) (stop : Nat) (positive : 0<margin c s)
    (active : s.remaining≠0) (ord : s.gap≤stop) (last : far c s stop=true) :
    envelope c s stop (options c s stop)=true := by
  simp only [envelope,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨positive,Or.inr ⟨⟨ord,last⟩,?_⟩⟩
  intro d hd
  by_cases ended : far c s (s.gap+d)=true
  · exact Or.inl ended
  · right
    intro sign hs
    by_cases allowed' : allowed c s (s.gap+d) sign=true
    · by_cases zero : (next s (s.gap+d) sign).value=0
      · exact Or.inl (Or.inr zero)
      · apply Or.inr
        simp only [options,if_neg active]
        apply List.mem_flatMap.mpr
        refine ⟨d,hd,?_⟩
        simp only [ended]
        apply List.mem_flatMap.mpr
        refine ⟨sign,hs,?_⟩
        simp [allowed',zero]
    · apply Or.inl (Or.inl _)
      have t : allowed c s (s.gap+d) sign=false := Bool.eq_false_iff.mpr allowed'
      simp [t]


end Erdos41.TargetGapEvaluator
#print axioms Erdos41.TargetGapEvaluator.arithmetic
