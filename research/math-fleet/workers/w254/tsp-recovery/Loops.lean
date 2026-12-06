prelude
import Execution

namespace W254
universe u v
variable {I : Type u} {S : Type v} {prog : List I} {pc : S → Nat} {step : I → S → S}

/-- An iteration may use fewer than the bound and can decrease its variant by more than one. -/
theorem Steps.bounded_loop (invariant stop : S → Prop) (variant : S → Nat) (cost : Nat)
    (iter : ∀ s, invariant s → ¬stop s →
      ∃ k t, Steps prog pc step k s t ∧ k≤cost ∧ invariant t ∧ variant t<variant s)
    (s : S) (initial : invariant s) :
    ∃ k t, Steps prog pc step k s t ∧ k≤variant s*cost ∧ invariant t ∧ stop t := by
  classical
  have aux : ∀ fuel s, variant s≤fuel → invariant s →
      ∃ k t, Steps prog pc step k s t ∧ k≤fuel*cost ∧ invariant t ∧ stop t := by
    intro fuel
    induction fuel with
    | zero =>
      intro s cap good
      by_cases hs : stop s
      · exact ⟨0,s,.zero _,Nat.zero_le _,good,hs⟩
      · obtain ⟨_,_,_,_,_,less⟩ := iter s good hs
        omega
    | succ fuel ih =>
      intro s cap good
      by_cases hs : stop s
      · exact ⟨0,s,.zero _,Nat.zero_le _,good,hs⟩
      · obtain ⟨k,t,first,price,good',less⟩ := iter s good hs
        obtain ⟨j,z,last,budget,inv,done⟩ := ih t (by omega) good'
        refine ⟨k+j,z,first.trans last,?_,inv,done⟩
        rw [Nat.succ_mul]
        omega
  exact aux _ s (Nat.le_refl _) initial

theorem Steps.then_bounded {a b : Nat} {s : S} {middle final : S → Prop}
    (first : ∃ k t, Steps prog pc step k s t ∧ k≤a ∧ middle t)
    (next : ∀ t, middle t → ∃ j u, Steps prog pc step j t u ∧ j≤b ∧ final u) :
    ∃ k u, Steps prog pc step k s u ∧ k≤a+b ∧ final u := by
  obtain ⟨k,t,trace,h,inv⟩ := first
  obtain ⟨j,u,tail,h',done⟩ := next t inv
  exact ⟨k+j,u,trace.trans tail,Nat.add_le_add h h',done⟩

#print axioms Steps.bounded_loop
#print axioms Steps.then_bounded
end W254
