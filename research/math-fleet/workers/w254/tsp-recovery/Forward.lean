prelude
import Execution
import Init.Data.List.Nat.Range

namespace W254

universe u v
variable {I : Type u} {S : Type v}

/-- Every non-exit successor of an instruction in the interval is strictly forward. -/
def forwardCheck (prog : List I) (successors : Nat → I → List Nat) (lo hi : Nat)
    (exits : List Nat) : Bool :=
  (List.range (hi+1-lo)).all fun i =>
    let p := lo+i
    match prog[p]? with
    | none => false
    | some c => (successors p c).all fun q => decide (q∈exits ∨ (p<q ∧ q≤hi))

theorem forwardTrace {prog : List I} {pc : S → Nat} {step : I → S → S}
    {successors : Nat → I → List Nat}
    (legal : ∀ c s, pc (step c s) ∈ successors (pc s) c)
    {lo hi : Nat} {exits : List Nat} (cert : forwardCheck prog successors lo hi exits=true)
    (s : S) (low : lo≤pc s) (high : pc s≤hi) :
    ∃ k t, Steps prog pc step k s t ∧ k≤hi+1-pc s ∧ pc t∈exits := by
  have bounded : ∀ fuel (s : S), lo≤pc s → pc s≤hi → hi+1-pc s≤fuel →
      ∃ k t, Steps prog pc step k s t ∧ k≤fuel ∧ pc t∈exits := by
    intro fuel
    induction fuel with
    | zero => intro s _ _ _; omega
    | succ fuel ih =>
      intro s hl hh budget
      obtain ⟨i,addr⟩ := Nat.exists_eq_add_of_le hl
      have member : i∈List.range (hi+1-lo) := List.mem_range.mpr (by omega)
      have entry := List.all_eq_true.mp cert i member
      change (match prog[lo+i]? with
        | none => false
        | some c => (successors (lo+i) c).all fun q => decide (q∈exits ∨ (lo+i<q ∧ q≤hi)))=true at entry
      rw [←addr] at entry
      cases fetch : prog[pc s]? with
      | none => rw [fetch] at entry; cases entry
      | some c =>
        rw [fetch] at entry
        have out := of_decide_eq_true (List.all_eq_true.mp entry _ (legal c s))
        cases out with
        | inl stop => exact ⟨1,step c s,Steps.single fetch,by omega,stop⟩
        | inr next =>
          have low' : lo≤pc (step c s) := Nat.le_trans hl (Nat.le_of_lt next.1)
          have left : hi+1-pc (step c s)≤fuel := by omega
          obtain ⟨k,t,trace,kb,stop⟩ := ih (step c s) low' next.2 left
          exact ⟨k+1,t,Steps.more fetch trace,by omega,stop⟩
  exact bounded _ s low high (Nat.le_refl _)

#print axioms forwardTrace

end W254
