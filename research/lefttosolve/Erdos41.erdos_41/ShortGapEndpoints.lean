module
prelude
public import PrefixTransplant

@[expose] public section
namespace Erdos41.ShortGapEndpoints

/-- A fixed positive gap determines both of its endpoints. -/
theorem unique {P : Nat → Prop} (H : PrefixTransplant.B3 P) {a b c d : Nat}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hab : a<b) (hcd : c<d) (eq : b-a=d-c) : a=c ∧ b=d := by
  have perm : ([a,b,c] : List Nat).Perm [a,a,d] := by
    apply H
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rfl
    · rfl
    · simp; omega
  have tail : ([b,c] : List Nat).Perm [a,d] := List.Perm.cons_inv perm
  have mem := tail.mem_iff.mp (show b ∈ ([b,c] : List Nat) by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  omega

/-- There is a list with at most two entries per allowed gap containing both
endpoints of every short positive gap, even for an infinite B₃ set. -/
theorem cover {P : Nat → Prop} (H : PrefixTransplant.B3 P) (h : Nat) :
    ∃ s : List Nat, s.length≤2*h ∧
      ∀ a b, P a → P b → a<b → b-a≤h → a∈s ∧ b∈s := by
  induction h with
  | zero =>
    refine ⟨[],by simp,?_⟩
    intro a b _ _ lt cap
    omega
  | succ h ih =>
    obtain ⟨s,hs,old⟩ := ih
    by_cases he : ∃ a b, P a ∧ P b ∧ a<b ∧ b-a=h+1
    · obtain ⟨u,v,hu,hv,huv,hgap⟩ := he
      refine ⟨u::v::s,by simp only [List.length_cons,Nat.mul_succ]; omega,?_⟩
      intro a b ha hb lt cap
      by_cases small : b-a≤h
      · obtain ⟨h₁,h₂⟩ := old a b ha hb lt small
        exact ⟨by simp [h₁],by simp [h₂]⟩
      · obtain ⟨rfl,rfl⟩ := unique H ha hb hu hv lt huv (by omega)
        simp
    · refine ⟨s,by omega,?_⟩
      intro a b ha hb hab cap
      apply old a b ha hb hab
      apply Classical.byContradiction
      intro hbad
      exact he ⟨a,b,ha,hb,hab,by omega⟩

end Erdos41.ShortGapEndpoints
#print axioms Erdos41.ShortGapEndpoints.unique
#print axioms Erdos41.ShortGapEndpoints.cover
