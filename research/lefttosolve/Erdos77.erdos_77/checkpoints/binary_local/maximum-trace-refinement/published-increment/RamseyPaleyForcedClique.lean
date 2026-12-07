prelude
import RamseyPaleyCliqueScale
import Init.Data.List.Pairwise

namespace Erdos77PaleyForcedClique

open Erdos77PaleyAutomaton Erdos77PaleyCliqueScale

private theorem split_count {α : Type} (p : α → Bool) (V : List α) :
    (V.filter p).length+(V.filter (fun x => !(p x))).length=V.length := by
  induction V with
  | nil => rfl
  | cons a V ih => cases h:p a <;> simp [List.filter,h] <;> omega

def witness {α : Type} (R : α → α → Bool) (c : Bool) (n : Nat) (V : List α) : Prop :=
  ∃ T, List.Sublist T V ∧ T.length=n ∧ T.Pairwise (fun a b => R a b=c)

private theorem choose_clique {α : Type} (R : α → α → Bool) (k l : Nat) (V : List α)
    (large : 2^(k+l)≤V.length) : witness R true k V ∨ witness R false l V := by
  induction k generalizing l V with
  | zero => exact Or.inl ⟨[],List.nil_sublist _,rfl,List.Pairwise.nil⟩
  | succ k ih =>
    induction l generalizing V with
    | zero => exact Or.inr ⟨[],List.nil_sublist _,rfl,List.Pairwise.nil⟩
    | succ l il =>
      cases V with
      | nil => simp at large
      | cons v V =>
        let A := V.filter (R v)
        let B := V.filter (fun w => !(R v w))
        have hab : A.length+B.length=V.length := split_count (R v) V
        have eq : k+1+(l+1)=(k+(l+1))+1 := by omega
        rw [eq,Nat.pow_succ] at large
        by_cases ha : 2^(k+(l+1))≤A.length
        · obtain ⟨T,hT,len,cl⟩|⟨T,hT,len,cl⟩ := ih (l+1) A ha
          · apply Or.inl
            refine ⟨v::T,List.Sublist.cons_cons v (hT.trans List.filter_sublist),by simp [len],?_⟩
            exact List.pairwise_cons.mpr ⟨fun x hx => (List.mem_filter.mp (hT.subset hx)).2,cl⟩
          · exact Or.inr ⟨T,List.Sublist.cons v (hT.trans List.filter_sublist),len,cl⟩
        · have hb : 2^((k+1)+l)≤B.length := by
            rw [show k+1+l=k+(l+1) by omega]
            simp only [List.length_cons] at large
            omega
          obtain ⟨T,hT,len,cl⟩|⟨T,hT,len,cl⟩ := il B hb
          · exact Or.inl ⟨T,List.Sublist.cons v (hT.trans List.filter_sublist),len,cl⟩
          · apply Or.inr
            refine ⟨v::T,List.Sublist.cons_cons v (hT.trans List.filter_sublist),by simp [len],?_⟩
            apply List.pairwise_cons.mpr
            refine ⟨fun x hx => ?_,cl⟩
            have hfalse := (List.mem_filter.mp (hT.subset hx)).2
            simpa using hfalse

/-- On the actual list-one Paley words of length n, every assignment of two colors
to unordered pairs forces a same-color set of n+11 floor((n−1)/266) distinct words.
The forward-list statement even permits an asymmetric assignment. -/
theorem unavoidable (n : Nat) (R : List Nat → List Nat → Bool) :
    ∃ c : Bool, ∃ T : List (List Nat), List.Sublist T (actualCode n) ∧ T.Nodup ∧
      T.length=n+11*((n-1)/266) ∧ T.Pairwise (fun a b => R a b=c) := by
  let k := n+11*((n-1)/266)
  have h : 2^(k+k) ≤ (actualCode n).length := by
    have eq : 2^(k+k)=4^k := by rw [show k+k=2*k by omega,Nat.pow_mul]
    rw [eq]
    exact exponential_threshold n
  rcases choose_clique R k k (actualCode n) h with ⟨T,sub,len,same⟩|⟨T,sub,len,same⟩
  · exact ⟨true,T,sub,sub.nodup (actual_separation n).1,len,same⟩
  · exact ⟨false,T,sub,sub.nodup (actual_separation n).1,len,same⟩

end Erdos77PaleyForcedClique
#print axioms Erdos77PaleyForcedClique.unavoidable
