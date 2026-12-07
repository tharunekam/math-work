import LedgerSemantics53
import BoxMin53

open Finset AdditiveCombinatorics

namespace Erdos28.Sparse53.Cert53

set_option maxRecDepth 10000

theorem no_size53 (T : Finset ℕ) (h : Hyp T) : False := by
  refine no_53_of_gap ?_ T h
  change -(10^26 : ℤ)*2809 < finalState.rhs+finalState.coeff.boxMin lo hi
  rw [actual_rhs,actual_box]
  norm_num

/-- Every subset of [0,328] that covers this interval and has ordered cap seven
at every possible sum has at most 52 elements. -/
theorem cap7_card_le_52 (T : Finset ℕ) (bounded : ∀ a ∈ T, a≤328)
    (cover : ∀ s≤328, 0<sumRep (T : Set ℕ) s)
    (cap : ∀ s≤656, sumRep (T : Set ℕ) s≤7) : T.card≤52 := by
  classical
  have repr (s : ℕ) (hs : s≤328) : ∃ a∈T, ∃ b∈T, a+b=s := by
    have pos := cover s hs
    rw [FinsetCollision.sumRep_pair_card] at pos
    obtain ⟨⟨a,b⟩,hp⟩ := Finset.card_pos.mp pos
    obtain ⟨hab,he⟩ := Finset.mem_filter.mp hp
    exact ⟨a,(Finset.mem_product.mp hab).1,b,(Finset.mem_product.mp hab).2,he⟩
  obtain ⟨a,ha,b,_,hab⟩ := repr 0 (by decide)
  have az : a=0 := by omega
  have h0 : 0∈T := az ▸ ha
  obtain ⟨c,hc,d,hd,hcd⟩ := repr 1 (by decide)
  have ends : c=1 ∨ d=1 := by omega
  have h1 : 1∈T := ends.elim (fun e => e ▸ hc) (fun e => e ▸ hd)
  by_contra! large
  by_cases at53 : T.card=53
  · exact no_size53 T ⟨bounded,h0,h1,at53,cover,cap⟩
  · refine FiniteFive.contradiction_of_accounts FiveRows.feature FiveRows.pair_bound T bounded
      (by omega) ?_ cap
    intro s hs
    obtain ⟨r,positive,even,leftEdge,rightEdge⟩ :=
      FinsetCollision.allowed_count T bounded cover cap s hs
    obtain ⟨zero,one,two⟩ := FinsetCollision.initial_counts T h0 h1
    unfold FiveRows.allowed
    apply decide_eq_true
    refine ⟨r,?_,?_,leftEdge,rightEdge,?_,?_,?_⟩
    · by_cases q : s≤328
      · exact Or.inr (positive q)
      · exact Or.inl (by omega)
    · by_cases q : s%2=0
      · exact Or.inl q
      · exact Or.inr (even (by omega))
    · by_cases q : s=0
      · exact Or.inr (by simpa only [q] using zero)
      · exact Or.inl q
    · by_cases q : s=1
      · exact Or.inr (by simpa only [q] using one)
      · exact Or.inl q
    · by_cases q : s=2
      · exact Or.inr (by simpa only [q] using two)
      · exact Or.inl q

end Erdos28.Sparse53.Cert53

#print axioms Erdos28.Sparse53.Cert53.cap7_card_le_52
