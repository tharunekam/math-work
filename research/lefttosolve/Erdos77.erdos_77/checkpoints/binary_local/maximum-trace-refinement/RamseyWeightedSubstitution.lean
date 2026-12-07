import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos77Substitution

open SimpleGraph Finset

variable {I : Type*} {V : I → Type*} [DecidableEq I]

/-- Replace each vertex of T by its own graph, of its own vertex type. -/
def substitute (T : SimpleGraph I) (B : ∀ i,SimpleGraph (V i)) : SimpleGraph (Sigma V) where
  Adj u v := if h : u.1=v.1 then (B v.1).Adj (cast (congrArg V h) u.2) v.2
    else T.Adj u.1 v.1
  symm.symm := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    by_cases ij : i=j
    · subst j
      simpa using ((B i).adj_symm : (B i).Adj x y → (B i).Adj y x)
    · simpa [ij,Ne.symm ij] using (T.adj_symm : T.Adj i j → T.Adj j i)
  loopless.irrefl := by
    rintro ⟨i,x⟩
    simp

theorem same_block (T : SimpleGraph I) (B : ∀ i,SimpleGraph (V i))
    (i : I) (x y : V i) :
    (substitute T B).Adj ⟨i,x⟩ ⟨i,y⟩ ↔ (B i).Adj x y := by simp [substitute]

theorem distinct_blocks (T : SimpleGraph I) (B : ∀ i,SimpleGraph (V i))
    {i j : I} (ij : i≠j) (x : V i) (y : V j) :
    (substitute T B).Adj ⟨i,x⟩ ⟨j,y⟩ ↔ T.Adj i j := by simp [substitute,ij]

theorem complement_substitute (T : SimpleGraph I) (B : ∀ i,SimpleGraph (V i)) :
    (substitute T B)ᶜ=substitute Tᶜ (fun i => (B i)ᶜ) := by
  ext u v
  obtain ⟨i,x⟩ := u
  obtain ⟨j,y⟩ := v
  by_cases ij : i=j
  · subst j
    rw [SimpleGraph.compl_adj,same_block,same_block,SimpleGraph.compl_adj]
    simp
  · have neq : (Sigma.mk i x : Sigma V)≠Sigma.mk j y :=
      fun e => ij (congrArg Sigma.fst e)
    simp only [SimpleGraph.compl_adj,distinct_blocks T B ij,
      distinct_blocks Tᶜ (fun i => (B i)ᶜ) ij,neq,ij,true_and]

section Counting

variable [Fintype I] [∀ i,Fintype (V i)]

private noncomputable def fiber (C : Finset (Sigma V)) (i : I) : Finset (V i) :=
  by classical exact Finset.univ.filter (fun x => Sigma.mk i x ∈ C)

private theorem sum_fiber_cards (C : Finset (Sigma V)) :
    (∑ i,(fiber C i).card)=C.card := by
  classical
  calc
    _ = ∑ i, ∑ x : V i, if Sigma.mk i x∈C then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      simp [fiber]
    _ = ∑ z : Sigma V, if z∈C then (1:ℕ) else 0 := (Fintype.sum_sigma _).symm
    _ = C.card := by rw [← Finset.sum_filter]; simp

/-- Project a monochromatic clique onto the template and count each
of its induced monochromatic block fibers exactly once. -/
theorem clique_card_le_weight_cap (T : SimpleGraph I) (B : ∀ i,SimpleGraph (V i))
    (k : I → ℕ) (K : ℕ)
    (block : ∀ i (s : Finset (V i)), (B i).IsClique (s : Set (V i)) → s.card≤k i)
    (outer : ∀ s : Finset I,T.IsClique (s : Set I) → (∑ i∈s,k i)≤K)
    (C : Finset (Sigma V)) (clique : (substitute T B).IsClique (C : Set (Sigma V))) :
    C.card≤K := by
  classical
  let D := C.image Sigma.fst
  have projected : T.IsClique (D : Set I) := by
    intro i hi j hj ij
    obtain ⟨⟨i',x⟩,hx,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨⟨j',y⟩,hy,rfl⟩ := Finset.mem_image.mp hj
    exact (distinct_blocks T B ij x y).mp
      (clique hx hy (fun eq => ij (congrArg Sigma.fst eq)))
  have inside (i : I) : (B i).IsClique ((fiber C i) : Set (V i)) := by
    intro x hx y hy xy
    have first := (Finset.mem_filter.mp hx).2
    have second := (Finset.mem_filter.mp hy).2
    exact (same_block T B i x y).mp (clique first second (by simpa using xy))
  have vanished (i : I) (absent : i∉D) : (fiber C i).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact absent (Finset.mem_image_of_mem Sigma.fst (Finset.mem_filter.mp hx).2)
  have restrict : (∑ i∈D,(fiber C i).card)=∑ i,(fiber C i).card :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => vanished i hi)
  calc
    C.card = ∑ i∈D,(fiber C i).card := (restrict.trans (sum_fiber_cards C)).symm
    _ ≤ ∑ i∈D,k i := Finset.sum_le_sum (fun i _ => block i _ (inside i))
    _ ≤ K := outer D projected

end Counting
end Erdos77Substitution

#print axioms Erdos77Substitution.same_block
#print axioms Erdos77Substitution.distinct_blocks
#print axioms Erdos77Substitution.complement_substitute
#print axioms Erdos77Substitution.clique_card_le_weight_cap
