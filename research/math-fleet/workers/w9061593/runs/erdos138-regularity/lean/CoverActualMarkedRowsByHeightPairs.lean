import OriginalHeightPairCover

open Finset Classical
open scoped BigOperators

namespace E138Regularity.PhysicalProbeSampling

/-- On an arbitrary original marked subset of a rectangle, a bounded
list of actual distinct height pairs covers all but the thin rows and a
specified remaining number of sites. Both anchor sites are original
marks of the same horizontal row as the site they certify. -/
theorem cover_actual_marked_rows_by_height_pairs {X H : Type*} [Fintype X] [Fintype H] [Nonempty H]
    (S : Finset (X × H)) (h T u : ℕ) (up : 0<u)
    (budget : Fintype.card H*Fintype.card H*u≤h*(h-1)*T) :
    ∃ (pairs : List (H × H)) (R : Finset (X × H)), R ⊆ S ∧
      R.card<Fintype.card X*(h-1)+T ∧ pairs.length*u≤S.card ∧
      ∀ w ∈ S, w ∈ R ∨ ∃ a ∈ pairs, (w.1,a.1) ∈ S ∧ (w.1,a.2) ∈ S ∧ a.1≠a.2 := by
  classical
  let row (x : X) := univ.filter (fun y : H => (x,y) ∈ S)
  let kept := S.filter (fun w => h≤(row w.1).card)
  let dropped := S \ kept
  let cut (x : X) : Finset (X × H) :=
    if (row x).card<h then ({x} : Finset X).product (row x) else ∅
  have bounded (x : X) : (cut x).card≤h-1 := by
    by_cases small : (row x).card<h
    · simpa [cut,small] using (show (row x).card≤h-1 by omega)
    · simp [cut,small]
  have sub : dropped ⊆ univ.biUnion cut := by
    rintro ⟨x,y⟩ hy
    obtain ⟨hit,missing⟩ := mem_sdiff.mp hy
    have short : (row x).card<h := by
      by_contra! many
      exact missing (mem_filter.mpr ⟨hit,many⟩)
    apply mem_biUnion.mpr
    refine ⟨x,mem_univ _,?_⟩
    dsimp only [cut]
    rw [if_pos short]
    exact mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
  have thin : dropped.card≤Fintype.card X*(h-1) := by
    calc
      _ ≤ ∑ x, (cut x).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _x : X, h-1 := sum_le_sum (fun x _ => bounded x)
      _ = _ := by simp
  obtain ⟨pairs,E,eSub,small,count,all⟩ := OMA.OriginalChartCover.cover_by_true_height_pairs
    kept (fun w => row w.1) up (fun _ hw => (mem_filter.mp hw).2) budget
  let R := dropped ∪ E
  have kSub : kept ⊆ S := filter_subset _ _
  have rSub : R ⊆ S := union_subset sdiff_subset (eSub.trans kSub)
  refine ⟨pairs,R,rSub,(card_union_le _ _).trans_lt (Nat.add_lt_add_of_le_of_lt thin small),
    count.trans (card_le_card kSub),?_⟩
  intro w hw
  by_cases retained : w ∈ kept
  · rcases all w retained with miss|⟨a,ha,h1,h2,ne⟩
    · exact Or.inl (mem_union_right _ miss)
    · exact Or.inr ⟨a,ha,(mem_filter.mp h1).2,(mem_filter.mp h2).2,ne⟩
  · exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨hw,retained⟩))

end E138Regularity.PhysicalProbeSampling
