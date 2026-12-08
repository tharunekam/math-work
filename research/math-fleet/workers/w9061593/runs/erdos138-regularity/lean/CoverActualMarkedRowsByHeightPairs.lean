import OriginalHeightPairCover

open Finset Classical
open scoped BigOperators

namespace E138Regularity.PhysicalProbeSampling

/-- On an arbitrary original marked subset of a rectangle, a bounded
list of actual distinct height pairs covers all but the thin rows and a
specified remaining number of sites. Both anchor sites are original
marks of the same horizontal row as the site they certify. -/
theorem cover_actual_marked_rows_by_supported_height_pairs {X H : Type*} [Fintype X] [Fintype H] [Nonempty H]
    (S : Finset (X × H)) (h T u : ℕ) (up : 0<u)
    (budget : Fintype.card H*Fintype.card H*u≤h*(h-1)*T) :
    ∃ (pairs : List (H × H)) (R : Finset (X × H)), R ⊆ S ∧
      R.card<Fintype.card X*(h-1)+T ∧ pairs.length*u≤S.card ∧
      (∀ a ∈ pairs, a.1≠a.2 ∧ u≤(S.filter (fun w => (w.1,a.1) ∈ S ∧ (w.1,a.2) ∈ S)).card ∧
        u≤(univ.filter (fun x : X => (x,a.1) ∈ S ∧ (x,a.2) ∈ S)).card*Fintype.card H) ∧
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
  obtain ⟨pairs,E,eSub,small,count,floors,all⟩ := OMA.OriginalChartCover.cover_by_sized_true_height_pairs
    kept (fun w => row w.1) up (fun _ hw => (mem_filter.mp hw).2) budget
  let R := dropped ∪ E
  have kSub : kept ⊆ S := filter_subset _ _
  have rSub : R ⊆ S := union_subset sdiff_subset (eSub.trans kSub)
  refine ⟨pairs,R,rSub,(card_union_le _ _).trans_lt (Nat.add_lt_add_of_le_of_lt thin small),
    count.trans (card_le_card kSub),?_,?_⟩
  · intro a ha
    let sites := kept.filter (fun w => a.1 ∈ row w.1 ∧ a.2 ∈ row w.1 ∧ a.1≠a.2)
    let xs := univ.filter (fun x : X => (x,a.1) ∈ S ∧ (x,a.2) ∈ S)
    have enough : u≤sites.card := floors a ha
    obtain ⟨w,hw⟩ := card_pos.mp (up.trans_le enough)
    have both := (mem_filter.mp hw).2
    have inside : sites ⊆ xs.product (univ : Finset H) := by
      intro z hz
      obtain ⟨h₁,h₂,_⟩ := (mem_filter.mp hz).2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h₁).2,(mem_filter.mp h₂).2⟩,mem_univ _⟩
    have contained : sites ⊆ S.filter (fun w => (w.1,a.1) ∈ S ∧ (w.1,a.2) ∈ S) := by
      intro w hw
      obtain ⟨h₁,h₂,_⟩ := (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨kSub (mem_filter.mp hw).1,(mem_filter.mp h₁).2,(mem_filter.mp h₂).2⟩
    refine ⟨both.2.2,enough.trans (card_le_card contained),enough.trans ?_⟩
    simpa only [card_product,card_univ] using card_le_card inside
  intro w hw
  by_cases retained : w ∈ kept
  · rcases all w retained with miss|⟨a,ha,h1,h2,ne⟩
    · exact Or.inl (mem_union_right _ miss)
    · exact Or.inr ⟨a,ha,(mem_filter.mp h1).2,(mem_filter.mp h2).2,ne⟩
  · exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨hw,retained⟩))

theorem cover_actual_marked_rows_by_sized_height_pairs {X H : Type*} [Fintype X] [Fintype H] [Nonempty H]
    (S : Finset (X × H)) (h T u : ℕ) (up : 0<u)
    (budget : Fintype.card H*Fintype.card H*u≤h*(h-1)*T) :
    ∃ (pairs : List (H × H)) (R : Finset (X × H)), R ⊆ S ∧
      R.card<Fintype.card X*(h-1)+T ∧ pairs.length*u≤S.card ∧
      (∀ a ∈ pairs, a.1≠a.2 ∧ u≤(univ.filter (fun x : X => (x,a.1) ∈ S ∧ (x,a.2) ∈ S)).card*Fintype.card H) ∧
      ∀ w ∈ S, w ∈ R ∨ ∃ a ∈ pairs, (w.1,a.1) ∈ S ∧ (w.1,a.2) ∈ S ∧ a.1≠a.2 := by
  obtain ⟨pairs,R,sub,small,count,floors,cover⟩ :=
    cover_actual_marked_rows_by_supported_height_pairs S h T u up budget
  exact ⟨pairs,R,sub,small,count,fun a ha => ⟨(floors a ha).1,(floors a ha).2.2⟩,cover⟩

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

  obtain ⟨pairs,R,sub,small,count,_,all⟩ := cover_actual_marked_rows_by_sized_height_pairs S h T u up budget
  exact ⟨pairs,R,sub,small,count,all⟩

end E138Regularity.PhysicalProbeSampling
