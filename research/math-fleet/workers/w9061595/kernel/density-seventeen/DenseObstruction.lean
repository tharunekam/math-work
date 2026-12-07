import Incidence
import CriticalKernel

namespace E19Density
open Finset

private theorem parts_at (L : Family) (rank : ∀ a ∈ L, a.card = 2 ∨ a.card = 3)
    (v : Point) : (atPoint L v).card =
    (atPoint (layer L 2) v).card + (atPoint (layer L 3) v).card := by
  classical
  have split : atPoint L v = atPoint (layer L 2) v ∪ atPoint (layer L 3) v := by
    ext a
    simp only [atPoint,layer,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨ha,hv⟩
      rcases rank a ha with h | h
      · exact Or.inl ⟨⟨ha,h⟩,hv⟩
      · exact Or.inr ⟨⟨ha,h⟩,hv⟩
    · tauto
  have sep : Disjoint (atPoint (layer L 2) v) (atPoint (layer L 3) v) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have two := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have three := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    omega
  rw [split, Finset.card_union_of_disjoint sep]

private theorem point_mono {F G : Family} (h : F ⊆ G) (v : Point) :
    (atPoint F v).card ≤ (atPoint G v).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- Count an adjacent block at a shared vertex, then omit the distinguished block. -/
theorem neighbor_bound (F : Family) {e : Block} (he : e ∈ F) :
    E19Critical.degree F e ≤ ∑ v ∈ e, ((atPoint F v).card - 1) := by
  classical
  let others := (F.erase e).filter (fun b => (e ∩ b).Nonempty)
  have sub : others ⊆ e.biUnion (fun v => (atPoint F v).erase e) := by
    intro b hb
    obtain ⟨hbF,v,hv⟩ := Finset.mem_filter.mp hb
    obtain ⟨hvE,hvB⟩ := Finset.mem_inter.mp hv
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hbF
    exact Finset.mem_biUnion.mpr ⟨v,hvE,Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr ⟨mem,hvB⟩⟩⟩
  calc
    E19Critical.degree F e = others.card := rfl
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ ∑ v ∈ e, ((atPoint F v).erase e).card := Finset.card_biUnion_le
    _ = _ := Finset.sum_congr rfl fun v hv =>
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he,hv⟩)

theorem obstruction (L S : Family) (lin : Linear L) (cover : Covers L)
    (rank : ∀ e ∈ L, e.card = 2 ∨ e.card = 3) (sub : S ⊆ L)
    (contains : ∀ e ∈ L, e.card = 3 → e ∈ S)
    (minimum : ∀ e ∈ S, 11 ≤ E19Critical.degree S e)
    (ends : ∀ e ∈ layer L 2, ∀ v ∈ e, (atPoint (layer L 2) v).card = 2)
    (a b : Point) (different : a ≠ b)
    (ha : (atPoint (layer L 2) a).card = 2) (hb : (atPoint (layer L 2) b).card = 2)
    (diagonal : ({a,b} : Block) ∉ layer L 2) : False := by
  classical
  have limits (v : Point) : (atPoint (layer L 3) v).card ≤ 5 := by
    have m := local_balance L lin cover rank v
    omega
  have atEnd (v : Point) (two : (atPoint (layer L 2) v).card = 2) :
      (atPoint L v).card = 6 ∧ (atPoint (layer L 3) v).card = 4 := by
    have m := local_balance L lin cover rank v
    have g := parts_at L rank v
    omega
  have tripleOnly : S ⊆ layer L 3 := by
    intro e he
    obtain h | h := rank e (sub he)
    · have pair : e ∈ layer L 2 := Finset.mem_filter.mpr ⟨sub he,h⟩
      have bound := neighbor_bound S he
      have upper : (∑ v ∈ e, ((atPoint S v).card - 1)) ≤ ∑ _v ∈ e, (5:Nat) := by
        apply Finset.sum_le_sum
        intro v hv
        have small := point_mono sub v
        have size := (atEnd v (ends e pair v hv)).1
        omega
      have low := minimum e he
      simp [h] at upper
      omega
    · exact Finset.mem_filter.mpr ⟨sub he,h⟩
  obtain ⟨e,mem,av,bv⟩ := cover a b different
  have large : e.card = 3 := by
    obtain h | h := rank e mem
    · have hsub : ({a,b} : Block) ⊆ e := Finset.insert_subset av (Finset.singleton_subset_iff.mpr bv)
      have same : ({a,b} : Block) = e :=
        Finset.eq_of_subset_of_card_le hsub (by simp [different,h])
      apply False.elim
      apply diagonal
      rw [same]
      exact Finset.mem_filter.mpr ⟨mem,h⟩
    · exact h
  have he := contains e mem large
  have bound := neighbor_bound S he
  have small (v : Point) : (atPoint S v).card ≤ 5 := (point_mono tripleOnly v).trans (limits v)
  have atA := point_mono tripleOnly a
  have atB := point_mono tripleOnly b
  have ta := (atEnd a ha).2
  have tb := (atEnd b hb).2
  have bv' : b ∈ e.erase a := Finset.mem_erase.mpr ⟨different.symm,bv⟩
  have number : ((e.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem bv',Finset.card_erase_of_mem av,large]
  have last : (∑ v ∈ (e.erase a).erase b, ((atPoint S v).card - 1)) ≤ 4 := by
    calc
      _ ≤ ∑ _v ∈ (e.erase a).erase b, (4:Nat) :=
        Finset.sum_le_sum (fun v _ => by have h := small v; omega)
      _ = _ := by simp [number]
  have rest := Finset.sum_erase_add (s := e.erase a) (fun v => (atPoint S v).card - 1) bv'
  have both := Finset.sum_erase_add (s := e) (fun v => (atPoint S v).card - 1) av
  have low := minimum e he
  omega

#print axioms obstruction
end E19Density
