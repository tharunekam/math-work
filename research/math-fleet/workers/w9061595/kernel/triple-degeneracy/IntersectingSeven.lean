import DenseObstruction
namespace E19Density
open Finset

/-- Any pairwise-intersecting linear family of triples on eleven points has at most seven blocks. -/
theorem intersecting_at_most_seven (T : Family) (lin : Linear T)
    (trip : ∀ e ∈ T, e.card = 3)
    (meet : ∀ e ∈ T, ∀ g ∈ T, e ≠ g → (e ∩ g).Nonempty) : T.card ≤ 7 := by
  classical
  by_cases common : ∃ v : Point, ∀ e ∈ T, v ∈ e
  · obtain ⟨v,hv⟩ := common
    have dis : Set.PairwiseDisjoint (↑T : Set Block) (fun e => e.erase v) := by
      intro e he g hg ne
      exact Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_erase.mp hx).1
        (Finset.card_le_one.mp (lin e he g hg ne) _ (Finset.mem_inter.mpr
          ⟨(Finset.mem_erase.mp hx).2,(Finset.mem_erase.mp hy).2⟩) _ (Finset.mem_inter.mpr ⟨hv e he,hv g hg⟩))
    have mass : (T.biUnion (fun e => e.erase v)).card = T.card * 2 := by
      calc
        _ = ∑ e ∈ T,(e.erase v).card := Finset.card_biUnion dis
        _ = ∑ _e ∈ T,(2:Nat) := by
          apply Finset.sum_congr rfl
          intro e he
          rw [Finset.card_erase_of_mem (hv e he),trip e he]
        _ = _ := by simp
    have sub : T.biUnion (fun e => e.erase v) ⊆ univ.erase v := by
      intro x hx
      obtain ⟨e,_,hx'⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx').1,Finset.mem_univ _⟩
    have h := Finset.card_le_card sub
    have sum := show ((univ : Finset Point).erase v).card = 10 by simp
    omega
  have low (v : Point) : (atPoint T v).card ≤ 3 := by
    obtain ⟨e,he,miss⟩ : ∃ e ∈ T, v ∉ e := by
      by_contra! all
      exact common ⟨v,all⟩
    have hit (g : Block) (hg : g ∈ atPoint T v) : ∃ w, w ∈ e ∧ w ∈ g := by
      obtain ⟨gt,vg⟩ := Finset.mem_filter.mp hg
      have ne : e ≠ g := fun eq => miss (eq ▸ vg)
      obtain ⟨w,hw⟩ := meet e he g gt ne
      exact ⟨w,Finset.mem_inter.mp hw⟩
    let f (g : Block) : Point := if h : g ∈ atPoint T v then (hit g h).choose else v
    have spec (g : Block) (hg : g ∈ atPoint T v) : f g ∈ e ∧ f g ∈ g := by
      simpa only [f,dif_pos hg] using (hit g hg).choose_spec
    have card := Finset.card_le_card_of_injOn (s := atPoint T v) (t := e) f
      (fun g hg => (spec g hg).1) (by
        intro g hg b hb eq
        by_contra ne
        obtain ⟨gt,vg⟩ := Finset.mem_filter.mp (show g ∈ atPoint T v from hg)
        obtain ⟨bt,vb⟩ := Finset.mem_filter.mp (show b ∈ atPoint T v from hb)
        have shared : f g ∈ g ∩ b := Finset.mem_inter.mpr ⟨(spec g hg).2,eq ▸ (spec b hb).2⟩
        have same := Finset.card_le_one.mp (lin g gt b bt ne) (f g) shared v (Finset.mem_inter.mpr ⟨vg,vb⟩)
        exact miss (same ▸ (spec g hg).1))
    have h := trip e he
    omega
  by_cases nz : T.Nonempty
  · obtain ⟨e,he⟩ := nz
    have adj : E19Critical.degree T e = T.card - 1 := by
      change ((T.erase e).filter (fun g => (e ∩ g).Nonempty)).card = _
      have eq : (T.erase e).filter (fun g => (e ∩ g).Nonempty) = T.erase e := by
        ext g
        simp only [Finset.mem_filter]
        exact ⟨And.left,fun hg => ⟨hg,meet e he g (Finset.mem_erase.mp hg).2 (Finset.mem_erase.mp hg).1.symm⟩⟩
      rw [eq,Finset.card_erase_of_mem he]
    have high := neighbor_bound T he
    have bound : (∑ v ∈ e,((atPoint T v).card-1)) ≤ 6 := by
      calc
        _ ≤ ∑ _v ∈ e,(2:Nat) := Finset.sum_le_sum (fun v _ => by have m := low v; omega)
        _ = _ := by simp [trip e he]
    omega
  · have empty := Finset.not_nonempty_iff_eq_empty.mp nz
    simp [empty]

#print axioms intersecting_at_most_seven
end E19Density
