import Mathlib

namespace FleetHelpers.MarkedFaceExtension
open Finset
variable {V : Type*} [DecidableEq V]

def admissible (F : Finset (Finset V)) (r k : ℕ) : Prop :=
  ∀ K : Finset V, K.card = k → ¬K.powersetCard r ⊆ F

def star (S D : Finset V) := D.image (fun v => insert v S)

theorem star_card (S D : Finset V) (apart : Disjoint S D) : (star S D).card = D.card := by
  classical
  apply Finset.card_image_of_injOn
  intro v hv w hw eq
  change insert v S = insert w S at eq
  have h : v ∈ insert w S := eq ▸ mem_insert_self v S
  exact (mem_insert.mp h).resolve_right (fun hs => Finset.disjoint_left.mp apart hs hv)

theorem split_card (F : Finset (Finset V)) (S D : Finset V)
    (nonempty : S.Nonempty) (apart : Disjoint S D) (old : ∀ T ∈ F, Disjoint T S) :
    (F ∪ star S D).card = F.card + D.card := by
  classical
  rw [←star_card S D apart]
  apply card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro T ht hstar
  obtain ⟨v, _, rfl⟩ := mem_image.mp hstar
  obtain ⟨z,hz⟩ := nonempty
  exact Finset.disjoint_left.mp (old _ ht) (mem_insert_of_mem hz) hz

theorem uniform (F : Finset (Finset V)) (S D : Finset V) (r : ℕ)
    (hu : ∀ T ∈ F, T.card = r) (face : S.card+1=r) (apart : Disjoint S D) :
    ∀ T ∈ F ∪ star S D, T.card = r := by
  classical
  intro T hT
  rcases mem_union.mp hT with h|h
  · exact hu T h
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    rw [card_insert_of_notMem (fun hs => Finset.disjoint_left.mp apart hs hv), face]

theorem extensions (F : Finset (Finset V)) (S D : Finset V)
    (nonempty : S.Nonempty) (old : ∀ T ∈ F, Disjoint T S) :
    (F ∪ star S D).filter (fun T => S ⊆ T) = star S D := by
  classical
  ext T
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨hf|hs,sub⟩
    · obtain ⟨v,hv⟩ := nonempty
      exact False.elim (Finset.disjoint_left.mp (old T hf) (sub hv) hv)
    · exact hs
  · intro h
    refine ⟨Or.inr h,?_⟩
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact subset_insert _ _

theorem safe (F : Finset (Finset V)) (S D : Finset V) (r k : ℕ)
    (rank : 3 ≤ r) (large : r < k) (face : S.card+1=r)
    (old : ∀ T ∈ F, Disjoint T S) (hf : admissible F r k) :
    admissible (F ∪ star S D) r k := by
  classical
  intro K hK full
  by_cases noMark : Disjoint K S
  · apply hf K hK
    intro T hT
    rcases mem_union.mp (full hT) with hit|hit
    · exact hit
    · obtain ⟨v, _, eq⟩ := mem_image.mp hit
      obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<S.card by omega)
      have hzT : z ∈ T := eq ▸ mem_insert_of_mem hz
      exact False.elim (Finset.disjoint_left.mp noMark ((mem_powersetCard.mp hT).1 hzT) hz)
  · obtain ⟨z,hzK,hzS⟩ := Finset.not_disjoint_iff.mp noMark
    have cuts := Finset.card_sdiff_add_card_inter K S
    have inter : (K ∩ S).card ≤ S.card := card_le_card inter_subset_right
    have many : 1 < (K \ S).card := by omega
    obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp many
    let A : Finset V := {z,u,v}
    have aK : A ⊆ K := by
      intro w hw
      simp only [A,mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl <;> first | exact hzK | exact (mem_sdiff.mp hu).1 | exact (mem_sdiff.mp hv).1
    have aSize : A.card ≤ r := by
      have h1 := Finset.card_insert_le z ({u,v} : Finset V)
      have h2 := Finset.card_insert_le u ({v} : Finset V)
      dsimp [A]
      simp only [card_singleton] at h2
      omega
    obtain ⟨T,aT,tK,tSz⟩ := Finset.exists_subsuperset_card_eq aK aSize (show r ≤ K.card by omega)
    have hzT : z ∈ T := aT (by simp [A])
    have huT : u ∈ T := aT (by simp [A])
    have hvT : v ∈ T := aT (by simp [A])
    rcases mem_union.mp (full (mem_powersetCard.mpr ⟨tK,tSz⟩)) with hit|hit
    · exact Finset.disjoint_left.mp (old T hit) hzT hzS
    · obtain ⟨w,_,rfl⟩ := mem_image.mp hit
      have huW := (mem_insert.mp huT).resolve_right (mem_sdiff.mp hu).2
      have hvW := (mem_insert.mp hvT).resolve_right (mem_sdiff.mp hv).2
      exact ne (huW.trans hvW.symm)

end FleetHelpers.MarkedFaceExtension
