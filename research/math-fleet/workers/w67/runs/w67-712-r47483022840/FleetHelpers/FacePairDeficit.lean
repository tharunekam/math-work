import Mathlib

namespace FleetHelpers.FacePairDeficit
open Finset
variable {V : Type*} [DecidableEq V]

/-- No (r+1)-set has all its r-subsets in the family. -/
def cliqueFree (F : Finset (Finset V)) (r : ℕ) : Prop :=
  ∀ K : Finset V, K.card = r+1 → ¬ K.powersetCard r ⊆ F

/-- The edge missing from S ∪ P must contain both outside points when
the two extensions of S corresponding to P are present. -/
theorem pairWitness (F : Finset (Finset V)) (S P : Finset V) (r : ℕ)
    (hS : S.card + 1 = r) (hP : P.card = 2) (apart : Disjoint S P)
    (filled : ∀ v ∈ P, insert v S ∈ F) (safe : cliqueFree F r) :
    ∃ T, T ⊆ S ∪ P ∧ T.card = r ∧ T ∉ F ∧ T \ S = P := by
  classical
  have hK : (S ∪ P).card = r+1 := by
    rw [card_union_of_disjoint apart, hP]
    omega
  obtain ⟨T, ht, hm⟩ := Finset.not_subset.mp (safe (S ∪ P) hK)
  obtain ⟨inc, size⟩ := Finset.mem_powersetCard.mp ht
  refine ⟨T, inc, size, hm, ?_⟩
  apply Finset.Subset.antisymm
  · intro x hx
    exact (Finset.mem_union.mp (inc (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
  · intro x hx
    have notS : x ∉ S := fun hs => Finset.disjoint_left.mp apart hs hx
    refine mem_sdiff.mpr ⟨?_, notS⟩
    by_contra miss
    have er : T ⊆ (S ∪ P).erase x := by
      intro y hy
      exact mem_erase.mpr ⟨fun eq => miss (eq ▸ hy), inc hy⟩
    have xin : x ∈ S ∪ P := mem_union_right _ hx
    have eq : T = (S ∪ P).erase x := by
      apply Finset.eq_of_subset_of_card_le er
      rw [card_erase_of_mem xin, hK, size]
      omega
    have one : (P.erase x).card = 1 := by rw [card_erase_of_mem hx, hP]
    obtain ⟨y, ey⟩ := Finset.card_eq_one.mp one
    have hy : y ∈ P := by
      have h : y ∈ P.erase x := by simp [ey]
      exact (mem_erase.mp h).2
    have parts : (S ∪ P).erase x = insert y S := by
      have ee : (S ∪ P).erase x = S ∪ P.erase x := by
        ext z
        simp only [mem_erase,mem_union]
        constructor
        · rintro ⟨hne,hs|hp⟩
          · exact Or.inl hs
          · exact Or.inr ⟨hne,hp⟩
        · rintro (hs|⟨hne,hp⟩)
          · exact ⟨fun e => notS (e ▸ hs), Or.inl hs⟩
          · exact ⟨hne,Or.inr hp⟩
      rw [ee,ey]
      ext z
      simp [or_comm]
    apply hm
    rw [eq, parts]
    exact filled y hy

/-- Distinct pairs of neighbours force distinct missing edges of size r. -/
theorem missingPairCount (F : Finset (Finset V)) (S D : Finset V) (r : ℕ)
    (hS : S.card+1 = r) (apart : Disjoint S D)
    (filled : ∀ v ∈ D, insert v S ∈ F) (safe : cliqueFree F r) :
    D.card.choose 2 ≤ (((S ∪ D).powersetCard r \ F).filter (fun T => (T \ S).card = 2)).card := by
  classical
  let M := ((S ∪ D).powersetCard r \ F).filter (fun T => (T \ S).card = 2)
  have cover : D.powersetCard 2 ⊆ M.image (fun T => T \ S) := by
    intro P hP
    obtain ⟨pd, pc⟩ := mem_powersetCard.mp hP
    obtain ⟨T,inc,sz,miss,diff⟩ := pairWitness F S P r hS pc (apart.mono_right pd)
      (fun v hv => filled v (pd hv)) safe
    have keep : S ∪ P ⊆ S ∪ D := by
      intro v hv
      exact (mem_union.mp hv).elim (mem_union_left D) (fun hp => mem_union_right S (pd hp))
    apply mem_image.mpr
    refine ⟨T, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨inc.trans keep,sz⟩,miss⟩, ?_⟩,diff⟩
    rw [diff,pc]
  change D.card.choose 2 ≤ M.card
  rw [← Finset.card_powersetCard]
  exact (card_le_card cover).trans Finset.card_image_le

end FleetHelpers.FacePairDeficit
