import ObservedMatching

noncomputable section
open Set

namespace WastlundGhostRowCounts

variable {K L R C : Type*}

theorem oneNew [Fintype K] [Fintype L] (hcard : Fintype.card L = Fintype.card K + 1)
    (old : K ↪ R) (new : L ↪ R) (hn : range old ⊆ range new) :
    ∃! j, new j ∉ range old := by
  classical
  let A := Finset.univ.map old
  let B := Finset.univ.map new
  have hA (r : R) : r ∈ A ↔ r ∈ range old := by simp [A,Set.mem_range]
  have hB (r : R) : r ∈ B ↔ r ∈ range new := by simp [B,Set.mem_range]
  have hsub : A ⊆ B := fun r h => (hB r).mpr (hn ((hA r).mp h))
  have hc : (B \ A).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    simp [A,B,hcard]
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp hc
  have hym : y ∈ B \ A := by rw [hy]; simp
  obtain ⟨j,hj⟩ := (hB _).mp (Finset.mem_sdiff.mp hym).1
  refine ⟨j, ?_, ?_⟩
  · intro h
    exact (Finset.mem_sdiff.mp hym).2 ((hA _).mpr (hj ▸ h))
  · intro i hi
    have hmem : new i ∈ B \ A := Finset.mem_sdiff.mpr
      ⟨(hB _).mpr ⟨i,rfl⟩, fun h => hi ((hA _).mp h)⟩
    rw [hy,Finset.mem_singleton] at hmem
    exact new.injective (hmem.trans hj.symm)

theorem nestedTemplate [Fintype K] [Fintype L] (hcard : Fintype.card L = Fintype.card K + 1)
    (old : K ↪ R) (new : L ↪ R) (cols : L ↪ C) (hn : range old ⊆ range new) :
    ∃ s : WastlundObservedMatching.Template L R C (range old),
      WastlundObservedMatching.Rows s = new ∧ WastlundObservedMatching.Cols s = cols := by
  classical
  obtain ⟨j,hj,hu⟩ := oneNew hcard old new hn
  have hs (a : L) (ha : a ≠ j) : new a ∈ range old := by
    by_contra h
    exact ha (hu a h)
  exact ⟨⟨(new,cols,j),hj,hs⟩,rfl,rfl⟩

def splitUsed (old : K ↪ R ⊕ C) :
    K ≃ {r : R // Sum.inl r ∈ range old} ⊕ {c : C // Sum.inr c ∈ range old} := by
  classical
  let f (i : K) : {r : R // Sum.inl r ∈ range old} ⊕ {c : C // Sum.inr c ∈ range old} :=
    match h : old i with
    | Sum.inl r => .inl ⟨r,⟨i,h⟩⟩
    | Sum.inr c => .inr ⟨c,⟨i,h⟩⟩
  let g : ({r : R // Sum.inl r ∈ range old} ⊕ {c : C // Sum.inr c ∈ range old}) → R ⊕ C :=
    Sum.elim (fun r => Sum.inl r.val) (fun c => Sum.inr c.val)
  have gf (i : K) : g (f i) = old i := by
    cases h : old i <;> simp [f,g,h]
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    exact old.injective ((gf i).symm.trans ((congrArg g h).trans (gf j)))
  · rintro (⟨r,⟨i,hi⟩⟩ | ⟨c,⟨i,hi⟩⟩)
    · exact ⟨i,by simp [f,hi]⟩
    · exact ⟨i,by simp [f,hi]⟩

theorem outsideCount [Fintype K] [Fintype R] [Fintype C] (old : K ↪ R ⊕ C)
    (hfit : Fintype.card K ≤ Fintype.card R) :
    Nat.card {r : R // Sum.inl r ∉ range old} =
      Fintype.card R - Fintype.card K + Nat.card {c : C // Sum.inr c ∈ range old} := by
  classical
  have hc := Fintype.card_congr (splitUsed old)
  rw [Fintype.card_sum] at hc
  let U : Set R := {r | Sum.inl r ∈ range old}
  have hu := Fintype.card_compl_set U
  have hfitU : Fintype.card U ≤ Fintype.card R := Fintype.card_subtype_le _
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  change Fintype.card (↥Uᶜ) = _
  rw [hu]
  change Fintype.card K = Fintype.card U + Fintype.card {c : C // Sum.inr c ∈ range old} at hc
  omega

end WastlundGhostRowCounts
