import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace E19SpokeNormalization

abbrev Point := Fin 13
abbrev Family := Finset (Finset Point)

def spoke (i : Fin 12) : Finset Point := {i.castSucc, 12}

theorem different (i : Fin 12) : i.castSucc ≠ (12 : Point) := by
  intro equal
  have values := congrArg Fin.val equal
  change i.val = 12 at values
  exact (Nat.ne_of_lt i.isLt) values

theorem present (L : Family)
    (covers : ∀ x : Point, x ≠ 12 → ∃ A ∈ L, x ∈ A ∧ (12 : Point) ∈ A)
    (small : ∀ A ∈ L, (12 : Point) ∈ A → A.card ≤ 2) (i : Fin 12) : spoke i ∈ L := by
  classical
  obtain ⟨A,ha,hi,hh⟩ := covers i.castSucc (different i)
  have subset : spoke i ⊆ A := by
    intro x hx
    simp only [spoke, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hh
  have size : (spoke i).card = 2 := by simp [spoke, different i]
  have equal : spoke i = A := Finset.eq_of_subset_of_card_le subset (by rw [size]; exact small A ha hh)
  rw [equal]
  exact ha

theorem spoke_injective : Function.Injective spoke := by
  intro i j equal
  have member : i.castSucc ∈ spoke j := by
    rw [← equal]
    simp [spoke]
  rcases (Finset.mem_insert.mp member) with same | last
  · exact Fin.ext (congrArg Fin.val same)
  · exact False.elim (different i (Finset.mem_singleton.mp last))

/-- Each admissible coloring with twelve colors has one and only one relabeling
that gives every line through point 12 its other endpoint as its color. -/
theorem unique_relabel (L : Family) (available : ∀ i, spoke i ∈ L) (color : L → Fin 12)
    (proper : ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → color A ≠ color B) :
    ∃! e : Equiv.Perm (Fin 12), ∀ i : Fin 12, e (color ⟨spoke i,available i⟩) = i := by
  classical
  let f (i : Fin 12) := color ⟨spoke i,available i⟩
  have injective : Function.Injective f := by
    intro i j equal
    by_contra diff
    have ne : (⟨spoke i,available i⟩ : L) ≠ ⟨spoke j,available j⟩ :=
      fun h => diff (spoke_injective (congrArg Subtype.val h))
    have common : (spoke i ∩ spoke j).Nonempty :=
      ⟨12,Finset.mem_inter.mpr ⟨by simp [spoke],by simp [spoke]⟩⟩
    exact proper _ _ ne common equal
  let e : Equiv.Perm (Fin 12) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp injective)
  refine ⟨e.symm, fun i => e.symm_apply_apply i, ?_⟩
  intro other h
  apply Equiv.ext
  intro y
  obtain ⟨i,rfl⟩ := e.surjective y
  exact (h i).trans (e.symm_apply_apply i).symm

/-- In normal form the label of a non-spoke block is a point absent from it. -/
theorem label_absent (L : Family) (available : ∀ i, spoke i ∈ L) (color : L → Fin 12)
    (proper : ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → color A ≠ color B)
    (normalized : ∀ i : Fin 12, color ⟨spoke i,available i⟩ = i) (A : L)
    (other : A.val ≠ spoke (color A)) : (color A).castSucc ∉ A.val := by
  intro member
  let B : L := ⟨spoke (color A),available (color A)⟩
  have ne : A ≠ B := fun h => other (congrArg Subtype.val h)
  have common : (A.val ∩ B.val).Nonempty :=
    ⟨(color A).castSucc,Finset.mem_inter.mpr ⟨member,by simp [B,spoke]⟩⟩
  exact proper A B ne common (normalized (color A)).symm

def Ordinary {L : Family} (A : L) : Prop := ∀ i : Fin 12, A.val ≠ spoke i

abbrev Core (L : Family) := {A : L // Ordinary A}

def Proper (L : Family) (color : L → Fin 12) : Prop :=
  ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → color A ≠ color B

/-- A coloring of the ordinary blocks extends exactly when its internal conflicts
are respected and every block avoids its assigned spoke. This removes twelve
vertices and all their color symmetries from the physical coloring problem. -/
theorem core_iff (L : Family) (available : ∀ i, spoke i ∈ L) :
    (∃ c : L → Fin 12, Proper L c) ↔
    ∃ paint : Core L → Fin 12,
      (∀ A : Core L, ¬ (A.val.val ∩ spoke (paint A)).Nonempty) ∧
      ∀ A B : Core L, A ≠ B → (A.val.val ∩ B.val.val).Nonempty → paint A ≠ paint B := by
  classical
  constructor
  · rintro ⟨c,proper⟩
    obtain ⟨e,normal,_⟩ := unique_relabel L available c proper
    refine ⟨fun A => e (c A.val),?_,?_⟩
    · intro A clash
      let i := e (c A.val)
      let B : L := ⟨spoke i,available i⟩
      have ne : A.val ≠ B := fun h => A.property i (congrArg Subtype.val h)
      have differentColors := proper A.val B ne clash
      exact differentColors (e.injective (normal i).symm)
    · intro A B diff meet same
      exact proper A.val B.val (fun h => diff (Subtype.ext h)) meet (e.injective same)
  · rintro ⟨paint,avoids,distinct⟩
    have pick (A : L) (no : ¬ Ordinary A) : ∃ i, A.val = spoke i := by
      by_contra absent
      exact no (fun i eq => absent ⟨i,eq⟩)
    let c (A : L) := if h : Ordinary A then paint ⟨A,h⟩ else Classical.choose (pick A h)
    have painted (A : L) (h : Ordinary A) : c A = paint ⟨A,h⟩ := by simp [c,h]
    have named (A : L) (h : ¬ Ordinary A) : A.val = spoke (c A) := by
      simp only [c,dif_neg h]
      exact Classical.choose_spec (pick A h)
    have mixed (A B : L) (ca : Ordinary A) (cb : ¬ Ordinary B)
        (meet : (A.val ∩ B.val).Nonempty) (same : c A = c B) : False := by
      apply avoids ⟨A,ca⟩
      rw [← painted A ca,same,← named B cb]
      exact meet
    refine ⟨c,?_⟩
    intro A B diff meet same
    by_cases ca : Ordinary A
    · by_cases cb : Ordinary B
      · exact distinct ⟨A,ca⟩ ⟨B,cb⟩ (fun h => diff (congrArg Subtype.val h)) meet
          ((painted A ca).symm.trans (same.trans (painted B cb)))
      · exact mixed A B ca cb meet same
    · by_cases cb : Ordinary B
      · exact mixed B A cb ca (by rwa [Finset.inter_comm]) same.symm
      · exact diff (Subtype.ext ((named A ca).trans ((congrArg spoke same).trans (named B cb).symm)))

end E19SpokeNormalization
#print axioms E19SpokeNormalization.different
#print axioms E19SpokeNormalization.present
#print axioms E19SpokeNormalization.spoke_injective
#print axioms E19SpokeNormalization.unique_relabel
#print axioms E19SpokeNormalization.label_absent
#print axioms E19SpokeNormalization.core_iff
