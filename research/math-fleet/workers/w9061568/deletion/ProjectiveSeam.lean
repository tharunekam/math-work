import ProjectiveVertexFaces

/-! The two affine tails of a supporting projective line form one edge.
Crossing the affine chart seam reverses every sign, including the recorded
choice of side. Both representatives therefore match across infinity. -/
namespace OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveSeam
open OMA.P_Erdos101_erdos_101_R22_H1
open WallCuts ProjectiveVertexFaces
noncomputable section
open scoped Classical Finset

theorem exists_tail_bounds (A : Finset Line) (l : Line) :
    ∃ a b : ℝ, a < b ∧ ∀ h ∈ A.erase l, a < interParam l h ∧ interParam l h < b := by
  let T := insert (0 : ℝ) ((A.erase l).image (interParam l))
  have hz : 0 ∈ T := Finset.mem_insert_self _ _
  have hne : T.Nonempty := ⟨0, hz⟩
  refine ⟨T.min' hne - 1, T.max' hne + 1, ?_, ?_⟩
  · linarith [Finset.min'_le T 0 hz, Finset.le_max' T 0 hz]
  · intro h hh
    have hm : interParam l h ∈ T := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨h, hh, rfl⟩)
    constructor <;> linarith [Finset.min'_le T _ hm, Finset.le_max' T _ hm]

theorem opposite_tail_patterns {A : Finset Line} {l : Line} (hl : l ∈ A)
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) {a b : ℝ} (hab : a < b)
    (hencl : ∀ h ∈ A.erase l, a < interParam l h ∧ interParam l h < b) (side : Bool) :
    A \ pattern A l (linePt l b) side = pattern A l (linePt l a) (!side) := by
  ext h
  by_cases heq : h = l
  · subst h
    cases side <;> simp [pattern, positiveOthers, hl]
  · by_cases ha : h ∈ A
    · have hh := Finset.mem_erase.mpr ⟨heq, ha⟩
      have H := hencl h hh
      have hc := (crosses_iff hh (ht h hh) hab H.1.ne H.2.ne' side).mpr H
      simpa only [Finset.mem_sdiff, ha, true_and, mem_other hh] using hc.symm
    · cases side <;> simp [pattern, positiveOthers, ha, heq]

private theorem tail_regular {A : Finset Line} {l : Line}
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) {u : ℝ}
    (hreg : ∀ h ∈ A.erase l, u ≠ interParam l h) :
    ∀ h ∈ A.erase l, evalL h (linePt l u) ≠ 0 := by
  intro h hh
  rw [evalL_linePt_eq_mul_sub (ht h hh)]
  exact mul_ne_zero (sub_ne_zero.mpr (hreg h hh)) (ht h hh)

theorem selected_tail_chambers {A : Finset Line} {l m : Line}
    (hm : m ∈ A) (hl : l ∈ A) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) {a b : ℝ} (hab : a < b)
    (hencl : ∀ h ∈ A.erase l, a < interParam l h ∧ interParam l h < b) (side : Bool) :
    selected A m (pattern A l (linePt l a) (!side)) =
      selected A m (pattern A l (linePt l b) side) := by
  have ha := tail_regular ht (fun h hh => (hencl h hh).1.ne)
  have hb := tail_regular ht (fun h hh => (hencl h hh).2.ne')
  have left := realized hl hn (linePt l a) (evalL_linePt_self hn a) ha (!side)
  have right := realized hl hn (linePt l b) (evalL_linePt_self hn b) hb side
  rw [← opposite_tail_patterns hl ht hab hencl side] at left ⊢
  exact selected_opposite hm right left

/-- Two equal projective representatives of affine chambers arise from
equal or opposite affine signs. -/
theorem selected_eq_cases {A C D : Finset Line} {m : Line}
    (hc : C ∈ chambers A) (hd : D ∈ chambers A)
    (h : selected A m C = selected A m D) : C = D ∨ C = A \ D := by
  have inv {U : Finset Line} (hu : U ∈ chambers A) : A \ (A \ U) = U := by
    have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
    ext l
    simp only [Finset.mem_sdiff]
    constructor
    · tauto
    · intro hl
      exact ⟨sub hl, fun hbad => hbad.2 hl⟩
  by_cases hC : C ∈ ProjectiveFaceCount.removed A m <;>
    by_cases hD : D ∈ ProjectiveFaceCount.removed A m
  · left
    have he : A \ C = A \ D := by simpa [selected, hC, hD] using h
    have hh := congrArg (fun U : Finset Line => A \ U) he
    change A \ (A \ C) = A \ (A \ D) at hh
    simpa only [inv hc, inv hd] using hh
  · right
    have he : A \ C = D := by simpa [selected, hC, hD] using h
    have hh := congrArg (fun U : Finset Line => A \ U) he
    change A \ (A \ C) = A \ D at hh
    simpa only [inv hc] using hh
  · exact Or.inr (by simpa [selected, hC, hD] using h)
  · exact Or.inl (by simpa [selected, hC, hD] using h)

/-- Unordered projective chamber pair neighboring a regular point on l. -/
def edgePair (A : Finset Line) (m l : Line) (u : ℝ) : Finset (Finset Line) :=
  {selected A m (pattern A l (linePt l u) true),
   selected A m (pattern A l (linePt l u) false)}

/-- Along a supporting line, two regular parameters have exactly the same
neighboring projective faces iff between them lie no vertices or all vertices. -/
theorem edgePair_eq_iff {A : Finset Line} {l m : Line} (hm : m ∈ A)
    (hl : l ∈ A) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) {a b : ℝ} (hab : a < b)
    (reg : ∀ h ∈ A.erase l, a ≠ interParam l h ∧ b ≠ interParam l h) :
    edgePair A m l a = edgePair A m l b ↔
      (∀ h ∈ A.erase l, ¬ (a < interParam l h ∧ interParam l h < b)) ∨
      (∀ h ∈ A.erase l, a < interParam l h ∧ interParam l h < b) := by
  have ha := tail_regular ht (fun h hh => (reg h hh).1)
  have hb := tail_regular ht (fun h hh => (reg h hh).2)
  constructor
  · intro eq
    have hmem : selected A m (pattern A l (linePt l a) true) ∈ edgePair A m l b := by
      rw [← eq]
      exact Finset.mem_insert_self _ _
    have hex : ∃ s : Bool, selected A m (pattern A l (linePt l a) true) =
        selected A m (pattern A l (linePt l b) s) := by
      simp only [edgePair, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    obtain ⟨s, h⟩ := hex
    rcases selected_eq_cases (realized hl hn _ (evalL_linePt_self hn a) ha true)
      (realized hl hn _ (evalL_linePt_self hn b) hb s) h with same | opposite
    · left
      intro k hk inside
      have flip := (crosses_iff hk (ht k hk) hab (reg k hk).1 (reg k hk).2 true).mpr inside
      have he := Finset.ext_iff.mp same k
      simp only [mem_other hk] at flip he
      tauto
    · right
      intro k hk
      apply (crosses_iff hk (ht k hk) hab (reg k hk).1 (reg k hk).2 true).mp
      have he := Finset.ext_iff.mp opposite k
      simpa only [Finset.mem_sdiff, Finset.mem_of_mem_erase hk, true_and, mem_other hk] using he
  · rintro (none | all)
    · have same (s : Bool) : pattern A l (linePt l a) s = pattern A l (linePt l b) s := by
        ext k
        by_cases eq : k = l
        · subst k
          cases s <;> simp [pattern, positiveOthers]
        · by_cases hk : k ∈ A
          · have hh := Finset.mem_erase.mpr ⟨eq, hk⟩
            have h := mt (crosses_iff hh (ht k hh) hab (reg k hh).1 (reg k hh).2 s).mp (none k hh)
            tauto
          · cases s <;> simp [pattern, positiveOthers, hk, eq]
      simp only [edgePair, same]
    · have ht' := selected_tail_chambers hm hl hn ht hab all false
      have hf' := selected_tail_chambers hm hl hn ht hab all true
      change selected A m (pattern A l (linePt l a) true) =
        selected A m (pattern A l (linePt l b) false) at ht'
      change selected A m (pattern A l (linePt l a) false) =
        selected A m (pattern A l (linePt l b) true) at hf'
      ext F
      simp only [edgePair, Finset.mem_insert, Finset.mem_singleton, ht', hf']
      tauto

end
end OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveSeam
