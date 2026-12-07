import UpstreamMelchiorR22H1

/-! Choose one affine representative for each homogeneous sign region up to
opposite sign. Precisely the asymptotic regions occur in opposite pairs.
The resulting face count uses the genuine finite vertices and multiplicities
of the real arrangement in the upstream chamber count. -/
namespace OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveFaceCount
open OMA.P_Erdos101_erdos_101_R22_H1
noncomputable section
open scoped Classical Finset BigOperators

private theorem opposite_sign {A C : Finset Line} {l : Line} (hl : l ∈ A) :
    sgnC (A \ C) l = -sgnC C l := by
  by_cases h : l ∈ C <;> simp [sgnC, h, hl]

private theorem double_opposite {A C : Finset Line} (hC : C ⊆ A) :
    A \ (A \ C) = C := by
  ext l
  simp only [Finset.mem_sdiff]
  constructor
  · tauto
  · intro hl
    exact ⟨hC hl, fun h => h.2 hl⟩

theorem opposite_asymp {A C : Finset Line} (hc : C ∈ asymp A) :
    A \ C ∈ asymp A := by
  obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hc).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, (-d.1, -d.2), ?_⟩
  intro l hl
  have he : evalLin l (-d.1, -d.2) = -evalLin l d := by simp only [evalLin]; ring
  rw [opposite_sign hl, he, neg_mul_neg]
  exact hd l hl

theorem asymp_iff_both_chambers {A C : Finset Line} :
    C ∈ asymp A ↔ C ∈ chambers A ∧ A \ C ∈ chambers A := by
  constructor
  · intro h
    exact ⟨asymp_subset_chambers A h, asymp_subset_chambers A (opposite_asymp h)⟩
  · rintro ⟨hc, hd⟩
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hc).2
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hd).2
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, (x.1 - y.1, x.2 - y.2), ?_⟩
    intro l hl
    have h₁ := hx l hl
    have h₂ := hy l hl
    rw [opposite_sign hl] at h₂
    have he : evalLin l (x.1 - y.1, x.2 - y.2) = evalL l x - evalL l y := by
      simp only [evalL, evalLin]; ring
    rw [he, mul_sub]
    linarith

def removed (A : Finset Line) (m : Line) : Finset (Finset Line) :=
  (asymp A).filter (fun C => m ∉ C)

def representatives (A : Finset Line) (m : Line) : Finset (Finset Line) :=
  chambers A \ removed A m

theorem twice_removed {A : Finset Line} {m : Line} (hm : m ∈ A) :
    2 * (removed A m).card = (asymp A).card := by
  let P := (asymp A).filter (fun C => m ∈ C)
  let N := removed A m
  have hsub : ∀ {C : Finset Line}, C ∈ asymp A → C ⊆ A :=
    fun h => Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  have hcard : P.card = N.card := by
    refine Finset.card_bij (fun C _ => A \ C) ?_ ?_ ?_
    · intro C hC
      have h := Finset.mem_filter.mp hC
      exact Finset.mem_filter.mpr ⟨opposite_asymp h.1,
        fun hx => (Finset.mem_sdiff.mp hx).2 h.2⟩
    · intro C hC D hD heq
      have h := congrArg (fun U : Finset Line => A \ U) heq
      change A \ (A \ C) = A \ (A \ D) at h
      rw [double_opposite (hsub (Finset.mem_filter.mp hC).1),
        double_opposite (hsub (Finset.mem_filter.mp hD).1)] at h
      exact h
    · intro C hC
      have h := Finset.mem_filter.mp hC
      exact ⟨A \ C, Finset.mem_filter.mpr ⟨opposite_asymp h.1,
        Finset.mem_sdiff.mpr ⟨hm, h.2⟩⟩, double_opposite (hsub h.1)⟩
  have hd : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro C hC hD
    exact (Finset.mem_filter.mp hD).2 (Finset.mem_filter.mp hC).2
  have hu : P ∪ N = asymp A := by
    ext C
    simp only [P, N, removed, Finset.mem_union, Finset.mem_filter]
    tauto
  have hh : P.card + N.card = (asymp A).card := by
    rw [← Finset.card_union_of_disjoint hd, hu]
  change 2 * N.card = _
  omega

theorem card_representatives {A : Finset Line} {m : Line} (hm : m ∈ A)
    (hnz : ∀ l ∈ A, l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0) :
    (representatives A m).card = 1 + ∑ v ∈ verts A, (mult A v - 1) := by
  have hs : removed A m ⊆ chambers A := by
    intro C hc
    exact asymp_subset_chambers A (Finset.mem_filter.mp hc).1
  have hh := Finset.card_sdiff_add_card_eq_card hs
  have hc := card_chambers_eq A hnz hnp
  have ha := card_asymp_eq A ⟨m, hm⟩ hnz hnp
  have hr := twice_removed hm
  unfold representatives
  omega

end
end OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveFaceCount
