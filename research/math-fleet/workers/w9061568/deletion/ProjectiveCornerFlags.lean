import ProjectiveFaceDeficit

namespace OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveCornerFlags
open OMA.P_Erdos101_erdos_101_R22_H1
open WallCuts ProjectiveVertexFaces ProjectiveSeam ProjectiveLineEdges ProjectiveEuler
noncomputable section
open scoped Classical Finset

private theorem flip_opposite {A C : Finset Line} {l : Line} (hl : l ∈ A) :
    flipC (A \ C) l = A \ flipC C l := by
  ext h
  by_cases e : h = l
  · subst h
    by_cases c : l ∈ C <;> simp [flipC, c, hl]
  · by_cases c : l ∈ C <;> simp [flipC, c, hl, e]

private theorem off_sign {A C : Finset Line} {x : ℝ × ℝ} (hc : C ∈ affineAt A x)
    {h : Line} (hl : h ∈ A) (hz : evalL h x ≠ 0) : h ∈ C ↔ 0 < evalL h x := by
  obtain ⟨hC,hx⟩ := Finset.mem_filter.mp hc
  have w := (closure_iff_weak hC).mp hx h hl
  by_cases H : h ∈ C
  · rw [sgnC_mem H, one_mul] at w
    exact ⟨fun _ => lt_of_le_of_ne w hz.symm,fun _ => H⟩
  · rw [sgnC_notMem H,neg_one_mul] at w
    constructor
    · intro k; exact (H k).elim
    · intro k; linarith

/-- If both faces neighboring an edge also meet a finite point on its
support, that support is an actual local wall of either incident affine lift. -/
theorem edge_support_is_local_wall {A C : Finset Line} {m l : Line} (hm : m ∈ A)
    (hl : l ∈ A) (hn : l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (ht : ∀ h ∈ A.erase l, crossL l h ≠ 0) {u : ℝ} (hu : u ∉ marks A l)
    {x : ℝ × ℝ} (hx : evalL l x = 0) (hoff : ∃ h ∈ A, evalL h x ≠ 0)
    (hc : C ∈ affineAt A x) (hf : selected A m C ∈ edgePair A m l u)
    (he : edgePair A m l u ⊆ projectiveAt A m x) : l ∈ walls A C := by
  obtain ⟨h,hA,hz⟩ := hoff
  have hne : h ≠ l := fun e => hz (e.symm ▸ hx)
  have hOther := Finset.mem_erase.mpr ⟨hne,hA⟩
  let P (s : Bool) := pattern A l (linePt l u) s
  have realizedP (s : Bool) : P s ∈ chambers A := by
    refine realized hl hn _ (evalL_linePt_self hn u) ?_ s
    intro k hk
    have neq : u ≠ interParam l k := fun e => hu (Finset.mem_image.mpr ⟨k,hk,e.symm⟩)
    rw [evalL_linePt_eq_mul_sub (ht k hk)]
    exact mul_ne_zero (sub_ne_zero.mpr neq) (ht k hk)
  have inE (s : Bool) : selected A m (P s) ∈ edgePair A m l u := by
    cases s <;> simp [P,edgePair]
  obtain ⟨s,cs⟩ : ∃ s : Bool, selected A m C = selected A m (P s) := by
    rcases Finset.mem_insert.mp hf with v | v
    · exact ⟨true,v⟩
    · exact ⟨false,Finset.mem_singleton.mp v⟩
  have hneigh := he (inE (!s))
  rw [projectiveAt_eq_image hm] at hneigh
  obtain ⟨D,hd,ds⟩ := Finset.mem_image.mp hneigh
  have fix := (off_sign hc hA hz).trans (off_sign hd hA hz).symm
  have oth : h ∈ P s ↔ h ∈ P (!s) :=
    (mem_other hOther _ s).trans (mem_other hOther _ (!s)).symm
  have cp := selected_eq_cases (Finset.mem_filter.mp hc).1 (realizedP s) cs
  have dp := selected_eq_cases (Finset.mem_filter.mp hd).1 (realizedP (!s)) ds
  have flip : flipC (P s) l = P (!s) := flip_pattern A l _ s
  have eq : flipC C l = D := by
    rcases cp with c | c <;> rcases dp with d | d
    · rw [c,d,flip]
    · simp only [c,d,Finset.mem_sdiff,hA,true_and] at fix
      tauto
    · simp only [c,d,Finset.mem_sdiff,hA,true_and] at fix
      tauto
    · rw [c,d,flip_opposite hl,flip]
  exact Finset.mem_filter.mpr ⟨hl,eq.symm ▸ (Finset.mem_filter.mp hd).1⟩

end
end OMA.P_Erdos101_erdos_101_R22_H1.ProjectiveCornerFlags
