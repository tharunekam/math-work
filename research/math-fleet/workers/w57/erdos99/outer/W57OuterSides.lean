import W57OuterVisibility
import Reduction.Core01

/-!
The side-containment proof below reuses the local argument of Naveen Stewart
in Erdos99Proof/Core01.lean, commit d2bab08b0fbd5537310ec2e859107bbc042dd64d,
as adapted in SRC/Reduction/Core01.lean, factory-ahmet-demirbas/erdos99-reduction,
commit 6ac62e9246e8433fd5cec887b956282201c992be. Apache License, Version 2.0.
The change retains the two individual side faces, then excludes a bounded side
whenever a vertical ray from the interior escapes the entire drawing.
-/

open EstablishedExternalResults Set Metric Complex
open scoped BigOperators

noncomputable section
open Classical

namespace W57.OuterDiameter

/-- An edge whose endpoints have different horizontal projections. -/
def Nonvertical (e : Sym2 ℂ) : Prop :=
  Sym2.lift ⟨fun a b : ℂ => a.re ≠ b.re, fun a b => propext ne_comm⟩ e

/-- Some open ray in the specified direction from this edge misses the drawing. -/
def Visible (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (e : Sym2 ℂ) (dir : ℂ) : Prop :=
  Nonvertical e ∧ ∃ z ∈ edgeOpenSeg e,
    ∀ t : ℝ, 0 < t → z + (t : ℂ) * dir ∉ drawing V E

private def Classifies (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (a b : ℂ) (F : Set ℂ) : Prop :=
  ∀ z ∈ openSegment ℝ a b, ∃ ρ > 0, ∀ f ∈ faces V E, ∀ y ∈ ball z ρ ∩ f,
    (wc a b y).im > 0 → f = F

private theorem two_sides {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : IsPlaneGraph V E)
    {a b : ℂ} (he : s(a, b) ∈ E) :
    ∃ F1 F2, Classifies V E a b F1 ∧ Classifies V E b a F2 ∧
      ∀ f ∈ faces V E, s(a, b) ∈ bdryEdges E f → f = F1 ∨ f = F2 := by
  have hab : a ≠ b := fun h => hP.not_diag _ he (by simp [h])
  obtain ⟨F1, hF1⟩ := side_face hP he
  obtain ⟨F2, hF2⟩ := side_face hP (by rwa [Sym2.eq_swap] at he)
  refine ⟨F1, F2, hF1, hF2, ?_⟩
  intro f hf hfe
  obtain ⟨-, z, hz, hzc⟩ := Finset.mem_filter.1 hfe
  rw [edgeOpenSeg_mk] at hz
  set H := drawing V (E.erase s(a, b))
  have hseg : ∀ z ∈ openSegment ℝ a b, z ∉ H :=
    openSegment_not_mem_drawing hP he subset_rfl subset_rfl
  obtain ⟨ρ, hρ, -, hline⟩ := exists_ball_local hab (isClosed_drawing _ _) hz (hseg z hz)

  have hfo : ∀ y ∈ ball z ρ ∩ f, (wc a b y).im ≠ 0 := by
    rintro y ⟨hyb, hyf⟩ him
    have hyo := hline y hyb him
    have : y ∈ drawing V E := by
      refine Or.inr (mem_iUnion₂.2 ⟨s(a, b), he, ?_⟩)
      rw [edgeSeg_mk]; exact openSegment_subset_segment ℝ a b hyo
    obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 hf
    exact connectedComponentIn_subset _ _ hyf this
  obtain ⟨ρ1, hρ1, h1⟩ := hF1 z hz
  obtain ⟨ρ2, hρ2, h2⟩ := hF2 z (by rwa [openSegment_symm])
  obtain ⟨y, hyb, hyf⟩ := mem_closure_iff.1 hzc _ isOpen_ball
    (mem_ball_self (lt_min hρ (lt_min hρ1 hρ2)))
  have hyb0 : y ∈ ball z ρ := ball_subset_ball (min_le_left _ _) hyb
  have hyb1 : y ∈ ball z ρ1 := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hyb
  have hyb2 : y ∈ ball z ρ2 :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hyb
  rcases lt_or_gt_of_ne (hfo y ⟨hyb0, hyf⟩) with hneg | hpos
  · right
    refine h2 f hf y ⟨hyb2, hyf⟩ ?_
    rw [wc_swap hab, sub_im, one_im]; linarith
  · left
    exact h1 f hf y ⟨hyb1, hyf⟩ hpos

private theorem classifying_side_unbounded {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    {a b z dir : ℂ} {F : Set ℂ} (hclass : Classifies V E a b F)
    (hab : a ≠ b) (hz : z ∈ openSegment ℝ a b) (hunit : ‖dir‖ = 1)
    (hvert : dir.re = 0) (hside : 0 < dir.im * (b.re - a.re))
    (hfree : ∀ t : ℝ, 0 < t → z + (t : ℂ) * dir ∉ drawing V E) :
    ¬ Bornology.IsBounded F := by
  obtain ⟨ρ, hρ, hlocal⟩ := hclass z hz
  let t := ρ / 2
  have ht : 0 < t := half_pos hρ
  let y := z + (t : ℂ) * dir
  have hyball : y ∈ ball z ρ := by
    rw [mem_ball, dist_eq_norm]
    simp only [y, add_sub_cancel_left, norm_mul, hunit, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    linarith
  have hz0 : (wc a b z).im = 0 := ((mem_openSegment_iff_wc hab z).1 hz).1
  have hre : wc a b y = wc a b z + ((t : ℂ) * dir) / (b - a) := by
    simp only [wc, y, div_eq_mul_inv]
    ring
  have hpos : 0 < (wc a b y).im := by
    rw [hre, add_im, hz0, zero_add, div_im]
    simp only [mul_im, mul_re, ofReal_re, ofReal_im, hvert, mul_zero, zero_mul,
      add_zero, sub_zero, zero_div, sub_re]
    exact div_pos (by simpa only [mul_assoc] using mul_pos ht hside)
      (normSq_pos.2 (sub_ne_zero.mpr hab.symm))
  let f := connectedComponentIn (drawing V E)ᶜ y
  have hycomp : y ∈ (drawing V E)ᶜ := hfree _ ht
  have hf : f ∈ faces V E := mem_faces_iff.mpr ⟨y, hycomp, rfl⟩
  have heq := hlocal f hf y ⟨hyball, mem_connectedComponentIn hycomp⟩ hpos
  rw [← heq]
  exact ray_in_unbounded_component _ _ dir hunit hfree t ht

private theorem oriented_side_budget {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : IsPlaneGraph V E)
    (B : Finset (Set ℂ)) (hB : ∀ f ∈ B, f ∈ faces V E ∧ Bornology.IsBounded f)
    (a b : ℂ) (he : s(a, b) ∈ E) (hab : a.re ≤ b.re) :
    (B.filter fun f => s(a, b) ∈ bdryEdges E f).card +
      (if Visible V E s(a, b) I then 1 else 0) +
      (if Visible V E s(a, b) (-I) then 1 else 0) ≤ 2 := by
  obtain ⟨L, R, hL, hR, sides⟩ := two_sides hP he
  let B' := B.filter fun f => s(a, b) ∈ bdryEdges E f
  have hab' : a ≠ b := fun h => hP.not_diag _ he (by simp [h])
  have incident {f} (hf : f ∈ B') : (f = L ∨ f = R) ∧ Bornology.IsBounded f := by
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hf
    exact ⟨sides f (hB f h1).1 h2, (hB f h1).2⟩
  have top (hu : Visible V E s(a, b) I) : ¬ Bornology.IsBounded L := by
    obtain ⟨hn, z, hz, hray⟩ := hu
    have hlt := lt_of_le_of_ne hab (show a.re ≠ b.re from hn)
    exact classifying_side_unbounded hL hab' hz (by simp) (by simp)
      (by simpa using sub_pos.mpr hlt) hray
  have bottom (hd : Visible V E s(a, b) (-I)) : ¬ Bornology.IsBounded R := by
    obtain ⟨hn, z, hz, hray⟩ := hd
    have hlt := lt_of_le_of_ne hab (show a.re ≠ b.re from hn)
    have hz' : z ∈ openSegment ℝ b a := by
      rw [openSegment_symm]
      exact hz
    exact classifying_side_unbounded hR hab'.symm hz' (by simp) (by simp)
      (by simp <;> linarith) hray
  change B'.card + _ + _ ≤ 2
  by_cases hu : Visible V E s(a, b) I
  · by_cases hd : Visible V E s(a, b) (-I)
    · have hnone : B' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro f hf
        obtain ⟨hside, hbd⟩ := incident hf
        rcases hside with rfl | rfl
        · exact top hu hbd
        · exact bottom hd hbd)
      simp [hu, hd, hnone]
    · have hsub : B' ⊆ {R} := by
        intro f hf
        obtain ⟨hside, hbd⟩ := incident hf
        rcases hside with rfl | rfl
        · exact (top hu hbd).elim
        · simp
      have hc : B'.card ≤ 1 := by simpa using Finset.card_le_card hsub
      simp [hu, hd] <;> omega
  · by_cases hd : Visible V E s(a, b) (-I)
    · have hsub : B' ⊆ {L} := by
        intro f hf
        obtain ⟨hside, hbd⟩ := incident hf
        rcases hside with rfl | rfl
        · simp
        · exact (bottom hd hbd).elim
      have hc : B'.card ≤ 1 := by simpa using Finset.card_le_card hsub
      simp [hu, hd] <;> omega
    · have hsub : B' ⊆ {L, R} := by
        intro f hf
        simpa using (incident hf).1
      have hp : ({L, R} : Finset (Set ℂ)).card ≤ 2 := by
        by_cases heq : L = R <;> simp [heq]
      simpa [hu, hd] using (Finset.card_le_card hsub).trans hp

/-- Every visible side uses a separate incidence. In particular a nonvertical
edge visible from both directions is incident to no bounded face, even if its two
witnesses occur at different points along the open edge. -/
theorem bounded_faces_visible_budget {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : IsPlaneGraph V E) (B : Finset (Set ℂ))
    (hB : ∀ f ∈ B, f ∈ faces V E ∧ Bornology.IsBounded f) {e : Sym2 ℂ} (he : e ∈ E) :
    (B.filter fun f => e ∈ bdryEdges E f).card +
      (if Visible V E e I then 1 else 0) + (if Visible V E e (-I) then 1 else 0) ≤ 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases le_total a.re b.re with hab | hba
    · exact oriented_side_budget hP B hB a b he hab
    · rw [show s(a,b) = s(b,a) from Sym2.eq_swap] at he ⊢
      exact oriented_side_budget hP B hB b a he hba

end W57.OuterDiameter

#print axioms W57.OuterDiameter.bounded_faces_visible_budget

