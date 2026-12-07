import Mathlib

namespace FleetHelpers.OneTypeBlock

theorem small_mass_gap (L : ℝ) (h1 : L ≤ 1) :
    1-(1-L)^3 ≤ 3*L*(1-L/4)^2 := by
  have hh : 0 ≤ 24-13*L := by linarith only [h1]
  nlinarith only [mul_nonneg (sq_nonneg L) hh]

theorem small_mass_cauchy (L Z D : ℝ) (hL : 0 < L) (h1 : L ≤ 1)
    (hZ : L-L^2/4 ≤ Z) (hc : Z^2 ≤ L*D) : 1-(1-L)^3 ≤ 3*D := by
  have hb : 0 ≤ L-L^2/4 := by
    have hh := mul_nonneg hL.le (sub_nonneg.mpr h1)
    nlinarith only [hL,hh]
  have hs := mul_nonneg (sub_nonneg.mpr hZ) (add_nonneg (hb.trans hZ) hb)
  have hscaled : L*(L*(1-L/4)^2) ≤ L*D := by nlinarith only [hs,hc]
  have hd : L*(1-L/4)^2 ≤ D := (mul_le_mul_left hL).mp hscaled
  have hgap := small_mass_gap L h1
  linarith only [hd,hgap]

theorem radial_identity (Z D K M P : ℝ) (hP : P=3*D+K*M)
    (hd : 9*D-6*Z+3*K*M=0) : P=2*Z := by linarith only [hP,hd]

theorem interior_part_masses (A B Z : ℝ)
    (hL : 1 < A+B) (hZ : 2*Z < 1) (hEdges : A+B-A*B ≤ Z) : 1<A ∧ 1<B := by
  have hprod : 1/2 < (A-1)*(B-1) := by nlinarith only [hZ,hEdges]
  have hNeither : ¬(A ≤ 1 ∧ B ≤ 1) := by
    rintro ⟨hA,hB⟩
    have hs : 0 ≤ 2-A-B := by linarith only [hA,hB]
    have hs1 : 2-A-B ≤ 1 := by linarith only [hL]
    have hupper := mul_nonneg hs (sub_nonneg.mpr hs1)
    nlinarith only [hprod,hs1,hupper,sq_nonneg (A-B)]
  constructor
  · by_contra! hA
    have hB : 1 < B := lt_of_not_ge (fun hB => hNeither ⟨hA,hB⟩)
    have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hA) (sub_nonneg.mpr hB.le)
    linarith only [hprod,hn]
  · by_contra! hB
    have hA : 1 < A := lt_of_not_ge (fun hA => hNeither ⟨hA,hB⟩)
    have hn := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hA.le) (sub_nonpos.mpr hB)
    linarith only [hprod,hn]

theorem finite_variance_loss (old newWeight h cap : ℝ)
    (h0 : 0 ≤ old) (hlo : old ≤ newWeight) (hh : 0 ≤ h)
    (hchange : newWeight-old ≤ h) (hcap : newWeight ≤ cap) :
    newWeight^2-old^2 ≤ 2*h*cap := by
  have a := mul_le_mul_of_nonneg_right hchange (add_nonneg (h0.trans hlo) h0)
  have b := mul_le_mul_of_nonneg_left (show newWeight+old ≤ 2*cap by linarith only [hlo,hcap]) hh
  nlinarith only [a,b]

theorem deletion_cost (K h r M aggregate delta : ℝ)
    (hK : 6 ≤ K) (hh : 0 ≤ h) (hm : 0 ≤ M) (hcap : aggregate ≤ M)
    (hdelta : delta ≤ 6*h*aggregate-3*h*r^2-K*h*M) : delta ≤ 0 := by
  have hv := mul_le_mul_of_nonneg_left hcap hh
  have hp := mul_nonneg (sub_nonneg.mpr hK) (mul_nonneg hh hm)
  have hz := mul_nonneg hh (sq_nonneg r)
  nlinarith only [hdelta,hv,hp,hz]

theorem mixed_transfer (AAB ABB added B W delta : ℝ)
    (haa : 0 ≤ AAB) (hab : 0 ≤ ABB)
    (hc : added^2 ≤ B*W*AAB) (hOne : delta ≤ 6*ABB+6*added)
    (hViolation : 8*(ABB+AAB) < delta) :
    (ABB+4*AAB)^2 < 9*B*W*AAB := by
  have hgap : ABB+4*AAB < 3*added := by linarith only [hOne,hViolation]
  have hfirst : 0 ≤ ABB+4*AAB := by linarith only [haa,hab]
  have hsum : 0 < 3*added+(ABB+4*AAB) := by linarith only [hgap,hfirst]
  have h := mul_pos (sub_pos.mpr hgap) hsum
  nlinarith only [h,hc]

end FleetHelpers.OneTypeBlock
