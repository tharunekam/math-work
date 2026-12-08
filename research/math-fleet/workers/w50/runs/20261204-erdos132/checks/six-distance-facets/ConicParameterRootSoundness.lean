import ConicParameterRootCover
import RealRootCoverPolynomial

namespace Erdos132.ConicParameterCover
open Erdos132.RealRootCover (val val_signed_nonzero val_hom gap_nonzero tail_nonzero)

theorem leftTail_nonzero (m : Packet) (x : ℝ) (left : m.den*x≤(m.start:ℝ))
    (accept : leftTail m=true) : val x m.p≠0 := by
  let u:ℝ:=(m.start:ℝ)-m.den*x
  have hu : 0≤u:=sub_nonneg.mpr left
  have rel : val u [m.start,-1]=x*val u [m.den] := by
    simp only [val,Int.cast_neg,Int.cast_one,mul_zero,add_zero]
    dsimp [u]
    ring
  have h:=val_signed_nonzero u hu _ _ accept
  rw [val_hom u x _ _ _ rel] at h
  intro zero
  exact h (by rw [zero,mul_zero])

/-- The parameter may be negative or zero. Every real zero is enclosed in
one of the listed dyadic intervals. Empty lists of surviving intervals
therefore exclude all real roots of their corresponding factor. -/
theorem root_covered (m : Packet) (cert : certified m=true) (x : ℝ) (root : val x m.p=0) :
    ∃ b∈m.intervals,b.bay=true ∧ (b.lo:ℝ)≤m.den*x ∧ m.den*x≤(b.hi:ℝ) := by
  obtain ⟨lower,upper⟩:=Bool.and_eq_true_iff.mp cert
  obtain ⟨first,mid⟩:=Bool.and_eq_true_iff.mp lower
  have start : (m.start:ℝ)≤m.den*x := by
    by_contra! h
    exact leftTail_nonzero m x h.le first root
  have sweep (bs : List Interval) (lo : Int) (ok : chain m lo bs=true) (L : (lo:ℝ)≤m.den*x) :
      ∃ b∈bs,b.bay=true ∧ (b.lo:ℝ)≤m.den*x ∧ m.den*x≤(b.hi:ℝ) := by
    induction bs generalizing lo with
    | nil =>
      have e : lo=m.stop:=of_decide_eq_true ok
      exact False.elim (tail_nonzero x m.p m.den m.stop m.upper (e ▸ L) upper root)
    | cons a bs ih =>
      obtain ⟨front,more⟩:=Bool.and_eq_true_iff.mp ok
      obtain ⟨shape,proof⟩:=Bool.and_eq_true_iff.mp front
      have matches : lo=a.lo ∧ a.lo<a.hi:=of_decide_eq_true shape
      have lb : (a.lo:ℝ)≤m.den*x:=matches.1 ▸ L
      by_cases inCell : m.den*x<(a.hi:ℝ)
      · rcases Bool.or_eq_true_iff.mp proof with bay|empty
        · exact ⟨a,.head _,bay,lb,inCell.le⟩
        · exact False.elim (gap_nonzero x m.p m.den a.lo a.hi a.sign lb inCell empty root)
      · obtain ⟨b,h,prop⟩:=ih a.hi more (le_of_not_gt inCell)
        exact ⟨b,.tail _ h,prop⟩
  exact sweep m.intervals m.start mid start

end Erdos132.ConicParameterCover
#print axioms Erdos132.ConicParameterCover.leftTail_nonzero
#print axioms Erdos132.ConicParameterCover.root_covered
