import FieldSpokeReal

namespace Erdos132.FieldSpoke
open Erdos132.FourCoefficient

/-- Equal fifth radii select the very same group in the verified field model. -/
theorem group_eq_of_cross {r : Model} {gs : List RadiusGroup} (ok : separated r gs=true)
    {g h : RadiusGroup} (hg : g∈gs) (hh : h∈gs)
    (cross : mul r.m g.numerator h.denominator=mul r.m h.numerator g.denominator) : g=h := by
  induction gs with
  | nil => simp at hg
  | cons a rest ih =>
    have pieces : a.denominator≠zero ∧
        (∀ v∈rest, mul r.m a.numerator v.denominator≠mul r.m v.numerator a.denominator) ∧
        separated r rest=true := by
      simpa [separated,and_assoc] using ok
    obtain ⟨_,pairwise,tail⟩ := pieces
    rcases List.mem_cons.mp hg with g0|gr
    · subst g
      rcases List.mem_cons.mp hh with h0|hr
      · exact h0.symm
      · exact False.elim (pairwise h hr cross)
    · rcases List.mem_cons.mp hh with h0|hr
      · subst h
        exact False.elim (pairwise g gr cross.symm)
      · exact ih tail gr hr

theorem same_group_of_measured_radius {r : Model} {t D : ℝ} {g h : RadiusGroup}
    (root : equation r.m t=0) (irr : Irreducible (modulusPoly r.m))
    (separate : separated r r.groups=true) (hg : g∈r.groups) (hh : h∈r.groups)
    (gc : Closed r.m g.numerator ∧ Closed r.m g.denominator)
    (hc : Closed r.m h.numerator ∧ Closed r.m h.denominator)
    (gm : eval g.numerator t=D*eval g.denominator t)
    (hm : eval h.numerator t=D*eval h.denominator t) : g=h := by
  apply group_eq_of_cross separate hg hh
  apply eval_injective root irr (mul_closed _ _ _ hc.2) (mul_closed _ _ _ gc.2)
  rw [eval_mul root _ _ hc.2,eval_mul root _ _ gc.2,gm,hm]
  ring

/-- The nonzero Gram scale cancels from the integer cross-product test for a star. -/
theorem measured_radius_of_match {r : Model} {g : RadiusGroup} {word : Nat} {num den : V}
    {t D : ℝ} (root : equation r.m t=0) (correct : groupMatches r g word num den=true)
    (nc : Closed r.m num) (gc : Closed r.m g.numerator) (hn : eval num t=eval den t*D)
    (nonzero : eval den t≠0) : eval g.numerator t=D*eval g.denominator t := by
  have cross : mul r.m g.denominator num=mul r.m den g.numerator :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp correct).2
  have h := congrArg (fun p => eval p t) cross
  rw [eval_mul root _ _ nc,eval_mul root _ _ gc,hn] at h
  apply (mul_left_cancel₀ nonzero)
  calc
    eval den t * eval g.numerator t = eval g.denominator t*(eval den t*D) := h.symm
    _ = eval den t*(D*eval g.denominator t) := by ring

end Erdos132.FieldSpoke
#print axioms Erdos132.FieldSpoke.group_eq_of_cross
#print axioms Erdos132.FieldSpoke.same_group_of_measured_radius
#print axioms Erdos132.FieldSpoke.measured_radius_of_match
