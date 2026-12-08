import DiameterGraphStructure
import DiameterGoldenPhysical
import Mathlib.Tactic

namespace Erdos132.DiameterGraph
open Erdos132.PlanarGram

private theorem symmetricSquared (a b : Plane) : sqDist a b=sqDist b a :=
  congrArg (fun z : ℝ => z^2) (dist_comm a b)

/-- The diameter graph of an actual point set at the stipulated distance. -/
noncomputable def maximumGraph (S : Set Plane) (D : ℝ) : SimpleGraph S where
  Adj a b := a≠b ∧ sqDist a b=D^2
  symm := ⟨fun a b edge => ⟨edge.1.symm,(symmetricSquared b a).trans edge.2⟩⟩
  loopless := ⟨fun _ edge => edge.1 rfl⟩

private theorem edge_of_length {S : Set Plane} {D : ℝ} (Dpos : 0<D) {a b : S}
    (length : sqDist a b=D^2) : (maximumGraph S D).Adj a b := by
  refine ⟨?_,length⟩
  rintro rfl
  have zero : sqDist (a : Plane) a=0 := by simp [sqDist]
  linarith only [zero,length,sq_pos_of_pos Dpos]

/-- The four equal cross distances factor the two-dimensional Gram determinant. -/
theorem diameter_unique_common (S : Set Plane) {D : ℝ} (Dpos : 0<D)
    (upper : ∀ p q : S, sqDist p q≤D^2) : UniqueCommon (maximumGraph S D) := by
  intro a b x y ab ax bx ay byEdge
  by_contra xy
  have ha := sqDist_pos (show (a : Plane)≠(b : Plane) from fun h => ab (Subtype.ext h))
  have hx := sqDist_pos (show (x : Plane)≠(y : Plane) from fun h => xy (Subtype.ext h))
  have gram := gram_eq_zero a b x y
  rw [ax.2,ay.2,bx.2,byEdge.2] at gram
  have fact : 2*sqDist a b*sqDist x y*(4*D^2-sqDist a b-sqDist x y)=0 := by
    calc 2*sqDist a b*sqDist x y*(4*D^2-sqDist a b-sqDist x y)
        = gramPolynomial (sqDist a b) (D^2) (D^2) (D^2) (D^2) (sqDist x y) := by
            unfold gramPolynomial
            ring
         _ = 0 := gram
  have remaining : 0<4*D^2-sqDist a b-sqDist x y := by
    linarith only [upper a b,upper x y,sq_pos_of_pos Dpos]
  exact (mul_pos (mul_pos (mul_pos (by norm_num) ha) hx) remaining).ne' fact

/-- The four squared cross lengths dominate the two squared diagonal lengths. -/
theorem cross_square_sum_lower (a b c e : Plane) :
    sqDist a b+sqDist c e ≤ sqDist a c+sqDist a e+sqDist b c+sqDist b e := by
  simp only [sqDist_coords]
  nlinarith only [sq_nonneg (a 0+b 0-c 0-e 0),sq_nonneg (a 1+b 1-c 1-e 1)]

private theorem shorter {S : Set Plane} {D d : ℝ} (Dpos : 0<D)
    (levels : ∀ p q : S, sqDist p q=D^2 ∨ sqDist p q≤d^2)
    {a b : S} (missing : ¬(maximumGraph S D).Adj a b) : sqDist a b≤d^2 :=
  (levels a b).resolve_left (fun same => missing (edge_of_length Dpos same))

private theorem another_cross {S : Set Plane} {D d : ℝ} (Dpos : 0<D) (dpos : 0<d)
    (gap : d^2+D*d < D^2) (levels : ∀ p q : S, sqDist p q=D^2 ∨ sqDist p q≤d^2)
    {a b c e : S} (ab : (maximumGraph S D).Adj a b)
    (ce : (maximumGraph S D).Adj c e) (ac : (maximumGraph S D).Adj a c) :
    (maximumGraph S D).Adj a e ∨ (maximumGraph S D).Adj b c ∨ (maximumGraph S D).Adj b e := by
  by_contra! missing
  have path : Erdos132.DiameterGap.DiameterPath b a c e D d :=
    ⟨(symmetricSquared b a).trans ab.2,ac.2,ce.2,
      shorter Dpos levels missing.2.1,shorter Dpos levels missing.1,shorter Dpos levels missing.2.2⟩
  exact gap.not_ge (Erdos132.DiameterGap.diameter_path_golden_bound Dpos dpos path)

/-- Every pair of disjoint physical diameter edges has at least two cross edges
when the diameter to second-distance ratio exceeds the golden ratio. -/
theorem diameter_has_two_crosses (S : Set Plane) {D d : ℝ} (Dpos : 0<D) (dpos : 0<d)
    (gap : d^2+D*d<D^2) (levels : ∀ p q : S, sqDist p q=D^2 ∨ sqDist p q≤d^2) :
    CrossCondition (maximumGraph S D) := by
  intro a b c e ab ce _ _ _ _
  let G := maximumGraph S D
  have larger : d<D := by
    by_contra! weak
    have upper := mul_le_mul_of_nonneg_left weak Dpos.le
    nlinarith only [upper,gap,sq_nonneg d]
  have separation : 2*d^2<D^2 := by nlinarith only [gap,mul_pos dpos (sub_pos.mpr larger)]
  have one : G.Adj a c ∨ G.Adj a e ∨ G.Adj b c ∨ G.Adj b e := by
    by_contra! none
    have sum := cross_square_sum_lower a b c e
    linarith only [sum,ab.2,ce.2,separation,
      shorter Dpos levels none.1,shorter Dpos levels none.2.1,
      shorter Dpos levels none.2.2.1,shorter Dpos levels none.2.2.2]
  have ac : G.Adj a c → G.Adj a e ∨ G.Adj b c ∨ G.Adj b e :=
    another_cross Dpos dpos gap levels ab ce
  have ae : G.Adj a e → G.Adj a c ∨ G.Adj b e ∨ G.Adj b c :=
    another_cross Dpos dpos gap levels ab ce.symm
  have bc : G.Adj b c → G.Adj b e ∨ G.Adj a c ∨ G.Adj a e :=
    another_cross Dpos dpos gap levels ab.symm ce
  have be : G.Adj b e → G.Adj b c ∨ G.Adj a e ∨ G.Adj a c :=
    another_cross Dpos dpos gap levels ab.symm ce.symm
  change TwoCrosses G a b c e
  unfold TwoCrosses
  tauto

/-- Classification in actual plane distances. Non-diameter pairs are bounded by d;
the zero-edge alternative also allows an empty set of sites. -/
theorem physical_golden_graph (S : Set Plane) {D d : ℝ} (Dpos : 0<D) (dpos : 0<d)
    (gap : d^2+D*d<D^2) (upper : ∀ p q : S, sqDist p q≤D^2)
    (levels : ∀ p q : S, sqDist p q=D^2 ∨ sqDist p q≤d^2) :
    (∀ u v, ¬(maximumGraph S D).Adj u v) ∨
      (∃ a, ∀ u v, (maximumGraph S D).Adj u v → u=a ∨ v=a) ∨
      TriangleStar (maximumGraph S D) :=
  star_or_triangle_star _ (diameter_unique_common S Dpos upper) (diameter_has_two_crosses S Dpos dpos gap levels)

end Erdos132.DiameterGraph
#print axioms Erdos132.DiameterGraph.diameter_unique_common
#print axioms Erdos132.DiameterGraph.cross_square_sum_lower
#print axioms Erdos132.DiameterGraph.diameter_has_two_crosses
#print axioms Erdos132.DiameterGraph.physical_golden_graph
