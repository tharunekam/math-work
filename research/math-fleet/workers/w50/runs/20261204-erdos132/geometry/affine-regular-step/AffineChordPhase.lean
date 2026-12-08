import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Erdos132.AffineHull
open Real

/-- The argument of vertex k in a regular h-gon before affine stretching. -/
noncomputable def vertexAngle (h : ℕ) (β : ℝ) (k : ℤ) : ℝ :=
  β + 2*π*(k : ℝ)/(h : ℝ)

/-- Distinct residues give distinct points on the circle of a regular polygon. -/
theorem angular_residue_iff (h : ℕ) [NeZero h] (β : ℝ) (a b : ℤ) :
    (cos (vertexAngle h β a),sin (vertexAngle h β a)) =
      (cos (vertexAngle h β b),sin (vertexAngle h β b)) ↔
      (a : ZMod h)=(b : ZMod h) := by
  have den : (h : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne h)
  have period : (2*π : ℝ) ≠ 0 := by positivity
  have subtract : vertexAngle h β a - vertexAngle h β b =
      (2*π*((a : ℝ)-(b : ℝ)))/(h : ℝ) := by unfold vertexAngle; ring
  constructor
  · intro heq
    have hc := congrArg Prod.fst heq
    have hs := congrArg Prod.snd heq
    change cos (vertexAngle h β a)=cos (vertexAngle h β b) at hc
    change sin (vertexAngle h β a)=sin (vertexAngle h β b) at hs
    have cov : cos (vertexAngle h β a - vertexAngle h β b)=1 := by
      rw [cos_sub,hc,hs]
      nlinarith only [sin_sq_add_cos_sq (vertexAngle h β b)]
    obtain ⟨k,hk⟩ := (cos_eq_one_iff _).mp cov
    rw [subtract] at hk
    have multiplied := (eq_div_iff den).mp hk
    have zero : (2*π)*((h : ℝ)*(k : ℝ)-((a : ℝ)-(b : ℝ)))=0 := by
      linear_combination multiplied
    have eqR := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left period)
    have eqZ : (h : ℤ)*k=a-b := by exact_mod_cast eqR
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub a b h).mpr
    exact ⟨-k,by linear_combination eqZ⟩
  · intro heq
    obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b h).mp heq
    have eqR : (b : ℝ)-(a : ℝ)=(h : ℝ)*(k : ℝ) := by exact_mod_cast hk
    have shifts : vertexAngle h β b = vertexAngle h β a + (k : ℝ)*(2*π) := by
      apply sub_eq_zero.mp
      have first : vertexAngle h β b - (vertexAngle h β a + (k : ℝ)*(2*π)) =
          ((2*π)*(((b : ℝ)-(a : ℝ))-(h : ℝ)*(k : ℝ)))/(h : ℝ) := by
        unfold vertexAngle
        field_simp [den]
        ring
      rw [first,eqR]
      ring
    rw [shifts,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]

/-- Chord directions are projective, hence the phase has period π. -/
noncomputable def cyclicChordPhase (h : ℕ) (φ : ℝ) (s : ℤ) (i : ZMod h) : ℝ :=
  φ + π*((2*(i.val : ℤ)+s : ℤ) : ℝ)/(h : ℝ)

theorem cyclic_chord_label_iff (h : ℕ) [NeZero h] (φ : ℝ) (s : ℤ) (i j : ZMod h) :
    (cos (2*cyclicChordPhase h φ s i),sin (2*cyclicChordPhase h φ s i)) =
      (cos (2*cyclicChordPhase h φ s j),sin (2*cyclicChordPhase h φ s j)) ↔
      2*i+(s : ZMod h)=2*j+(s : ZMod h) := by
  have phase (u : ZMod h) : 2*cyclicChordPhase h φ s u =
      vertexAngle h (2*φ) (2*(u.val : ℤ)+s) := by
    unfold cyclicChordPhase vertexAngle
    ring
  rw [phase i,phase j,angular_residue_iff]
  simp [ZMod.natCast_zmod_val]

/-- Distance squared between the actual affine images of two regular vertices.
Translation and postcomposition by a Euclidean isometry preserve this value. -/
noncomputable def ellipseVertexChordSq (A B : ℝ) (h : ℕ) (β : ℝ) (s : ℤ) (i : ZMod h) : ℝ :=
  (A*(cos (vertexAngle h β (i.val+s)) - cos (vertexAngle h β i.val)))^2 +
  (B*(sin (vertexAngle h β (i.val+s)) - sin (vertexAngle h β i.val)))^2

theorem ellipse_vertex_chord_sq (A B : ℝ) (h : ℕ) (β : ℝ) (s : ℤ) (i : ZMod h) :
    ellipseVertexChordSq A B h β s i = (2*sin (π*(s : ℝ)/(h : ℝ)))^2 *
      (B^2+(A^2-B^2)*cos (cyclicChordPhase h (β+π/2) s i)^2) := by
  let mid := β+π*((2*(i.val : ℤ)+s : ℤ) : ℝ)/(h : ℝ)
  let u := π*(s : ℝ)/(h : ℝ)
  have upper : vertexAngle h β (i.val+s) = mid+u := by
    unfold vertexAngle
    dsimp only [mid,u]
    push_cast
    ring
  have lower : vertexAngle h β i.val = mid-u := by
    unfold vertexAngle
    dsimp only [mid,u]
    push_cast
    ring
  have normal : cyclicChordPhase h (β+π/2) s i=mid+π/2 := by
    unfold cyclicChordPhase
    dsimp only [mid]
    ring
  change ellipseVertexChordSq A B h β s i =
    (2*sin u)^2*(B^2+(A^2-B^2)*cos (cyclicChordPhase h (β+π/2) s i)^2)
  rw [ellipseVertexChordSq,upper,lower,normal,cos_add_pi_div_two]
  rw [cos_add,cos_sub,sin_add,sin_sub]
  linear_combination 4*B^2*(sin u)^2 * sin_sq_add_cos_sq mid

end Erdos132.AffineHull
#print axioms Erdos132.AffineHull.angular_residue_iff
#print axioms Erdos132.AffineHull.cyclic_chord_label_iff
#print axioms Erdos132.AffineHull.ellipse_vertex_chord_sq
