import QuadraticPaletteSites

namespace Erdos132.QuadraticPaletteLines
open Erdos132.QuadraticPaletteField Erdos132.QuadraticPaletteFrames
open Erdos132.QuadraticPalettePlane Erdos132.QuadraticPaletteSites

private def side {K : Subfield ℝ} (x : ℝ) (p : Bool) (a : K) : ℝ :=
  if p then x*(a:ℝ) else (a:ℝ)

private def heron (s t u : ℝ) : ℝ := 2*(s*t+s*u+t*u)-s^2-t^2-u^2

private theorem same_colour {K : Subfield ℝ} {x : ℝ} (free : Independent K x)
    (p q r : Bool) (a b c : K) (ha : 0<(a:ℝ)) (hb : 0<(b:ℝ)) (hc : 0<(c:ℝ))
    (row : heron (side x p a) (side x q b) (side x r c)=0) : p=q ∧ p=r := by
  cases p <;> cases q <;> cases r
  all_goals try exact ⟨rfl,rfl⟩
  all_goals simp [heron,side] at row
  · exact False.elim (not_flat_one free c a b hc (by linear_combination row))
  · exact False.elim (not_flat_one free b a c hb (by linear_combination row))
  · exact False.elim (not_flat_two free b c a ha (by linear_combination row))
  · exact False.elim (not_flat_one free a b c ha (by linear_combination row))
  · exact False.elim (not_flat_two free a c b hb (by linear_combination row))
  · exact False.elim (not_flat_two free a b c hc (by linear_combination row))

variable {ι : Type*} {K : Subfield ℝ} {x : ℝ} (M : Model ι K x)

/-- A collinear triple cannot have one fixed and one varying edge. -/
theorem flat_monochrome (free : Independent K x) {a b c : ι}
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (flat : Flat (M.site a) (M.site b) (M.site c)) :
    M.colour a b=M.colour a c ∧ M.colour a b=M.colour b c := by
  apply same_colour free _ _ _ (M.weight a b) (M.weight a c) (M.weight b c)
    (M.weight_pos ab) (M.weight_pos ac) (M.weight_pos bc)
  have z := scaled_heron M.unit (M.site a) (M.site b) (M.site c)
  change Erdos132.QuadraticPaletteAlgebra.area _ _ _=0 at flat
  rw [flat,mul_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at z
  change heron
    (if M.colour a b then x*(M.weight a b:ℝ) else (M.weight a b:ℝ))
    (if M.colour a c then x*(M.weight a c:ℝ) else (M.weight a c:ℝ))
    (if M.colour b c then x*(M.weight b c:ℝ) else (M.weight b c:ℝ))=0
  rw [← M.realized,← M.realized,← M.realized]
  unfold heron
  linear_combination z

private theorem pos_dist {a b : ι} (ab : a≠b) : 0<lengthSq M.unit (M.site a) (M.site b) :=
  mul_pos M.unit_pos (Erdos132.PlanarGram.sqDist_pos (fun h => ab (M.injective h)))

/-- The zero-colour base has a middle determined from its longest side.
At a fourth site with the two end spokes varying, the middle spoke must vary;
and the three spokes cannot all vary. -/
theorem fixed_line_spokes_linear (free : LinearAt K x) {a b c : ι}
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (flat : Flat (M.site a) (M.site b) (M.site c))
    (rab : M.colour a b=false) (rac : M.colour a c=false) (rbc : M.colour b c=false)
    (long_a : lengthSq M.unit (M.site a) (M.site c)≤lengthSq M.unit (M.site a) (M.site b))
    (long_b : lengthSq M.unit (M.site b) (M.site c)≤lengthSq M.unit (M.site a) (M.site b))
    (y : ι) (ay : a≠y) (by' : b≠y)
    (vary_a : M.colour a y=true) (vary_b : M.colour b y=true) : False := by
  let d := M.weight a b
  let e := M.weight a c
  let f := M.weight b c
  have dval : lengthSq M.unit (M.site a) (M.site b)=(d:ℝ) := by simpa [d,rab] using M.realized a b
  have eval : lengthSq M.unit (M.site a) (M.site c)=(e:ℝ) := by simpa [e,rac] using M.realized a c
  have fval : lengthSq M.unit (M.site b) (M.site c)=(f:ℝ) := by simpa [f,rbc] using M.realized b c
  have h := scaled_heron M.unit (M.site a) (M.site b) (M.site c)
  change Erdos132.QuadraticPaletteAlgebra.area _ _ _=0 at flat
  rw [flat,dval,eval,fval,mul_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at h
  have row := gram M.unit (M.site a) (M.site b) (M.site c) (M.site y)
  rw [dval,eval,fval] at row
  rw [dval,eval] at long_a
  rw [dval,fval] at long_b
  let w : K := (d+e-f)/(2*d)
  obtain ⟨low,high,identity⟩ := flat_variance (d:ℝ) (e:ℝ) (f:ℝ) _ _ _
    (M.weight_pos ab) (M.weight_pos ac) (M.weight_pos bc) long_a long_b h row
  have weight : (w:ℝ)=((d:ℝ)+(e:ℝ)-(f:ℝ))/(2*(d:ℝ)) := by simp [w]
  rw [← weight] at low high identity
  rw [M.realized a y,M.realized b y,M.realized c y,vary_a,vary_b] at identity
  cases vc : M.colour c y with
  | false =>
    exact not_middle_fixed_linear free w d (M.weight a y) (M.weight b y) (M.weight c y)
      low high (M.weight_pos ay) (M.weight_pos by') (by simpa [vc] using identity)
  | true =>
    exact not_all_variable_linear free w d (M.weight a y) (M.weight b y) (M.weight c y)
      low high (M.weight_pos ab) (by simpa [vc] using identity)

theorem fixed_line_spokes (free : Independent K x) {a b c : ι}
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (flat : Flat (M.site a) (M.site b) (M.site c))
    (rab : M.colour a b=false) (rac : M.colour a c=false) (rbc : M.colour b c=false)
    (long_a : lengthSq M.unit (M.site a) (M.site c)≤lengthSq M.unit (M.site a) (M.site b))
    (long_b : lengthSq M.unit (M.site b) (M.site c)≤lengthSq M.unit (M.site a) (M.site b))
    (y : ι) (ay : a≠y) (by' : b≠y)
    (vary_a : M.colour a y=true) (vary_b : M.colour b y=true) : False :=
  fixed_line_spokes_linear M (linear free) ab ac bc flat rab rac rbc long_a long_b y ay by' vary_a vary_b

end Erdos132.QuadraticPaletteLines

#print axioms Erdos132.QuadraticPaletteLines.flat_monochrome
#print axioms Erdos132.QuadraticPaletteLines.fixed_line_spokes

#print axioms Erdos132.QuadraticPaletteLines.fixed_line_spokes_linear
