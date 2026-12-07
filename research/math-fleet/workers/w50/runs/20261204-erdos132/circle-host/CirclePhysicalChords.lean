import CircleDifferenceRows
import Mathlib.Analysis.Complex.Circle

namespace Erdos132.CircleDifferences
open Finset
open scoped Classical ComplexConjugate

abbrev Angle := Additive Circle

noncomputable def point (g : Angle) : ℂ := (g.toMul : ℂ)
noncomputable def chord (g : Angle) : ℝ := ‖point g - 1‖

theorem chord_is_distance (x y : Angle) : dist (point x) (point y) = chord (x-y) := by
  have un : ‖point y‖ = 1 := Circle.norm_coe _
  have nz : point y ≠ 0 := Circle.coe_ne_zero _
  have diff : point (x-y) = point x / point y := rfl
  unfold chord
  rw [diff,dist_eq_norm]
  calc
    _ = ‖(point x-point y)/point y‖ := by rw [norm_div,un,div_one]
    _ = _ := by rw [sub_div,div_self nz]

theorem chord_only_inverse {g j : Angle} (eq : chord g = chord j) : g=j ∨ g = -j := by
  let x := point g
  let y := point j
  have xs : Complex.normSq x = 1 := by rw [Complex.normSq_eq_norm_sq,show ‖x‖=1 from Circle.norm_coe _]; norm_num
  have ys : Complex.normSq y = 1 := by rw [Complex.normSq_eq_norm_sq,show ‖y‖=1 from Circle.norm_coe _]; norm_num
  have squares : Complex.normSq (x-1) = Complex.normSq (y-1) := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    exact congrArg (fun r : ℝ => r^2) eq
  have real : x.re=y.re := by
    simp only [Complex.normSq_sub,xs,ys,map_one,mul_one] at squares
    linarith
  rw [Complex.normSq_apply] at xs ys
  rw [real] at xs
  have fact : (x.im-y.im)*(x.im+y.im)=0 := by nlinarith only [xs,ys]
  rcases mul_eq_zero.mp fact with same|opposite
  · left
    apply Additive.toMul.injective
    apply Circle.ext
    exact Complex.ext real (sub_eq_zero.mp same)
  · right
    apply Additive.toMul.injective
    apply Circle.ext
    change x = ((j.toMul⁻¹ : Circle) : ℂ)
    rw [Circle.coe_inv_eq_conj]
    apply Complex.ext
    · exact real
    · change x.im = -y.im
      linarith

private noncomputable def direct (B : Finset Angle) (g : Angle) :=
  (row B g).image (fun b => (b+g,b))

private theorem card_direct (B : Finset Angle) (g : Angle) :
    (direct B g).card = (row B g).card :=
  card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq)

private theorem mem_direct {B : Finset Angle} {x y g : Angle} (hx : x∈B) (hy : y∈B)
    (d : x-y=g) : (x,y) ∈ direct B g := by
  have e : y+g=x := by rw [← d]; abel
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,e.symm ▸ hx⟩,Prod.ext e rfl⟩

theorem inverse_row (B : Finset Angle) (g : Angle) : (row B (-g)).card = (row B g).card := by
  classical
  let f : Angle → Angle := fun x => x+g
  have im : (row B g).image f = row B (-g) := by
    ext x
    constructor
    · intro hit
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hit
      obtain ⟨pB,pgB⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨pgB,?_⟩
      change (p+g)+(-g) ∈ B
      simpa using pB
    · intro hit
      obtain ⟨xb,opp⟩ := mem_filter.mp hit
      refine mem_image.mpr ⟨x+(-g),mem_filter.mpr ⟨opp,?_⟩,?_⟩
      · simpa using xb
      · change x+(-g)+g=x
        simp
  have injective : Function.Injective f := fun _ _ e => add_right_cancel e
  rw [← im,card_image_of_injective _ injective]

/-- For any subset of the Euclidean unit circle, the number of unordered
pairs at an actual chord is at most the number of angular translates by
its specified ratio. This also includes the self-inverse antipodal ratio. -/
theorem physical_multiplicity_le_row (B : Finset Angle) (g : Angle) :
    ((B.offDiag.filter (fun p => dist (point p.1) (point p.2) = chord g)).card)/2 ≤
    (row B g).card := by
  classical
  let E := B.offDiag.filter (fun p => dist (point p.1) (point p.2) = chord g)
  have sub : E ⊆ direct B g ∪ direct B (-g) := by
    rintro ⟨x,y⟩ edge
    obtain ⟨inB,length⟩ := mem_filter.mp edge
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp inB
    have eq : chord (x-y)=chord g := (chord_is_distance x y).symm.trans length
    rcases chord_only_inverse eq with forward|backward
    · exact mem_union_left _ (mem_direct hx hy forward)
    · exact mem_union_right _ (mem_direct hx hy backward)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [card_direct,card_direct,inverse_row] at bound
  change E.card/2 ≤ (row B g).card
  omega

end Erdos132.CircleDifferences
#print axioms Erdos132.CircleDifferences.chord_is_distance
#print axioms Erdos132.CircleDifferences.chord_only_inverse
#print axioms Erdos132.CircleDifferences.physical_multiplicity_le_row
