import CircleSpokeDenseApplication
import AngularChordMultiplicity

namespace Erdos132.CircleSpokeAmbient

open Erdos132.CircleIncidence (Plane)
open Erdos132.RegularRingCoordinates (chart rootValue)
open Erdos132.CircleRootEnclosure (polygonOf)
open Erdos132.TwoRingGeometry (spectrum)
open scoped Classical

noncomputable def place (c a w : ℂ) : Plane := chart (c+a*w)

theorem place_dist (c a u v : ℂ) :
    dist (place c a u) (place c a v)=‖a‖*dist u v := by
  unfold place
  rw [chart.dist_map,Complex.dist_eq,Complex.dist_eq]
  have h : c+a*u-(c+a*v)=a*(u-v) := by ring
  rw [h,norm_mul]

theorem place_injective (c a : ℂ) (ha : a≠0) : Function.Injective (place c a) := by
  intro x y eq
  exact mul_left_cancel₀ ha (add_left_cancel (chart.injective eq))

theorem polygon_member {t : ℕ} (ht : 0<t) {z : ℂ} (hz : IsPrimitiveRoot z t)
    (c a : ℂ) (ha : a≠0) {b : Plane} (hb : b∈polygonOf t ht c a ha) :
    ∃ j : Fin t, place c a (z^j.val)=b := by
  classical
  letI : NeZero t := ⟨ht.ne'⟩
  obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hb
  have vr : rootValue v ^ t = 1 := by
    have ep := congrArg (fun u : ℂˣ => (u:ℂ)) ((mem_rootsOfUnity t v.val).mp v.property)
    simpa only [rootValue,Units.val_pow_eq_pow_val,Units.val_one] using ep
  obtain ⟨j,jt,eq⟩ := hz.eq_pow_of_pow_eq_one vr
  exact ⟨⟨j,jt⟩,congrArg (place c a) eq⟩

/-- Given the physical regular grid enclosure, all normalized distances are
obtained by a single Euclidean similarity, with no labelled coordinate
assumptions beyond those provided by the enclosure. -/
theorem no_outsider {U B : Finset Plane} (sub : B⊆U)
    (big : 11≤U.card) (majority : 2*U.card<3*B.card)
    {t : ℕ} (ht : 0<t) (lo : 4≤t) (hi : t≤51) (tn : t≤U.card)
    (c a : ℂ) (ha : a≠0) (grid : B⊆polygonOf t ht c a ha)
    (L : Finset ℝ) (few : L.card≤U.card/2)
    (labels : ∀ u∈U, ∀ v∈U, u≠v → dist u v∈L)
    {p : Plane} (pin : p∈U) (notCenter : p≠chart c) (notCircle : dist p (chart c)≠‖a‖) : False := by
  classical
  letI : NeZero t := ⟨ht.ne'⟩
  let z := Complex.exp (2*(Real.pi:ℂ)*Complex.I/t)
  have hz : IsPrimitiveRoot z t := Complex.isPrimitiveRoot_exp t ht.ne'
  let F (j : Fin t) := place c a (z^j.val)
  have inj : Function.Injective F := by
    intro i j ij
    exact Fin.ext (hz.pow_inj i.isLt j.isLt ((place_injective c a ha) ij))
  let S := Finset.univ.filter (fun j : Fin t => F j∈B)
  have coverage : S.image F=B := by
    ext b
    constructor
    · intro hb
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_filter.mp hj).2
    · intro hb
      obtain ⟨j,eq⟩ := polygon_member ht hz c a ha (grid hb)
      have member : F j∈B := by change place c a (z^j.val)∈B; rw [eq]; exact hb
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,member⟩,eq⟩
  have sc : S.card=B.card := by
    rw [←coverage,Finset.card_image_of_injective _ inj]
  let x := (chart.symm p-c)/a
  have px : place c a x=p := by
    have eq : c+a*x=chart.symm p := by
      dsimp [x]
      field_simp [ha] <;> ring
    rw [place,eq,chart.apply_symm_apply]
  have origin : place c a 0=chart c := by simp [place]
  have nc : x≠0 := by
    intro h
    apply notCenter
    rw [←px,h,origin]
  have rad : dist p (chart c)=‖a‖*‖x‖ := by
    simpa only [px,origin,dist_zero_right] using place_dist c a x 0
  have off : ‖x‖≠1 := by intro h; apply notCircle; simpa only [h,mul_one] using rad
  have missing : p∉B := by
    intro b
    exact notCircle (Erdos132.RegularRingCoordinates.polygon_circle t c a ha p (grid b))
  have subErase : B⊆U.erase p := by
    intro b hb
    exact Finset.mem_erase.mpr ⟨fun eq => missing (eq ▸ hb),sub hb⟩
  have less : S.card<U.card := by
    have limit := Finset.card_le_card subErase
    rw [Finset.card_erase_of_mem pin] at limit
    omega
  let lengths := L.image (fun d => d/‖a‖)
  have budget : lengths.card≤U.card/2 := (Finset.card_image_le).trans few
  have transfer (u v : ℂ) (label : dist (place c a u) (place c a v)∈L) :
      dist u v∈lengths := by
    refine Finset.mem_image.mpr ⟨_,label,?_⟩
    rw [place_dist]
    field_simp [norm_ne_zero_iff.mpr ha]
  apply Erdos132.CircleSpokeDenseApplication.impossible big lo hi tn hz S less (by omega)
    x nc off lengths budget
  · intro i hi j hj distinct
    have si := (Finset.mem_filter.mp hi).2
    have sj := (Finset.mem_filter.mp hj).2
    exact transfer _ _ (labels _ (sub si) _ (sub sj) (inj.ne distinct))
  · intro i hi
    have bi := (Finset.mem_filter.mp hi).2
    apply transfer
    rw [px]
    exact labels p pin _ (sub bi) (fun eq => missing (by rw [eq]; exact bi))

#print axioms Erdos132.CircleSpokeAmbient.place_dist
#print axioms Erdos132.CircleSpokeAmbient.polygon_member
#print axioms Erdos132.CircleSpokeAmbient.no_outsider

end Erdos132.CircleSpokeAmbient
