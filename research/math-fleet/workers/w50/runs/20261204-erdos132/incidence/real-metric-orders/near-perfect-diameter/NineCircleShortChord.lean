import NearPerfectCapacity
import PlanarGram

noncomputable section
namespace Erdos132.NearPerfectGeometry
open Finset
open scoped Classical

private theorem positive_side_product {a b : ℝ} (same : decide (0≤a)=decide (0≤b)) : 0≤a*b := by
  by_cases ha : 0≤a
  · have hb : 0≤b := by simpa [ha] using same.symm
    exact mul_nonneg ha hb
  · have hb : ¬0≤b := by simpa [ha] using same.symm
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge ha) (le_of_not_ge hb)

/-- Two sites on the same circle in the same one of the eight coordinate
sectors have separation strictly smaller than the circle radius. -/
private theorem short_in_octant {r a b c d : ℝ} (positive : 0<r)
    (p : a^2+b^2=r^2) (q : c^2+d^2=r^2) (ac : 0≤a*c) (bd : 0≤b*d)
    (sides : 0≤(a^2-b^2)*(c^2-d^2)) : (a-c)^2+(b-d)^2<r^2 := by
  let dot := a*c+b*d
  have dpos : 0≤dot := add_nonneg ac bd
  have gap : 0<r^2 := sq_pos_of_pos positive
  have core : r^2*r^2≤2*dot^2 := by
    have E : r^2*r^2=(a^2+b^2)*(c^2+d^2) := by rw [p,q]
    rw [E]
    dsimp only [dot]
    nlinarith only [sides,mul_nonneg ac bd]
  have strict : r^2<2*dot := by
    by_contra! bad
    have product := mul_nonneg (sub_nonneg.mpr bad) (add_nonneg gap.le (mul_nonneg (by norm_num : (0:ℝ)≤2) dpos))
    nlinarith only [product,core,sq_pos_of_pos gap]
  dsimp only [dot] at strict
  nlinarith only [p,q,strict]

/-- Nine sites on one real Euclidean circle already give a positive chord
strictly shorter than the radius. The eight-sector proof needs no regularity. -/
theorem nine_circle_short_chord (T : Finset Plane) (many : 8<T.card) (O : Plane) (R : ℝ)
    (positive : 0<R) (circle : ∀z∈T,dist z O=R) :
    ∃x∈T,∃y∈T,x≠y ∧ dist x y<R := by
  classical
  let X (z : Plane) := z 0-O 0
  let Y (z : Plane) := z 1-O 1
  let oct (z : Plane) : Bool×Bool×Bool := (decide (0≤X z),decide (0≤Y z),decide (0≤X z^2-Y z^2))
  have collision : ∃x∈T,∃y∈T,x≠y ∧ oct x=oct y := by
    by_contra! no
    have inj : Set.InjOn oct T := fun ⦃x⦄ hx ⦃y⦄ hy e=>by
      by_contra ne
      exact no x hx y hy ne e
    have low : (T.image oct).card=T.card := card_image_of_injOn inj
    have high : (T.image oct).card≤8 := by
      have bound := card_le_univ (T.image oct)
      simpa using bound
    omega
  obtain ⟨x,hx,y,hy,ne,eq⟩ := collision
  have sides := congrArg (fun p : Bool×Bool×Bool=>p.1) eq
  have top := congrArg (fun p : Bool×Bool×Bool=>p.2.1) eq
  have diagonal := congrArg (fun p : Bool×Bool×Bool=>p.2.2) eq
  have radial (z : Plane) (hz : z∈T) : X z^2+Y z^2=R^2 := by
    have h := Erdos132.PlanarGram.sqDist_coords z O
    change dist z O^2=(z 0-O 0)^2+(z 1-O 1)^2 at h
    rw [circle z hz] at h
    exact h.symm
  have short := short_in_octant positive (radial x hx) (radial y hy)
    (positive_side_product sides) (positive_side_product top) (positive_side_product diagonal)
  have coords := Erdos132.PlanarGram.sqDist_coords x y
  change dist x y^2=(x 0-y 0)^2+(x 1-y 1)^2 at coords
  have diffX : X x-X y=x 0-y 0 := by dsimp [X];ring
  have diffY : Y x-Y y=x 1-y 1 := by dsimp [Y];ring
  rw [diffX,diffY,←coords] at short
  exact ⟨x,hx,y,hy,ne,(sq_lt_sq₀ dist_nonneg positive.le).mp short⟩

end Erdos132.NearPerfectGeometry
#print axioms Erdos132.NearPerfectGeometry.nine_circle_short_chord
