import RegularRingCoordinates
import RingCrossCount

namespace Erdos132.RegularRingCross

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum cross crossSpectrum)
open Erdos132.RingPhase (chordSq)
open Erdos132.RingCrossCount (Pair direction angle)
open Erdos132.RegularRingCoordinates (chart rootValue root_norm root_ne_zero site polygon)
open scoped Classical

attribute [local instance] Erdos132.RegularRingCoordinates.rootsFintype

/-- The base scale includes a common rotation. The positive ratio and the
unit phase freely position the second polygon relative to the first. -/
structure Model where
  center : ℂ
  base : ℂ
  base_ne : base ≠ 0
  ratio : ℝ
  ratio_pos : 0 < ratio
  unequal : ratio ≠ 1
  phase : ℂ
  phase_unit : ‖phase‖ = 1

namespace Model

def outerScale (P : Model) : ℂ := P.base*(P.ratio:ℂ)*P.phase

theorem phase_ne (P : Model) : P.phase ≠ 0 := by
  intro zero
  have h := P.phase_unit
  simp [zero] at h

theorem outer_ne (P : Model) : P.outerScale ≠ 0 :=
  mul_ne_zero (mul_ne_zero P.base_ne (Complex.ofReal_ne_zero.mpr P.ratio_pos.ne')) P.phase_ne

noncomputable def outer (P : Model) (n : ℕ) [NeZero n] : Finset Plane :=
  polygon n P.center P.outerScale P.outer_ne

noncomputable def inner (P : Model) (m : ℕ) [NeZero m] : Finset Plane :=
  polygon m P.center P.base P.base_ne

theorem disjoint (P : Model) (n m : ℕ) [NeZero n] [NeZero m] : Disjoint (P.outer n) (P.inner m) := by
  classical
  apply disjoint_left.mpr
  intro x hx hy
  have H := Erdos132.RegularRingCoordinates.polygon_circle n P.center P.outerScale P.outer_ne x hx
  have K := Erdos132.RegularRingCoordinates.polygon_circle m P.center P.base P.base_ne x hy
  have magn : ‖P.base‖*P.ratio = ‖P.base‖ := by
    simpa [outerScale,norm_mul,P.phase_unit,Complex.norm_real,Real.norm_eq_abs,abs_of_pos P.ratio_pos]
      using H.symm.trans K
  exact P.unequal (mul_left_cancel₀ (norm_ne_zero_iff.mpr P.base_ne) (magn.trans (mul_one _).symm))

private theorem chord_norm (r : ℝ) (z : ℂ) : ‖(r:ℂ)*z-1‖^2 = chordSq r z := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [chordSq,Complex.mul_re,Complex.mul_im]
  <;> ring

private theorem direction_value {n m : ℕ} (P : Model) (p : Pair n m) :
    direction P.phase p = P.phase*(rootValue p.1/rootValue p.2) := by
  simp [direction,angle,rootValue]

/-- The actual squared inter-polygon distance is the common squared radius
times the phase-chord expression counted by RingCrossCount. -/
theorem cross_square {n m : ℕ} [NeZero n] [NeZero m] (P : Model) (p : Pair n m) :
    dist (site n P.center P.outerScale P.outer_ne p.1)
        (site m P.center P.base P.base_ne p.2)^2 =
      ‖P.base‖^2 * chordSq P.ratio (direction P.phase p) := by
  have fac : P.center+P.outerScale*rootValue p.1-(P.center+P.base*rootValue p.2) =
      (P.base*rootValue p.2)*((P.ratio:ℂ)*direction P.phase p-1) := by
    rw [direction_value]
    unfold outerScale
    field_simp [root_ne_zero p.2] <;> ring
  change dist (chart (P.center+P.outerScale*rootValue p.1))
    (chart (P.center+P.base*rootValue p.2))^2 = _
  rw [chart.dist_map,dist_eq_norm,fac,norm_mul,norm_mul,root_norm,mul_one,mul_pow,chord_norm]

/-- The indexed roots and the physical ordered pairs have the same count
at every fixed cross distance. -/
theorem cross_fiber_transfer (P : Model) (n m cap : ℕ) [NeZero n] [NeZero m] (d : ℝ)
    (indexed : ∀ S : Finset (Pair n m),
      (∀ p ∈ S, chordSq P.ratio (direction P.phase p) = d^2 / ‖P.base‖^2) → S.card ≤ cap) :
    (cross (P.outer n) (P.inner m) d).card ≤ cap := by
  classical
  let X := site n P.center P.outerScale P.outer_ne
  let Y := site m P.center P.base P.base_ne
  let S := (univ : Finset (Pair n m)).filter fun p => dist (X p.1) (Y p.2) = d
  have counts : S.card = (cross (P.outer n) (P.inner m) d).card := by
    apply card_bij (fun p _ => (X p.1,Y p.2))
    · intro p hp
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_map.mpr ⟨p.1,mem_univ _,rfl⟩,mem_map.mpr ⟨p.2,mem_univ _,rfl⟩⟩,(mem_filter.mp hp).2⟩
    · intro p _ q _ same
      exact Prod.ext (X.injective (congrArg Prod.fst same)) (Y.injective (congrArg Prod.snd same))
    · rintro ⟨x,y⟩ hp
      obtain ⟨pair,len⟩ := mem_filter.mp hp
      obtain ⟨hx,hy⟩ := mem_product.mp pair
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := mem_map.mp hy
      exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,len⟩,rfl⟩
  rw [←counts]
  apply indexed S
  intro p hp
  have len : dist (site n P.center P.outerScale P.outer_ne p.1)
      (site m P.center P.base P.base_ne p.2) = d := (mem_filter.mp hp).2
  have sq := P.cross_square p
  rw [len] at sq
  apply (eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr P.base_ne))).mpr
  rw [mul_comm]
  exact sq.symm

theorem cross_fiber_bound (P : Model) (n m : ℕ) [NeZero n] [NeZero m] (d : ℝ) :
    (cross (P.outer n) (P.inner m) d).card ≤ 2*n.gcd m := by
  apply P.cross_fiber_transfer n m (2*n.gcd m) d
  intro S same
  exact Erdos132.RingCrossCount.two_directions S P.phase_unit P.ratio_pos.ne' same

/-- The physical count keeps the inner spectrum visible for the sharper
bound from inversion. -/
theorem mass_bound_actual (P : Model) (n m : ℕ) [NeZero n] [NeZero m]
    (allowance : 2*n.gcd m ≤ m) :
    n*m ≤ (2*n.gcd m)*((OMA.S_erdos_132.rareDistances (P.outer n ∪ P.inner m)).card +
      (spectrum (P.inner m)).card) := by
  have nc := Erdos132.RegularRingCoordinates.polygon_card n P.center P.outerScale P.outer_ne
  have mc := Erdos132.RegularRingCoordinates.polygon_card m P.center P.base P.base_ne
  change (P.outer n).card = n at nc
  change (P.inner m).card = m at mc
  have h := Erdos132.TwoRingGeometry.cross_mass_bound (P.disjoint n m) (chart P.center)
    ‖P.outerScale‖ (Erdos132.RegularRingCoordinates.polygon_circle n P.center P.outerScale P.outer_ne)
    (2*n.gcd m) (by simpa only [mc] using allowance) (fun d _ => P.cross_fiber_bound n m d)
  simpa only [nc,mc] using h

/-- A physical two-polygon inequality with no assumed incidence counts. -/
theorem mass_bound (P : Model) (n m : ℕ) [NeZero n] [NeZero m]
    (allowance : 2*n.gcd m ≤ m) :
    n*m ≤ (2*n.gcd m)*((OMA.S_erdos_132.rareDistances (P.outer n ∪ P.inner m)).card + m) := by
  have cost := Erdos132.RegularRingCoordinates.internal_spectrum_card m P.center P.base P.base_ne
  change (spectrum (P.inner m)).card ≤ m at cost
  exact (P.mass_bound_actual n m allowance).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left cost _))

end Model
end Erdos132.RegularRingCross

#print axioms Erdos132.RegularRingCross.Model.disjoint
#print axioms Erdos132.RegularRingCross.Model.cross_square
#print axioms Erdos132.RegularRingCross.Model.cross_fiber_transfer
#print axioms Erdos132.RegularRingCross.Model.cross_fiber_bound
#print axioms Erdos132.RegularRingCross.Model.mass_bound_actual
#print axioms Erdos132.RegularRingCross.Model.mass_bound
