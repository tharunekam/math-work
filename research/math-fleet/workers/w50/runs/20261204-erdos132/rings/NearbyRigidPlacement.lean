import GenericRigidPlacement
import LocalTemplateTranslation

namespace Erdos132.NearbyRigidPlacement

open Finset
open Erdos132.RegularRingCoordinates (chart)
open Erdos132.TemplatePlacement (site place card_place)
open Erdos132.GenericTranslation (move translated)
open Erdos132.TranslationParabola (shift)
open Erdos132.LocalTemplateTranslation (UniqueCrossLengths avoid_interval small_good_shift certify)
open Erdos132.TwoRingGeometry (crossSpectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical ComplexConjugate

private noncomputable def numerator (s : ℝ) : ℂ := ⟨1,s⟩
noncomputable def phase (s : ℝ) : ℂ := numerator s/conj (numerator s)

private theorem numerator_ne (s : ℝ) : numerator s ≠ 0 := by
  intro eq
  exact one_ne_zero (show (1:ℝ)=0 from congrArg Complex.re eq)

private theorem denominator_ne (s : ℝ) : conj (numerator s) ≠ 0 := by
  intro eq
  exact one_ne_zero (show (1:ℝ)=0 from congrArg Complex.re eq)

theorem phase_unit (s : ℝ) : ‖phase s‖=1 := by
  rw [phase,norm_div,show ‖conj (numerator s)‖=‖numerator s‖ by simp]
  exact div_self (norm_ne_zero_iff.mpr (numerator_ne s))

theorem phase_injective : Function.Injective phase := by
  intro s t eq
  have cross := (div_eq_div_iff (denominator_ne s) (denominator_ne t)).mp eq
  have imag := congrArg Complex.im cross
  change 1*(-t)+s*1=1*(-s)+t*1 at imag
  linarith

theorem phase_close {s : ℝ} (positive : 0 ≤ s) : ‖phase s-1‖ ≤ 2*s := by
  have frac : phase s-1=(numerator s-conj (numerator s))/conj (numerator s) := by
    rw [sub_div,div_self (denominator_ne s)] <;> rfl
  have difference : numerator s-conj (numerator s)=((2*s:ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp [numerator,Complex.mul_re,Complex.mul_im] <;> ring
  rw [frac,norm_div,difference,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0≤2*s)]
  have denBound : 1≤‖conj (numerator s)‖ := by
    calc
      1 = (conj (numerator s)).re := by simp [numerator]
      _ ≤ ‖conj (numerator s)‖ := Complex.re_le_norm _
  exact div_le_self (by positivity) denBound

theorem nearby_orientation (E : Finset ℂ) {δ : ℝ} (positive : 0<δ) :
    ∃ u : ℂ, ‖u‖=1 ∧ ‖u-1‖<δ ∧ u∉E := by
  obtain ⟨s,hs,small,good⟩ := avoid_interval phase phase_injective E (half_pos positive)
  exact ⟨phase s,phase_unit s,(phase_close hs.le).trans_lt (by linarith),good⟩

private theorem translated_place (t : ℝ) (u : ℂ) (B : Finset ℂ) :
    translated t (place 0 u B)=place (chart.symm (shift t)) u B := by
  classical
  have point (b : ℂ) : move t (site 0 u b)=site (chart.symm (shift t)) u b := by
    change shift t+chart (0+u*b)=chart (chart.symm (shift t)+u*b)
    rw [zero_add,map_add,chart.apply_symm_apply]
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨b,hb,(point b).symm⟩
  · intro hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact mem_map.mpr ⟨site 0 u b,mem_image.mpr ⟨b,hb,rfl⟩,point b⟩

/-- The moving template is given in any initial position, in complex Euclidean
coordinates. The final motion is z ↦ c+u*z and is uniformly small on that template. -/
structure NearbyPose (A T : Finset ℂ) (ε : ℝ) (c u : ℂ) : Prop where
  unit : ‖u‖=1
  angle : ‖u-1‖<ε
  translation : ‖c‖<ε
  displacement : ∀ z∈T, dist (site c u z) (chart z)<ε
  cross : UniqueCrossLengths (place 0 1 A) (place c u T)

theorem nearby_pose (A T : Finset ℂ) {ε : ℝ} (positive : 0<ε) :
    ∃ c u : ℂ, NearbyPose A T ε c u := by
  classical
  let M : ℝ := ∑ z∈T, ‖z‖
  have nonneg : 0≤M := sum_nonneg (fun _ _ => norm_nonneg _)
  have denom : 0<M+1 := by linarith
  have half := half_pos positive
  obtain ⟨u,unit,close,outside⟩ := nearby_orientation (Erdos132.DistinctDisplacements.exceptional A T)
    (lt_min positive (div_pos half denom))
  have small_angle : ‖u-1‖<ε := close.trans_le (min_le_left _ _)
  have scaled : ‖u-1‖*(M+1)<ε/2 := (lt_div_iff₀ denom).mp (close.trans_le (min_le_right _ _))
  obtain ⟨t,_,good,short⟩ := small_good_shift (place 0 1 A) (place 0 u T) half
  let c := chart.symm (shift t)
  have radius : ‖c‖<ε/2 := by simpa only [c,chart.symm.norm_map] using short
  have checked := certify good (Erdos132.GenericRigidPlacement.placed_displacements A T u
    (Erdos132.DistinctDisplacements.injOn outside))
  rw [translated_place] at checked
  refine ⟨c,u,⟨unit,small_angle,by linarith,?_,checked⟩⟩
  intro z hz
  have bound : ‖z‖≤M := single_le_sum (fun (z : ℂ) _ => norm_nonneg z) hz
  have product : ‖u-1‖*‖z‖<ε/2 :=
    (mul_le_mul_of_nonneg_left (show ‖z‖≤M+1 by linarith) (norm_nonneg _)).trans_lt scaled
  calc
    dist (site c u z) (chart z) = ‖c+u*z-z‖ := by rw [site,chart.dist_map,dist_eq_norm]
    _ = ‖c+(u-1)*z‖ := by congr 1 <;> ring
    _ ≤ ‖c‖+‖(u-1)*z‖ := norm_add_le _ _
    _ = ‖c‖+‖u-1‖*‖z‖ := by rw [norm_mul]
    _ < ε := by linarith

theorem NearbyPose.product {A T : Finset ℂ} {ε : ℝ} {c u : ℂ} (P : NearbyPose A T ε c u) :
    (crossSpectrum (place 0 1 A) (place c u T)).card = A.card*T.card ∧
    A.card*T.card ≤ (rareDistances (place 0 1 A∪place c u T)).card := by
  have card := P.cross.card
  rw [card_place 0 (by simp : ‖(1:ℂ)‖=1) A,card_place c P.unit T] at card
  exact ⟨card,card.symm.le.trans (card_le_card P.cross.rare)⟩

private theorem rigid (c u : ℂ) (unit : ‖u‖=1) : Isometry (fun z : ℂ => c+u*z) := by
  apply Isometry.of_dist_eq
  intro x y
  simp only [dist_eq_norm]
  rw [show c+u*x-(c+u*y)=u*(x-y) by ring,norm_mul,unit,one_mul]

/-- Every neighborhood of an arbitrary initial rigid placement, including a
reflection, contains a rigid placement where the a*b cross pairs all have
different lengths and each of those lengths occurs exactly once globally. -/
theorem near_any_isometry (A B : Finset ℂ) (g : ℂ ≃ᵢ ℂ) {ε : ℝ} (positive : 0<ε) :
    ∃ c u : ℂ, NearbyPose A (B.map g.toEquiv.toEmbedding) ε c u ∧
      Isometry (fun z : ℂ => c+u*g z) ∧
      (∀ z∈B, dist (site c u (g z)) (chart (g z))<ε) ∧
      (crossSpectrum (place 0 1 A) (place c u (B.map g.toEquiv.toEmbedding))).card=A.card*B.card ∧
      A.card*B.card≤(rareDistances (place 0 1 A∪place c u (B.map g.toEquiv.toEmbedding))).card := by
  obtain ⟨c,u,P⟩ := nearby_pose A (B.map g.toEquiv.toEmbedding) positive
  obtain ⟨count,lower⟩ := P.product
  rw [card_map] at count lower
  refine ⟨c,u,P,(rigid c u P.unit).comp g.isometry,?_,count,lower⟩
  intro z hz
  exact P.displacement (g z) (mem_map.mpr ⟨z,hz,rfl⟩)

end Erdos132.NearbyRigidPlacement
#print axioms Erdos132.NearbyRigidPlacement.phase_unit
#print axioms Erdos132.NearbyRigidPlacement.phase_injective
#print axioms Erdos132.NearbyRigidPlacement.phase_close
#print axioms Erdos132.NearbyRigidPlacement.nearby_orientation
#print axioms Erdos132.NearbyRigidPlacement.nearby_pose
#print axioms Erdos132.NearbyRigidPlacement.NearbyPose.product
#print axioms Erdos132.NearbyRigidPlacement.near_any_isometry
