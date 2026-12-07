import IndexedCircleSpokes
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Erdos132.OldSpokeCosines
open Finset IndexedCircleSpokes CircleRootEnclosure RegularCoreRecognition
open CircleIncidence (Plane)
open RegularRingCoordinates (chart rootValue site)
open TwoRingGeometry (spectrum)
open scoped Classical Pointwise

noncomputable def theta (t j : ℕ) : ℝ := 2*Real.pi*(j:ℝ)/(t:ℝ)
noncomputable def zeta (t : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I/(t:ℂ))

theorem generator {t : ℕ} (ht : 0<t) : IsPrimitiveRoot (zeta t) t :=
  Complex.isPrimitiveRoot_exp t ht.ne'

theorem theta_half {t e : ℕ} (ht : 0<t) (positive : 0<e) (half : e≤t/2) :
    0<theta t e ∧ theta t e≤Real.pi := by
  have tp : 0<(t:ℝ) := by exact_mod_cast ht
  have ep : 0<(e:ℝ) := by exact_mod_cast positive
  have size : 2*(e:ℝ)≤(t:ℝ) := by exact_mod_cast (show 2*e≤t by omega)
  constructor
  · unfold theta
    positivity
  · unfold theta
    apply (div_le_iff₀ tp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right size Real.pi_pos.le]

theorem theta_strict {t : ℕ} (ht : 0<t) : StrictMono (fun j : Fin t => theta t j.val) := by
  intro i j lt
  have tp : 0<(t:ℝ) := by exact_mod_cast ht
  have arith : (i.val:ℝ)<(j.val:ℝ) := by exact_mod_cast lt
  unfold theta
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left arith (mul_pos (by norm_num) Real.pi_pos)) tp

private theorem power_phase (t j : ℕ) :
    (zeta t)^j=Complex.exp ((theta t j:ℂ)*Complex.I) := by
  rw [zeta,←Complex.exp_nat_mul]
  congr 1
  unfold theta
  push_cast
  ring

theorem power_re (t j : ℕ) : ((zeta t)^j).re=Real.cos (theta t j) := by
  rw [power_phase,Complex.exp_ofReal_mul_I_re]

theorem power_im (t j : ℕ) : ((zeta t)^j).im=Real.sin (theta t j) := by
  rw [power_phase,Complex.exp_ofReal_mul_I_im]

private theorem norm_coordinates (x : ℂ) : ‖x‖^2=x.re^2+x.im^2 := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring

/-- The squared Euclidean distance from an arbitrary complex observer to
a primitive-angle vertex. This identity also holds at the origin. -/
theorem spoke_square (t j : ℕ) (w : ℂ) :
    (dist w ((zeta t)^j))^2=‖w‖^2+1-2*‖w‖*Real.cos (theta t j-Complex.arg w) := by
  have inner : w.re*Real.cos (theta t j)+w.im*Real.sin (theta t j)=
      ‖w‖*Real.cos (theta t j-Complex.arg w) := by
    rw [Real.cos_sub,←Complex.norm_mul_cos_arg w,←Complex.norm_mul_sin_arg w]
    ring
  rw [dist_eq_norm,norm_coordinates,Complex.sub_re,Complex.sub_im,power_re,power_im]
  nlinarith only [inner,norm_coordinates w,Real.sin_sq_add_cos_sq (theta t j)]

private theorem chord_square (t k : ℕ) :
    (dist ((zeta t)^k) 1)^2=2-2*Real.cos (theta t k) := by
  rw [dist_comm,spoke_square,Complex.arg_one,norm_one,sub_zero];ring

private theorem reflect_cos {t k : ℕ} (ht : 0<t) (hk : k≤t) :
    Real.cos (theta t (t-k))=Real.cos (theta t k) := by
  have angle : theta t (t-k)=2*Real.pi-theta t k := by
    unfold theta
    rw [Nat.cast_sub hk]
    field_simp [Nat.cast_ne_zero.mpr ht.ne' : (t:ℝ)≠0] <;> ring
  rw [angle,Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi];ring

/-- Every old chord has a positive exponent below the period. -/
private theorem old_chord {B : Finset Plane} {o : Plane} {t : ℕ} (ht : 0<t)
    {a : ℂ} (ha : a≠0) (cover : B⊆polygonOf t ht (chart.symm o) a ha)
    {d : ℝ} (old : d∈spectrum B) :
    ∃k : Fin t, 0<k.val ∧ d=‖a‖*dist ((zeta t)^k.val) 1 := by
  classical
  letI : NeZero t := ⟨ht.ne'⟩
  obtain ⟨⟨x,y⟩,off,atD⟩ := mem_image.mp old
  change dist x y=d at atD
  obtain ⟨hx,hy,distinct⟩ := mem_offDiag.mp off
  obtain ⟨u,_,eu⟩ := mem_map.mp (cover hx)
  obtain ⟨v,_,ev⟩ := mem_map.mp (cover hy)
  have diff : u≠v := fun eq => distinct (eu.symm.trans ((congrArg (site t (chart.symm o) a ha) eq).trans ev))
  let h : rootsOfUnity t ℂ := u/v
  have nontrivial : rootValue h≠1 := by
    intro eq
    have unitEq : (h:ℂˣ)=1 := Units.ext eq
    exact diff (div_eq_one.mp (Subtype.ext unitEq : u/v=1))
  have power : (rootValue h)^t=1 := (mem_rootsOfUnity' t (h:ℂˣ)).mp h.property
  obtain ⟨k,below,atK⟩ := (generator ht).eq_pow_of_pow_eq_one power
  have pos : 0<k := by
    by_contra! bad
    have zero : k=0 := by omega
    rw [zero,pow_zero] at atK
    exact nontrivial atK.symm
  refine ⟨⟨k,below⟩,pos,?_⟩
  have eq := RegularRingCoordinates.internal_distance (chart.symm o) a ha u v
  change dist (site t (chart.symm o) a ha u) (site t (chart.symm o) a ha v)=
    ‖a‖*‖rootValue h-1‖ at eq
  rw [eu,ev,atD,←atK] at eq
  simpa only [dist_eq_norm] using eq

/-- One physical old spoke produces the real cosine equation on the
half-angle grid. The inverse old chord is folded to leave 1≤e≤t/2. -/
theorem old_angle {B : Finset Plane} {o x : Plane} {t : ℕ} (ht : 0<t)
    {a : ℂ} (ha : a≠0) (cover : B⊆polygonOf t ht (chart.symm o) a ha)
    (j : Fin t) (matchAt : dist x (vertex o a (zeta t) j)∈spectrum B) :
    let w := relative o x/a
    ∃e : ℕ, 0<e ∧ e≤t/2 ∧ Real.cos (theta t e)=
      (1-‖w‖^2)/2+‖w‖*Real.cos (theta t j.val-Complex.arg w) := by
  let w := relative o x/a
  obtain ⟨k,pos,matchDist⟩ := old_chord ht ha cover matchAt
  rw [observer_distance o x ha] at matchDist
  have same : dist w ((zeta t)^j.val)=dist ((zeta t)^k.val) 1 :=
    mul_left_cancel₀ (norm_ne_zero_iff.mpr ha) matchDist
  have sq := congrArg (fun d : ℝ => d^2) same
  change (dist w ((zeta t)^j.val))^2=(dist ((zeta t)^k.val) 1)^2 at sq
  rw [spoke_square,chord_square] at sq
  have cosine : Real.cos (theta t k.val)=(1-‖w‖^2)/2+‖w‖*Real.cos (theta t j.val-Complex.arg w) := by
    linarith only [sq]
  by_cases lower : k.val≤t/2
  · exact ⟨k.val,pos,lower,cosine⟩
  · exact ⟨t-k.val,by omega,by omega,(reflect_cos ht k.isLt.le).trans cosine⟩

noncomputable def matches (t : ℕ) (w : ℂ) : Finset (Fin t) :=
  univ.filter (fun j => ∃e : ℕ, 0<e ∧ e≤t/2 ∧ Real.cos (theta t e)=
    (1-‖w‖^2)/2+‖w‖*Real.cos (theta t j.val-Complex.arg w))

/-- Distinct integer grid positions satisfying the analytic equation; these
are the positions counted by the curvature and rational-slope upper bounds. -/
theorem grid_lower {A B : Finset Plane} {o x : Plane} {r : ℝ} {t : ℕ} (ht : 0<t)
    {a : ℂ} (ha : a≠0) (sub : B⊆A) (cover : B⊆polygonOf t ht (chart.symm o) a ha)
    (size : 5≤A.card) (dense : 2*A.card<3*B.card) (lo : B.card≤t) (hi : t≤A.card)
    (order : t=(units B o/units B o).card) (hr : 0<r) (circle : ∀y∈B,dist o y=r)
    (hx : x∈A) (outside : x∉B) (nc : x≠o) (rare : (OMA.S_erdos_132.rareDistances A).card≤1) :
    t/2≤(matches t (relative o x/a)).card := by
  classical
  apply (many_indices ht ha (generator ht) sub cover size dense lo hi order hr circle hx outside nc rare).trans
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,old_angle ht ha cover j (mem_filter.mp hj).2⟩

/-- Recover the analytic grid count directly from any proof of the required
physical old-spoke count on a given polygon. -/
theorem grid_of_hit_count {B : Finset Plane} {o x : Plane} {t : ℕ} (ht : 0<t)
    {a : ℂ} (ha : a≠0) (cover : B⊆polygonOf t ht (chart.symm o) a ha)
    (physical : t/2≤(OldSpokeLower.hits (polygonOf t ht (chart.symm o) a ha) B x).card) :
    t/2≤(matches t (relative o x/a)).card := by
  classical
  let P := polygonOf t ht (chart.symm o) a ha
  let J := (univ : Finset (Fin t)).filter (fun j => vertex o a (zeta t) j∈OldSpokeLower.hits P B x)
  have count : J.card=(OldSpokeLower.hits P B x).card :=
    (reindex ht o ha (generator ht) _ (filter_subset _ _)).2
  have sub : J⊆matches t (relative o x/a) := by
    intro j hj
    obtain ⟨_,atVertex⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_univ _,old_angle ht ha cover j (mem_filter.mp atVertex).2⟩
  exact (physical.trans count.ge).trans (card_le_card sub)

/-- Complete output for an off-circle noncentral observer: the normalized
point has nonzero radius different from one, and at least half the regular
polygon's indices satisfy the real cosine equation on its half-angle grid. -/
theorem recovered_grid {A B : Finset Plane} {o x : Plane} {r : ℝ}
    (sub : B⊆A) (size : 5≤A.card) (dense : 2*A.card<3*B.card)
    (hr : 0<r) (circle : ∀y∈B,dist o y=r) (rare : (OMA.S_erdos_132.rareDistances A).card≤1)
    (hx : x∈A) (out : x∉B) (nc : x≠o) (off : dist o x≠r) :
    ∃t : ℕ, ∃ht : 0<t, B.card≤t ∧ t≤A.card ∧ ∃a : ℂ, ∃ha : a≠0,
      ‖a‖=r ∧ B⊆polygonOf t ht (chart.symm o) a ha ∧
      spectrum B=spectrum (polygonOf t ht (chart.symm o) a ha) ∧
      relative o x/a≠0 ∧ ‖relative o x/a‖≠1 ∧ t/2≤(matches t (relative o x/a)).card := by
  obtain ⟨t,ht,lo,hi,a,ha,scale,place,spec,lower⟩ :=
    OldSpokeLower.recover_with_spokes sub size dense hr circle rare
  have p : 0<‖relative o x‖ := by rw [relative_norm];exact dist_pos.mpr nc.symm
  have ne : relative o x/a≠0 := div_ne_zero (norm_ne_zero_iff.mp p.ne') ha
  have notUnit : ‖relative o x/a‖≠1 := by
    rw [norm_div,relative_norm,scale]
    intro eq
    exact off (((div_eq_iff hr.ne').mp eq).trans (one_mul r))
  exact ⟨t,ht,lo,hi,a,ha,scale,place,spec,ne,notUnit,
    grid_of_hit_count ht ha place (lower x hx out nc)⟩

end Erdos132.OldSpokeCosines
#print axioms Erdos132.OldSpokeCosines.power_re
#print axioms Erdos132.OldSpokeCosines.spoke_square
#print axioms Erdos132.OldSpokeCosines.old_angle
#print axioms Erdos132.OldSpokeCosines.grid_lower
#print axioms Erdos132.OldSpokeCosines.grid_of_hit_count
#print axioms Erdos132.OldSpokeCosines.recovered_grid
