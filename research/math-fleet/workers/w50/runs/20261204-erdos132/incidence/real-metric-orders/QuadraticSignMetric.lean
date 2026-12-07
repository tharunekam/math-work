import QuadraticSignPhysical

/-! Reconstruct an imaginary quadratic coordinate field from the squared
distances of real planar points normalized at two anchors. -/
namespace Erdos132.QuadraticSignMetric
open QuadraticSignPhysical

theorem square_class (q : ℚ) (positive : 0<q) :
    ∃ d : ℕ, ∃s : ℚ, 0<d ∧ Squarefree d ∧ q=s^2*(d:ℚ) := by
  have mpos : 0<(q.den:ℚ) := by exact_mod_cast q.den_pos
  have numerator := (div_eq_iff mpos.ne').mp q.num_div_den
  have np : 0<(q.num:ℚ) := by rw [numerator]; exact mul_pos positive mpos
  have ni : 0<q.num := by exact_mod_cast np
  let N := q.num.toNat
  have Npos : 0<N := by dsimp [N]; omega
  have integer : (N:ℤ)=q.num := Int.toNat_of_nonneg ni.le
  have rational : (N:ℚ)=(q.num:ℚ) := by exact_mod_cast integer
  obtain ⟨d,k,dp,_,prod,sf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos Npos q.den_pos)
  have eq : (k:ℚ)^2*(d:ℚ)=(N:ℚ)*(q.den:ℚ) := by exact_mod_cast prod
  refine ⟨d,(k:ℚ)/(q.den:ℚ),dp,sf,?_⟩
  calc
    q = (N:ℚ)/(q.den:ℚ) := by rw [rational,q.num_div_den]
    _ = _ := by
      rw [div_pow,div_mul_eq_mul_div,div_eq_div_iff mpos.ne' (pow_ne_zero _ mpos.ne'),eq]
      ring

private theorem squared (x y : ℂ) :
    Complex.normSq (x-y)=(x.re-y.re)^2+(x.im-y.im)^2 := by
  simp [Complex.normSq_apply,pow_two]

def RationalSquares (S : Set ℂ) : Prop :=
  ∀x∈S,∀y∈S,∃q : ℚ,Complex.normSq (x-y)=(q:ℝ)

theorem real_part {S : Set ℂ} (h0 : 0∈S) (h1 : 1∈S) (met : RationalSquares S)
    {z : ℂ} (hz : z∈S) : ∃a : ℚ,z.re=(a:ℝ) := by
  obtain ⟨q,eq⟩ := met z hz 0 h0
  obtain ⟨r,er⟩ := met z hz 1 h1
  rw [squared] at eq er
  simp only [Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,sub_zero] at eq er
  refine ⟨(q+1-r)/2,?_⟩
  push_cast
  linear_combination (1/2)*eq-(1/2)*er

/-- Polarization makes every product of two imaginary coordinates rational. -/
theorem imag_product {S : Set ℂ} (h0 : 0∈S) (h1 : 1∈S) (met : RationalSquares S)
    {z u : ℂ} (hz : z∈S) (hu : u∈S) : ∃v : ℚ,z.im*u.im=(v:ℝ) := by
  obtain ⟨a,az⟩ := real_part h0 h1 met hz
  obtain ⟨b,bu⟩ := real_part h0 h1 met hu
  obtain ⟨p,hp⟩ := met z hz 0 h0
  obtain ⟨q,hq⟩ := met u hu 0 h0
  obtain ⟨r,hr⟩ := met z hz u hu
  rw [squared] at hp hq hr
  simp only [Complex.zero_re,Complex.zero_im,sub_zero] at hp hq
  refine ⟨(p+q-r)/2-a*b,?_⟩
  push_cast
  rw [←az,←bu]
  linear_combination (1/2)*hp+(1/2)*hq-(1/2)*hr

private theorem point_parts (d : ℕ) (a b : ℚ) :
    (point d a b).re=(a:ℝ) ∧ (point d a b).im=(b:ℝ)*Real.sqrt (d:ℝ) := by
  simp [point,radical,Complex.mul_re,Complex.mul_im]

/-- Every normalized rational-metric set has one common chart. In the
collinear case d=1 works with all second coordinates zero. -/
theorem coordinates {S : Set ℂ} (h0 : 0∈S) (h1 : 1∈S) (met : RationalSquares S) :
    ∃d : ℕ,0<d ∧ Squarefree d ∧ ∀z∈S,∃a b : ℚ,z=point d a b := by
  classical
  by_cases pins : ∃u∈S,u.im≠0
  · obtain ⟨u,hu,nz⟩ := pins
    obtain ⟨q,pair⟩ := imag_product h0 h1 met hu hu
    have uq : u.im^2=(q:ℝ) := by simpa only [pow_two] using pair
    have qpos : (0:ℝ)<(q:ℝ) := uq ▸ sq_pos_of_ne_zero nz
    obtain ⟨d,s,dp,sf,classEq⟩ := square_class q (by exact_mod_cast qpos)
    have root := Real.sq_sqrt (show 0≤(d:ℝ) by positivity)
    have realclass : (q:ℝ)=(s:ℝ)^2*(d:ℝ) := by exact_mod_cast classEq
    have fact : (u.im-(s:ℝ)*Real.sqrt d)*(u.im+(s:ℝ)*Real.sqrt d)=0 := by
      linear_combination uq+realclass-(s:ℝ)^2*root
    have pin : ∃e : ℚ,u.im=(e:ℝ)*Real.sqrt (d:ℝ) := by
      rcases mul_eq_zero.mp fact with plus|minus
      · exact ⟨s,sub_eq_zero.mp plus⟩
      · refine ⟨-s,?_⟩; push_cast; linear_combination minus
    obtain ⟨e,ue⟩ := pin
    refine ⟨d,dp,sf,?_⟩
    intro z hz
    obtain ⟨a,az⟩ := real_part h0 h1 met hz
    obtain ⟨v,vz⟩ := imag_product h0 h1 met hz hu
    have rel : z.im=(v:ℝ)/(q:ℝ)*u.im := by
      rw [div_mul_eq_mul_div,eq_div_iff qpos.ne']
      rw [←uq,←vz]; ring
    let b := (v/q)*e
    obtain ⟨re,im⟩ := point_parts d a b
    refine ⟨a,b,Complex.ext (az.trans re.symm) ?_⟩
    rw [im,rel,ue]
    dsimp [b]
    push_cast
    ring
  · refine ⟨1,by decide,squarefree_one,?_⟩
    intro z hz
    obtain ⟨a,az⟩ := real_part h0 h1 met hz
    have im : z.im=0 := by by_contra h; exact pins ⟨z,hz,h⟩
    obtain ⟨re,zero⟩ := point_parts 1 a 0
    exact ⟨a,0,Complex.ext (az.trans re.symm) (by rw [im,zero]; simp)⟩

theorem normalized_signed {S : Set ℂ} (h0 : 0∈S) (h1 : 1∈S) (met : RationalSquares S) :
    ∃V : ValuationSubring ℂ,∀a∈S,∀b∈S,∀x∈S,∀y∈S,
      b≠a→dist x y=dist a b→SignedKrullLevel.SignedRatio V.valuation (y-x) (b-a) := by
  obtain ⟨d,dp,sf,site⟩ := coordinates h0 h1 met
  apply from_sites d dp sf S 0 1 one_ne_zero
  intro z hz
  obtain ⟨a,b,eq⟩ := site z hz
  exact ⟨a,b,by simpa using eq⟩

end Erdos132.QuadraticSignMetric
#print axioms Erdos132.QuadraticSignMetric.square_class
#print axioms Erdos132.QuadraticSignMetric.coordinates
#print axioms Erdos132.QuadraticSignMetric.normalized_signed
