import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Similarity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Erdos132.ProjectiveSimilarity

open ComplexConjugate

/-- A normalized planar configuration has only two possible orientations.
The conjugation choice is simultaneous on the whole index set. -/
theorem orientation {ι : Type*} (u v : ι → ℂ)
    (zero : ∀ i,Complex.normSq (v i)=Complex.normSq (u i))
    (one : ∀ i,Complex.normSq (v i-1)=Complex.normSq (u i-1))
    (pairs : ∀ i j,Complex.normSq (v i-v j)=Complex.normSq (u i-u j)) :
    (∀ i,v i=u i) ∨ (∀ i,v i=conj (u i)) := by
  classical
  have re (i) : (v i).re=(u i).re := by
    have h := one i
    simp only [Complex.normSq_sub,map_one,mul_one] at h
    linarith only [h,zero i]
  have product (i j) : (v i).im*(v j).im=(u i).im*(u j).im := by
    have h := pairs i j
    simp only [Complex.normSq_sub,Complex.mul_re,Complex.conj_re,Complex.conj_im,
      mul_neg,sub_neg_eq_add,re] at h
    linarith only [h,zero i,zero j]
  by_cases line : ∀ i,(u i).im=0
  · left
    intro i
    apply Complex.ext (re i)
    have h := product i i
    rw [line i] at h ⊢
    nlinarith only [h]
  · push_neg at line
    obtain ⟨a,nonzero⟩ := line
    have factor : ((v a).im-(u a).im)*((v a).im+(u a).im)=0 := by
      nlinarith only [product a a]
    rcases mul_eq_zero.mp factor with same | reversed
    · left
      intro i
      apply Complex.ext (re i)
      have h := product i a
      rw [sub_eq_zero.mp same] at h
      exact mul_right_cancel₀ nonzero h
    · right
      intro i
      apply Complex.ext
      · simpa only [Complex.conj_re] using re i
      · rw [Complex.conj_im]
        apply mul_right_cancel₀ nonzero
        have h := product i a
        have neg : (v a).im= -(u a).im := by linarith only [reversed]
        rw [neg] at h
        linarith only [h]

def normalized {ι : Type*} (p : ι → ℂ) (a b i : ι) : ℂ :=
  (p i-p a)/(p b-p a)

theorem normalized_pair {ι : Type*} (p : ι → ℂ) (a b i j : ι) :
    Complex.normSq (normalized p a b i-normalized p a b j)=
      Complex.normSq (p i-p j)/Complex.normSq (p b-p a) := by
  unfold normalized
  rw [←sub_div]
  have eq : p i-p a-(p j-p a)=p i-p j := by ring
  rw [eq,Complex.normSq_div]

/-- Cross-products of all squared distances with a single nonzero baseline
produce one ambient Euclidean similarity, allowing a reflection. -/
theorem ambient {ι : Type*} (p q : ι → ℂ) (a b : ι) (pb : p b≠p a) (qb : q b≠q a)
    (metric : ∀ i j,Complex.normSq (p i-p j)*Complex.normSq (q b-q a)=
      Complex.normSq (q i-q j)*Complex.normSq (p b-p a)) :
    ∃ c : ℂ,c≠0 ∧ ((∀ i,p i=p a+c*(q i-q a)) ∨
      (∀ i,p i=p a+c*conj (q i-q a))) := by
  let u := normalized q a b
  let v := normalized p a b
  have np := sub_ne_zero.mpr pb
  have nq := sub_ne_zero.mpr qb
  have qp := (Complex.normSq_pos.mpr np).ne'
  have qq := (Complex.normSq_pos.mpr nq).ne'
  have pairs (i j) : Complex.normSq (v i-v j)=Complex.normSq (u i-u j) := by
    change Complex.normSq (normalized p a b i-normalized p a b j)=
      Complex.normSq (normalized q a b i-normalized q a b j)
    rw [normalized_pair,normalized_pair]
    exact (div_eq_div_iff qp qq).mpr (metric i j)
  have va : v a=0 := by simp [v,normalized]
  have ua : u a=0 := by simp [u,normalized]
  have vb : v b=1 := by simp [v,normalized,np]
  have ub : u b=1 := by simp [u,normalized,nq]
  have zero (i) : Complex.normSq (v i)=Complex.normSq (u i) := by
    simpa only [ua,va,sub_zero] using pairs i a
  have one (i) : Complex.normSq (v i-1)=Complex.normSq (u i-1) := by
    simpa only [ub,vb] using pairs i b
  have restore (i) : p i=p a+(p b-p a)*v i := by
    dsimp [v,normalized]
    field_simp [np] <;> ring
  rcases orientation u v zero one pairs with direct | reversed
  · refine ⟨(p b-p a)/(q b-q a),div_ne_zero np nq,Or.inl ?_⟩
    intro i
    rw [restore i,direct i]
    dsimp [u,normalized]
    ring
  · have nc : conj (q b-q a)≠0 := by
      intro h
      have twice := congrArg (fun z : ℂ => conj z) h
      exact nq (by simpa using twice)
    refine ⟨(p b-p a)/(conj (q b-q a)),div_ne_zero np nc,Or.inr ?_⟩
    intro i
    rw [restore i,reversed i]
    dsimp [u,normalized]
    rw [map_div₀]
    ring

/-- The same cross-product test gives Mathlib's indexed similarity relation
in every metric space. A finite table only has to certify polynomial identities. -/
theorem similar {ι X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (p : ι → X) (q : ι → Y) (a b : ι) (pb : p b≠p a) (qb : q b≠q a)
    (metric : ∀ i j,dist (p i) (p j)^2*dist (q b) (q a)^2=
      dist (q i) (q j)^2*dist (p b) (p a)^2) : Similar p q := by
  have hp : 0<dist (p b) (p a) := dist_pos.mpr pb
  have hq : 0<dist (q b) (q a) := dist_pos.mpr qb
  refine similar_iff_exists_pos_dist_eq.mpr ⟨dist (p b) (p a)/dist (q b) (q a),div_pos hp hq,?_⟩
  intro i j
  have equal : (dist (p i) (p j)*dist (q b) (q a))^2=
      (dist (q i) (q j)*dist (p b) (p a))^2 := by simpa only [mul_pow] using metric i j
  have u := Real.sqrt_sq (mul_nonneg (dist_nonneg : 0≤dist (p i) (p j)) hq.le)
  have v := Real.sqrt_sq (mul_nonneg (dist_nonneg : 0≤dist (q i) (q j)) hp.le)
  have h := u.symm.trans ((congrArg Real.sqrt equal).trans v)
  field_simp [hq.ne'] <;> nlinarith only [h]

end Erdos132.ProjectiveSimilarity
#print axioms Erdos132.ProjectiveSimilarity.orientation
#print axioms Erdos132.ProjectiveSimilarity.normalized_pair
#print axioms Erdos132.ProjectiveSimilarity.ambient
#print axioms Erdos132.ProjectiveSimilarity.similar
