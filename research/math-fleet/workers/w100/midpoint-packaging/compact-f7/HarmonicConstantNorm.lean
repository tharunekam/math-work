import Mathlib

noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace MidpointCatalogBridge.QuarticDetection

private theorem finite_sum_hasDerivAt {I : Type*} {t : ℝ} (f : I → ℝ → ℝ) (v : I → ℝ)
    (hf : ∀ i, HasDerivAt (f i) (v i) t) (S : Finset I) :
    HasDerivAt (fun s ↦ ∑ i ∈ S, f i s) (∑ i ∈ S, v i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | @insert i S outside ih =>
    simpa only [Finset.sum_insert outside, Pi.add_apply] using (hf i).add ih

/-- Twice differentiating the constant square norm of a finite family along one
coordinate line gives the corresponding energy identity. Only the line germ is needed. -/
theorem second_square_norm_identity {I : Type*} [Fintype I] (f g : I → ℝ → ℝ) (a : I → ℝ)
    (first : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, HasDerivAt (f i) (g i t) t)
    (second : ∀ i, HasDerivAt (g i) (a i) 0)
    (constant : (fun t : ℝ ↦ ∑ i, f i t * f i t) =ᶠ[𝓝 0]
      fun _ ↦ ∑ i, f i 0 * f i 0) :
    ∑ i, ((g i 0)^2 + f i 0 * a i) = 0 := by
  classical
  have perpendicular : (fun t : ℝ ↦ ∑ i, f i t * g i t) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [first, eventually_eventually_nhds.mpr constant] with t ht localNorm
    have product (i : I) : HasDerivAt (fun s ↦ f i s * f i s) (2*(f i t*g i t)) t := by
      convert (ht i).mul (ht i) using 1 <;> ring
    have derivative := finite_sum_hasDerivAt _ _ product Finset.univ
    have zero := derivative.unique ((hasDerivAt_const t _).congr_of_eventuallyEq localNorm)
    rw [← Finset.mul_sum] at zero
    exact (mul_eq_zero.mp zero).resolve_left (by norm_num)
  have product (i : I) : HasDerivAt (fun s ↦ f i s * g i s) ((g i 0)^2 + f i 0*a i) 0 := by
    convert (first.self_of_nhds i).mul (second i) using 1 <;> ring
  exact (finite_sum_hasDerivAt _ _ product Finset.univ).unique
    ((hasDerivAt_const (0:ℝ) 0).congr_of_eventuallyEq perpendicular)

/-- For a finite array of harmonic scalar components with constant square norm,
every first coordinate derivative is zero. The hypotheses are real coordinate
line germs at one point, so the result applies on arbitrary open domains. -/
theorem zero_gradient_of_harmonic_constant_norm {I D : Type*} [Fintype I] [Fintype D]
    (value : I → ℝ) (f g : D → I → ℝ → ℝ) (acceleration : D → I → ℝ)
    (base : ∀ k i, f k i 0 = value i)
    (first : ∀ k, ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, HasDerivAt (f k i) (g k i t) t)
    (second : ∀ k i, HasDerivAt (g k i) (acceleration k i) 0)
    (constant : ∀ k, (fun t : ℝ ↦ ∑ i, f k i t * f k i t) =ᶠ[𝓝 0]
      fun _ ↦ ∑ i, f k i 0 * f k i 0)
    (harmonic : ∀ i, ∑ k, acceleration k i = 0) : ∀ k i, g k i 0 = 0 := by
  classical
  have along (k : D) : ∑ i, ((g k i 0)^2 + value i * acceleration k i) = 0 := by
    simpa only [base] using second_square_norm_identity (f k) (g k) (acceleration k)
      (first k) (second k) (constant k)
  have traceTerm : (∑ k, ∑ i, value i * acceleration k i) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,harmonic,mul_zero,Finset.sum_const_zero]
  have total : (∑ k, ∑ i, (g k i 0)^2) = 0 := calc
    _ = (∑ k, ∑ i, (g k i 0)^2) + ∑ k, ∑ i, value i * acceleration k i := by
      rw [traceTerm,add_zero]
    _ = ∑ k, ∑ i, ((g k i 0)^2 + value i * acceleration k i) := by
      simp only [Finset.sum_add_distrib]
    _ = 0 := Finset.sum_eq_zero fun k _ ↦ along k
  intro k i
  have row := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ Finset.sum_nonneg (fun l _ ↦ sq_nonneg (g j l 0)))).mp total k (Finset.mem_univ k)
  have entry := (Finset.sum_eq_zero_iff_of_nonneg
    (fun l _ ↦ sq_nonneg (g k l 0))).mp row i (Finset.mem_univ i)
  exact eq_zero_of_pow_eq_zero entry

end MidpointCatalogBridge.QuarticDetection
end

section
open scoped BigOperators
namespace MidpointCatalogBridge.QuarticDetection

/-- In Euclidean coordinates the differentiated Killing equation and constant trace
force every coefficient of a symmetric two-tensor to be harmonic. The first two
indices of H are derivative slots, and the last two are its tensor slots. -/
theorem harmonic_of_killing_constant_trace {D : Type*} [Fintype D]
    (H : D → D → D → D → ℝ)
    (derivSym : ∀ a b i j, H a b i j = H b a i j)
    (tensorSym : ∀ a b i j, H a b i j = H a b j i)
    (killing : ∀ r a i j, H r a i j + H r i j a + H r j a i = 0)
    (trace : ∀ a b, ∑ k, H a b k k = 0) :
    ∀ i j, ∑ k, H k k i j = 0 := by
  classical
  have div (r j : D) : (∑ k, H r k k j) = 0 := by
    have row (k : D) : H r k k j + H r k k j + H r j k k = 0 := by
      have eq := killing r k k j
      rwa [tensorSym r k j k] at eq
    have total : (∑ k, (H r k k j + H r k k j + H r j k k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ row k
    simp only [Finset.sum_add_distrib,trace,add_zero] at total
    linarith
  intro i j
  have row (k : D) : H k k i j + H i k k j + H j k k i = 0 := by
    have eq := killing k k i j
    rwa [derivSym k i j k,tensorSym i k j k,derivSym k j k i] at eq
  have total : (∑ k, (H k k i j + H i k k j + H j k k i)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ row k
  simpa only [Finset.sum_add_distrib,div,add_zero] using total

end MidpointCatalogBridge.QuarticDetection
end

noncomputable section
open Set Filter
open scoped BigOperators ContDiff Topology
namespace MidpointCatalogBridge.QuarticDetection

/-- A smooth finite array on an open set has zero first derivative in each of the
given directions when its coordinate Laplacians vanish and its squared norm is constant. -/
theorem harmonic_components_have_zero_derivative {E I D : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype I] [Fintype D] {Ω : Set E} {p : E}
    (openΩ : IsOpen Ω) (hp : p ∈ Ω) (F : I → E → ℝ) (v : D → E)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (F i) Ω)
    (constant : ∀ q ∈ Ω, (∑ i, F i q * F i q) = ∑ i, F i p * F i p)
    (harmonic : ∀ i, (∑ k, fderiv ℝ (fun x ↦ fderiv ℝ (F i) x (v k)) p (v k)) = 0) :
    ∀ k i, fderiv ℝ (F i) p (v k) = 0 := by
  let X (k : D) (t : ℝ) := p+t • v k
  let f (k : D) (i : I) (t : ℝ) := F i (X k t)
  let g (k : D) (i : I) (t : ℝ) := fderiv ℝ (F i) (X k t) (v k)
  let a (k : D) (i : I) := fderiv ℝ (fun x ↦ fderiv ℝ (F i) x (v k)) p (v k)
  have base (k : D) : X k 0=p := by simp [X]
  have dX (k : D) (t : ℝ) : HasDerivAt (X k) (v k) t := by
    simpa only [X,id_eq,one_smul] using ((hasDerivAt_id t).smul_const (v k)).const_add p
  have near (k : D) : ∀ᶠ t in 𝓝 (0:ℝ), X k t ∈ Ω :=
    (dX k 0).continuousAt (openΩ.mem_nhds ((base k).symm ▸ hp))
  have first (k : D) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, HasDerivAt (f k i) (g k i t) t := by
    filter_upwards [near k] with t ht
    intro i
    exact (((smooth i).contDiffAt (openΩ.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dX k t)
  have second (k : D) (i : I) : HasDerivAt (g k i) (a k i) 0 := by
    have hs := ((smooth i).contDiffAt (openΩ.mem_nhds hp)).fderiv_right (m := ∞) (by simp)
    have hh : ContDiffAt ℝ ∞ (fun x ↦ fderiv ℝ (F i) x (v k)) p := hs.clm_apply contDiffAt_const
    exact (hh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (dX k 0) (base k).symm
  have localNorm (k : D) : (fun t : ℝ ↦ ∑ i, f k i t * f k i t) =ᶠ[𝓝 0]
      fun _ ↦ ∑ i, f k i 0 * f k i 0 := by
    filter_upwards [near k] with t ht
    simpa only [f,base k] using constant (X k t) ht
  have result := zero_gradient_of_harmonic_constant_norm (fun i ↦ F i p) f g a
    (fun k i ↦ congrArg (F i) (base k)) first second localNorm harmonic
  simpa only [g,base] using result

end MidpointCatalogBridge.QuarticDetection
end
