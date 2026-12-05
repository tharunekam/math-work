import Mathlib

noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace MidpointCatalogBridge.QuarticDetection

private theorem finite_sum_hasDerivAt {I : Type*} {t : ℝ} (f : I → ℝ → ℝ) (v : I → ℝ)
    (hf : ∀ i, HasDerivAt (f i) (v i) t) (S : Finset I) :
    HasDerivAt (fun s ↦ ∑ i ∈ S, f i s) (∑ i ∈ S, v i) t :=
  HasDerivAt.fun_sum fun i _ ↦ hf i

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

noncomputable section
open Set Filter
open scoped BigOperators ContDiff Topology
namespace MidpointCatalogBridge.QuarticDetection

private theorem derivative_sum_zero_of_constant {E I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype I] (G : I → E → ℝ) {p : E} (v : E) {c : ℝ}
    (diff : ∀ i, DifferentiableAt ℝ (G i) p)
    (constant : (fun x ↦ ∑ i, G i x) =ᶠ[𝓝 p] fun _ ↦ c) :
    ∑ i, (fderiv ℝ (G i) p) v = 0 := by
  have d : HasFDerivAt (fun x ↦ ∑ i, G i x) (∑ i, fderiv ℝ (G i) p) p :=
    HasFDerivAt.fun_sum (fun i _ ↦ (diff i).hasFDerivAt)
  have zero := d.unique ((hasFDerivAt_const c p).congr_of_eventuallyEq constant)
  simpa only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.zero_apply] using
    DFunLike.congr_fun zero v

/-- A smooth symmetric component field satisfying the cyclic Killing equation and
having constant trace and constant squared norm has zero directional derivatives.
The directions may be any finite family; a basis gives vanishing of each Fréchet derivative. -/
theorem derivative_zero_of_killing_constant_trace_norm {E D : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype D] {Ω : Set E} {p : E}
    (openΩ : IsOpen Ω) (hp : p ∈ Ω) (P : D → D → E → ℝ) (v : D → E)
    (smooth : ∀ i j, ContDiffOn ℝ ∞ (P i j) Ω)
    (symmetric : ∀ q ∈ Ω, ∀ i j, P i j q = P j i q)
    (killing : ∀ q ∈ Ω, ∀ a i j, fderiv ℝ (P i j) q (v a) +
      fderiv ℝ (P j a) q (v i) + fderiv ℝ (P a i) q (v j) = 0)
    (trace : ∀ q ∈ Ω, (∑ i, P i i q) = ∑ i, P i i p)
    (norm : ∀ q ∈ Ω, (∑ ij : D × D, P ij.1 ij.2 q * P ij.1 ij.2 q) =
      ∑ ij : D × D, P ij.1 ij.2 p * P ij.1 ij.2 p) :
    ∀ a i j, fderiv ℝ (P i j) p (v a) = 0 := by
  let dir (a i j : D) (x : E) := fderiv ℝ (P i j) x (v a)
  let H (r a i j : D) := fderiv ℝ (dir a i j) p (v r)
  have localSmooth (a i j : D) (x : E) (hx : x ∈ Ω) : ContDiffAt ℝ ∞ (dir a i j) x :=
    (((smooth i j).contDiffAt (openΩ.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have mixed (r a i j : D) :
      H r a i j = fderiv ℝ (fderiv ℝ (P i j)) p (v r) (v a) := by
    let L := ContinuousLinearMap.apply ℝ ℝ (v a)
    have hJ := (((smooth i j).contDiffAt (openΩ.mem_nhds hp)).fderiv_right (m := ∞)
      (by simp)).differentiableAt (by simp)
    exact DFunLike.congr_fun (L.hasFDerivAt.comp p hJ.hasFDerivAt).fderiv (v r)
  have commute (r a i j : D) : H r a i j = H a r i j := by
    have eq := ((smooth i j).contDiffAt (openΩ.mem_nhds hp)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField, ← WithTop.coe_ofNat (α := ℕ∞) 2]
          exact WithTop.coe_le_coe.mpr le_top) (v r) (v a)
    exact (mixed r a i j).trans (eq.trans (mixed a r i j).symm)
  have firstSwap (a i j : D) (q : E) (hq : q ∈ Ω) : dir a i j q = dir a j i q := by
    have germ : P i j =ᶠ[𝓝 q] P j i :=
      (show ∀ᶠ x in 𝓝 q, x ∈ Ω from openΩ.mem_nhds hq).mono fun x hx ↦ symmetric x hx i j
    exact DFunLike.congr_fun (germ.fderiv_eq (𝕜 := ℝ)) (v a)
  have swap (r a i j : D) : H r a i j = H r a j i := by
    have germ : dir a i j =ᶠ[𝓝 p] dir a j i :=
      (show ∀ᶠ x in 𝓝 p, x ∈ Ω from openΩ.mem_nhds hp).mono fun x hx ↦ firstSwap a i j x hx
    exact DFunLike.congr_fun (germ.fderiv_eq (𝕜 := ℝ)) (v r)
  have differentiated (r a i j : D) : H r a i j + H r i j a + H r j a i = 0 := by
    have germ : (fun x ↦ dir a i j x + dir i j a x + dir j a i x) =ᶠ[𝓝 p] fun _ ↦ 0 :=
      (show ∀ᶠ x in 𝓝 p, x ∈ Ω from openΩ.mem_nhds hp).mono fun x hx ↦ killing x hx a i j
    have d (u l m : D) := ((localSmooth u l m p hp).differentiableAt (by simp)).hasFDerivAt
    have eq := (((d a i j).add (d i j a)).add (d j a i)).unique
      ((hasFDerivAt_const (0:ℝ) p).congr_of_eventuallyEq germ)
    simpa only [H, ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply] using
      DFunLike.congr_fun eq (v r)
  have traceFirst (a : D) (x : E) (hx : x ∈ Ω) : ∑ i, dir a i i x = 0 :=
    derivative_sum_zero_of_constant (fun i ↦ P i i) (v a)
      (fun i ↦ ((smooth i i).contDiffAt (openΩ.mem_nhds hx)).differentiableAt (by simp))
      ((show ∀ᶠ y in 𝓝 x, y ∈ Ω from openΩ.mem_nhds hx).mono fun y hy ↦ trace y hy)
  have traceSecond (r a : D) : ∑ i, H r a i i = 0 :=
    derivative_sum_zero_of_constant (fun i ↦ dir a i i) (v r)
      (fun i ↦ (localSmooth a i i p hp).differentiableAt (by simp))
      ((show ∀ᶠ y in 𝓝 p, y ∈ Ω from openΩ.mem_nhds hp).mono fun y hy ↦ traceFirst a y hy)
  have harmonic := harmonic_of_killing_constant_trace H commute swap differentiated traceSecond
  have result := harmonic_components_have_zero_derivative openΩ hp
    (fun ij : D × D ↦ P ij.1 ij.2) v (fun ij ↦ smooth ij.1 ij.2) norm
    (fun ij ↦ harmonic ij.1 ij.2)
  exact fun a i j ↦ result a (i,j)

/-- A symmetric Killing tensor with constant trace and squared norm on a preconnected
Euclidean domain is constant. All component equations are in a fixed basis. -/
theorem constant_components_of_killing {E D : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype D] {Ω : Set E}
    (openΩ : IsOpen Ω) (conn : IsPreconnected Ω)
    (P : D → D → E → ℝ) (basis : Module.Basis D ℝ E)
    (smooth : ∀ i j, ContDiffOn ℝ ∞ (P i j) Ω)
    (symmetric : ∀ q ∈ Ω, ∀ i j, P i j q = P j i q)
    (killing : ∀ q ∈ Ω, ∀ a i j, fderiv ℝ (P i j) q (basis a) +
      fderiv ℝ (P j a) q (basis i) + fderiv ℝ (P a i) q (basis j) = 0)
    {tr n : ℝ} (trace : ∀ q ∈ Ω, (∑ i, P i i q) = tr)
    (norm : ∀ q ∈ Ω, (∑ ij : D × D, P ij.1 ij.2 q * P ij.1 ij.2 q) = n) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ i j, P i j x = P i j y := by
  intro x hx y hy i j
  apply openΩ.is_const_of_fderiv_eq_zero conn ((smooth i j).differentiableOn (by simp)) ?_ hx hy
  intro p hp
  change fderiv ℝ (P i j) p = 0
  have flat := derivative_zero_of_killing_constant_trace_norm openΩ hp P (fun k ↦ basis k)
    smooth symmetric killing (fun q hq ↦ (trace q hq).trans (trace p hp).symm)
    (fun q hq ↦ (norm q hq).trans (norm p hp).symm)
  exact ContinuousLinearMap.coe_injective (basis.ext fun k ↦ flat k i j)

end MidpointCatalogBridge.QuarticDetection
end
