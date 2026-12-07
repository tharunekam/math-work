import W57RhombicShear

open Filter Set Metric
open scoped Topology
namespace W57.RhombicShear

def cost (x y : ℤ) (c : ℝ) : ℝ := ((x^2+y^2:ℤ):ℝ)+((2*x*y:ℤ):ℝ)*c

noncomputable def displacement (x y : ℤ) (c : ℝ) : ℂ :=
  ⟨(x:ℝ)+(y:ℝ)*c,(y:ℝ)*Real.sqrt (1-c^2)⟩

/-- The squared Euclidean norm in the unit rhombic basis of cosine c. -/
theorem norm_sq_displacement (x y : ℤ) {c : ℝ} (h : c ∈ Icc (-1:ℝ) 1) :
    ‖displacement x y c‖^2 = cost x y c := by
  have h1 : 0 ≤ c+1 := by linarith [h.1]
  have h2 : 0 ≤ 1-c := by linarith [h.2]
  have hc : 0 ≤ 1-c^2 := by nlinarith [mul_nonneg h1 h2]
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [displacement,cost]
  push_cast
  linear_combination (y:ℝ)^2 * Real.sq_sqrt hc

/-- An active unit displacement at irrational cosine keeps exactly its length
under every shear of the two unit basis vectors. -/
theorem unit_persists {x y : ℤ} {c : ℝ} (hc : ∀ q : ℚ, (q:ℝ) ≠ c)
    (h : cost x y c=1) : ∀ t, cost x y t=1 := by
  have he : ((x^2+y^2:ℤ):ℝ)+((2*x*y:ℤ):ℝ)*c = ((1:ℤ):ℝ)+((0:ℤ):ℝ)*c := by
    simpa [cost] using h
  have hs := equal_slope hc he
  intro t
  simpa only [cost,hs,Int.cast_zero,zero_mul,add_zero] using h

/-- Optimizing the squared diameter among separated rhombic shears is already
enough to force an integral diameter when the cosine is irrational. -/
private theorem natAbs_sq (k : ℤ) : ((k.natAbs:ℕ):ℝ)^2 = (k:ℝ)^2 := by
  cases k with
  | ofNat n => rfl
  | negSucc n => simp [Int.natAbs,Int.cast_negSucc] <;> ring

theorem optimal_diameter_integral {ι : Type*} (S : Finset ι) (x y : ι → ℤ)
    {c : ℝ} (hc : ∀ q : ℚ, (q:ℝ) ≠ c) (hopen : c ∈ Ioo (-1:ℝ) 1)
    (separated : ∀ j ∈ S, 1 ≤ cost (x j) (y j) c) (i : ι)
    (hmax : ∀ j ∈ S, cost (x j) (y j) c ≤ cost (x i) (y i) c)
    (optimal : ∀ t ∈ Ioo (-1:ℝ) 1, (∀ j ∈ S, 1 ≤ cost (x j) (y j) t) →
      ∃ j ∈ S, cost (x i) (y i) c ≤ cost (x j) (y j) t) :
    (x i=0 ∨ y i=0) ∧ ∃ n : ℕ, ‖displacement (x i) (y i) c‖ = (n:ℝ) := by
  let Q (j : ι) := cost (x j) (y j)
  have localSep : ∀ᶠ t in 𝓝 c, ∀ j ∈ S, 1 ≤ Q j t := by
    apply S.eventually_all.mpr
    intro j hj
    rcases (separated j hj).lt_or_eq with h | h
    · have cont : Continuous (Q j) := by
        change Continuous (fun t : ℝ => ((x j^2+y j^2:ℤ):ℝ)+((2*x j*y j:ℤ):ℝ)*t)
        fun_prop
      exact (cont.continuousAt.eventually (lt_mem_nhds h)).mono (fun _ ht => ht.le)
    · exact Eventually.of_forall (fun t => (unit_persists hc h.symm t).ge)
  have hm : ∀ᶠ t in 𝓝 c, ∃ j ∈ S, Q i c ≤ Q j t := by
    filter_upwards [localSep, Ioo_mem_nhds hopen.1 hopen.2] with t hs ht
    exact optimal t ht hs
  have ax := active_axis S x y hc i Q (fun _ _ => rfl) hmax hm
  refine ⟨ax,?_⟩
  have hv := norm_sq_displacement (x i) (y i) (show c ∈ Icc (-1:ℝ) 1 from ⟨hopen.1.le,hopen.2.le⟩)
  rcases ax with h | h
  · refine ⟨(y i).natAbs,?_⟩
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    have hh : (((y i).natAbs:ℕ):ℝ)^2=(y i:ℝ)^2 := by
      exact natAbs_sq (y i)
    rw [hh]
    simpa [cost,h] using hv
  · refine ⟨(x i).natAbs,?_⟩
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    have hh : (((x i).natAbs:ℕ):ℝ)^2=(x i:ℝ)^2 := by
      exact natAbs_sq (x i)
    rw [hh]
    simpa [cost,h] using hv

#print axioms norm_sq_displacement
#print axioms unit_persists
#print axioms optimal_diameter_integral

end W57.RhombicShear
