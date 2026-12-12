import SpanBasis

/-! Integer coordinate checks for the archived rank-free ten-class router.
All conversions from stored integer identities to real span inclusions are
independent of any particular triangulation. -/
namespace W160SpanIntegers
open scoped BigOperators
open W160ClosedMesh W160SpanBasis

variable {X I K F : Type*} [Fintype X] [Fintype I] [Fintype K] [Fintype F]

noncomputable def point (v : X → ℤ) : X → ℝ := fun x => (v x : ℝ)
def dot (v r : X → ℤ) : ℤ := ∑ x, v x * r x

theorem real_dot (v r : X → ℤ) : form (point r) (point v) = (dot v r : ℝ) := by
  change (∑ x, (v x : ℝ) * (r x : ℝ)) = ((∑ x, v x * r x : ℤ) : ℝ)
  simp only [Int.cast_sum, Int.cast_mul]

omit [Fintype X] in
/-- A positive-denominator integer expansion yields membership in the real
span of its generators. -/
theorem in_span (v : X → ℤ) (b : I → X → ℤ) (d : ℕ) (q : I → ℤ)
    (hd : 0 < d) (eqn : ∀ x, (d : ℤ)*v x = ∑ i, q i*b i x) :
    point v ∈ Submodule.span ℝ (Set.range fun i => point (b i)) := by
  let P := Submodule.span ℝ (Set.range fun i => point (b i))
  have mem : (∑ i, ((q i : ℝ) / d) • point (b i)) ∈ P :=
    P.sum_mem fun i _ => P.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have he : (∑ i, ((q i : ℝ) / d) • point (b i)) = point v := by
    funext x
    have h : (d : ℝ)*(v x : ℝ) = ∑ i, (q i : ℝ)*(b i x : ℝ) := by exact_mod_cast eqn x
    have hD : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, point]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, div_eq_iff hD, ← h, mul_comm]
  exact he ▸ mem

omit [Fintype X] in
/-- A parent generator as an explicit apex coefficient plus a vector in the
child's real span, as supplied by every child matrix. -/
theorem apex_coordinates (v a : X → ℤ) (b : I → X → ℤ) (d : ℕ) (m : ℤ) (q : I → ℤ)
    (hd : 0 < d) (eqn : ∀ x, (d : ℤ)*v x = m*a x + ∑ i, q i*b i x) :
    ∃ t : ℝ, ∃ z ∈ Submodule.span ℝ (Set.range fun i => point (b i)),
      point v = t • point a + z := by
  let P := Submodule.span ℝ (Set.range fun i => point (b i))
  let z : X → ℝ := ∑ i, ((q i : ℝ)/d) • point (b i)
  have hz : z ∈ P := P.sum_mem fun i _ =>
    P.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  refine ⟨(m : ℝ)/d,z,hz,?_⟩
  funext x
  have h : (d : ℝ)*(v x : ℝ) = (m : ℝ)*(a x : ℝ) + ∑ i, (q i : ℝ)*(b i x : ℝ) := by
    exact_mod_cast eqn x
  have hD : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, point]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, ← add_div, eq_div_iff hD, ← h, mul_comm]

omit [Fintype I] in
/-- Checking an identity at the finite generators gives its corresponding
global-facet decomposition on the entire real span. -/
theorem dual_on_span (b : I → X → ℤ) (r : X → ℤ) (f : F → X → ℤ)
    (d : ℕ) (q : F → ℕ) (hd : 0 < d)
    (eqn : ∀ i, (d : ℤ)*dot (b i) r = ∑ j, (q j : ℤ)*dot (b i) (f j))
    (w : X → ℝ) (hw : w ∈ Submodule.span ℝ (Set.range fun i => point (b i))) :
    row w (point r) = ∑ j, ((q j : ℝ)/d) * row w (point (f j)) := by
  let L := form (point r)
  let R : (X → ℝ) →ₗ[ℝ] ℝ := ∑ j, ((q j : ℝ)/d) • form (point (f j))
  have he (v : X → ℝ) : R v = ∑ j, ((q j : ℝ)/d) * form (point (f j)) v := by
    simp only [R, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have ht i : L (point (b i)) = R (point (b i)) := by
    rw [he]
    change form (point r) (point (b i)) = _
    simp_rw [real_dot, div_mul_eq_mul_div]
    rw [← Finset.sum_div, eq_div_iff (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0)]
    have h : (d : ℝ)*(dot (b i) r : ℝ) = ∑ j, (q j : ℝ)*(dot (b i) (f j) : ℝ) := by
      exact_mod_cast eqn i
    linarith only [h]
  exact (measurements (fun i => point (b i)) L R ht w hw).trans (he w)

end W160SpanIntegers
