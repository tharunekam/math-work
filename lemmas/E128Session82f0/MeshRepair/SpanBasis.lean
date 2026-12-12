import FaceFan

/-! The only linear algebra needed by the homogeneous fan descent: a
nonzero facet annihilates the child basis, and the parent basis lies in the
sum of the apex line and the child span. -/
namespace W160SpanBasis
open scoped BigOperators
open W160ClosedMesh

variable {E X I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype X]

/-- If all basis vectors have an apex-plus-child decomposition, so does
every vector in their span. The coefficients of the child vector may have
either sign. -/
theorem apex_plus_child (b : I → E) (a : E) (Q : Submodule ℝ E)
    (test : ∀ i, ∃ t : ℝ, ∃ z ∈ Q, b i = t • a + z) :
    ∀ w ∈ Submodule.span ℝ (Set.range b), ∃ t : ℝ, ∃ z ∈ Q, w = t • a + z := by
  let U : Submodule ℝ E :=
    { carrier := {w | ∃ t : ℝ, ∃ z ∈ Q, w = t • a + z}
      zero_mem' := ⟨0, 0, Q.zero_mem, by simp⟩
      add_mem' := by
        rintro x y ⟨s,u,hu,rfl⟩ ⟨t,v,hv,rfl⟩
        refine ⟨s+t,u+v,Q.add_mem hu hv,?_⟩
        rw [add_smul]
        abel
      smul_mem' := by
        rintro t x ⟨s,u,hu,rfl⟩
        exact ⟨t*s,t • u,Q.smul_mem t hu, by rw [smul_add, smul_smul]⟩ }
  have hspan : Submodule.span ℝ (Set.range b) ≤ U :=
    Submodule.span_le.mpr (by rintro x ⟨i,rfl⟩; exact test i)
  exact fun w hw => hspan hw

/-- Rank-free form of the kernel hypothesis in W160FaceFan.branch. -/
theorem child_kernel (b : I → E) (a : E) (Q : Submodule ℝ E) (L : E →ₗ[ℝ] ℝ)
    (not_zero : L a ≠ 0) (child : ∀ z ∈ Q, L z = 0)
    (test : ∀ i, ∃ t : ℝ, ∃ z ∈ Q, b i = t • a + z)
    (w : E) (hw : w ∈ Submodule.span ℝ (Set.range b)) (hzero : L w = 0) : w ∈ Q := by
  obtain ⟨t,z,hz,he⟩ := apex_plus_child b a Q test w hw
  have hp : t * L a = 0 := by simpa [he, child z hz, smul_eq_mul] using hzero
  have ht : t = 0 := (mul_eq_zero.mp hp).resolve_right not_zero
  rw [he, ht, zero_smul, zero_add]
  exact hz

/-- Equality of two linear measurements need only be checked at the supplied
generators. This turns every integer dual test on vertices into an identity
on the whole real span. -/
theorem measurements {M : Type*} [AddCommGroup M] [Module ℝ M] (b : I → E)
    (L R : E →ₗ[ℝ] M) (test : ∀ i, L (b i) = R (b i))
    (w : E) (hw : w ∈ Submodule.span ℝ (Set.range b)) : L w = R w := by
  have hs : Submodule.span ℝ (Set.range b) ≤ LinearMap.ker (L - R) :=
    Submodule.span_le.mpr (by
      rintro v ⟨i,rfl⟩
      change L (b i) - R (b i) = 0
      exact sub_eq_zero.mpr (test i))
  exact sub_eq_zero.mp (show L w - R w = 0 from hs hw)

/-- A facet row as a real linear functional. -/
noncomputable def form (r : X → ℝ) : (X → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun w => row w r
  map_add' := by
    intro x y
    unfold row
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro t w
    change (∑ i, (t * w i) * r i) = t * ∑ i, w i * r i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The span of a finite list of generators consists of their linear
combinations, without a linear-independence assumption. -/
theorem expansion {K : Type*} [Fintype K] (b : K → E)
    (w : E) (hw : w ∈ Submodule.span ℝ (Set.range b)) :
    ∃ c : K → ℝ, (∑ i, c i • b i) = w := by
  classical
  let U : Submodule ℝ E :=
    { carrier := {x | ∃ c : K → ℝ, (∑ i, c i • b i) = x}
      zero_mem' := ⟨fun _ => 0, by simp⟩
      add_mem' := by
        rintro x y ⟨c,rfl⟩ ⟨d,rfl⟩
        exact ⟨fun i => c i + d i, by simp only [add_smul, Finset.sum_add_distrib]⟩
      smul_mem' := by
        rintro t x ⟨c,rfl⟩
        exact ⟨fun i => t*c i, by simp only [Finset.smul_sum, smul_smul]⟩ }
  have hs : Submodule.span ℝ (Set.range b) ≤ U := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    refine ⟨fun j => if j=i then 1 else 0, ?_⟩
    simp [ite_smul])
  exact hs hw

omit [Fintype X] in
theorem cone_of_coefficients {n : ℕ} (b : Fin n → X → ℝ) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) :
    W160FaceFan.Cone X (List.ofFn b) (∑ i, c i • b i) := by
  induction n with
  | zero =>
    have zero_sum : (∑ i : Fin 0, c i • b i) = (fun _ : X => (0 : ℝ)) := by
      funext x
      simp
    rw [zero_sum, List.ofFn_zero]
    exact W160FaceFan.Cone.nil
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    exact W160FaceFan.Cone.cons (X := X) (b 0) (c 0) (hc 0)
      (ih (fun i => b i.succ) (fun i => c i.succ) (fun i => hc i.succ))

omit [Fintype X] in
/-- The opposite-facet tests on a simplex leaf certify the signs of all
coefficients of every feasible weight in its span. -/
theorem simplex_leaf {n : ℕ} (b : Fin n → X → ℝ) (L : Fin n → (X → ℝ) →ₗ[ℝ] ℝ)
    (diagonal : ∀ i, 0 < L i (b i)) (off : ∀ i j, j ≠ i → L i (b j) = 0)
    (w : X → ℝ) (hw : w ∈ Submodule.span ℝ (Set.range b)) (valid : ∀ i, 0 ≤ L i w) :
    W160FaceFan.Cone X (List.ofFn b) w := by
  classical
  obtain ⟨c, h⟩ := expansion b w hw
  have hnon (i : Fin n) : 0 ≤ c i := by
    have he : L i w = c i * L i (b i) := by
      rw [← h, map_sum]
      simp only [map_smul, smul_eq_mul]
      apply Finset.sum_eq_single i
      · intro j _ hji
        rw [off i j hji, mul_zero]
      · simp
    have hn := valid i
    rw [he] at hn
    exact nonneg_of_mul_nonneg_left hn (diagonal i)
  exact h ▸ cone_of_coefficients b c hnon

end W160SpanBasis
