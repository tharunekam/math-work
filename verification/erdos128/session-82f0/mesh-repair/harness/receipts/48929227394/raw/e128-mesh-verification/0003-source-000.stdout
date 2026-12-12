import Mathlib

/-! Finite closed unions of polyhedral cones in barycentric coordinates.
The boundary argument works over an arbitrary finite family of systems; the
rows in a given system can even be infinite. -/
namespace W160ClosedMesh

open scoped BigOperators

variable {I D J : Type*} [Fintype I] [Nonempty I] [Fintype D]

noncomputable def row (a v : I → ℝ) : ℝ := ∑ i, a i * v i

def Inside (A : D → J → I → ℝ) (d : D) (a : I → ℝ) : Prop :=
  ∀ j, 0 ≤ row a (A d j)

private theorem common_scale (u v : D → ℝ) (neg : ∀ d, u d < 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ d, t * u d + v d < 0 := by
  classical
  let z : D → ℝ := fun d => (|v d| + 1) / (-u d)
  have hz (d : D) : 0 ≤ z d :=
    div_nonneg (by positivity) (neg_nonneg.mpr (neg d).le)
  have hs : 0 ≤ ∑ d, z d := Finset.sum_nonneg fun d _ => hz d
  refine ⟨1 + ∑ d, z d, by linarith, ?_⟩
  intro d
  have hd : z d ≤ ∑ e, z e :=
    Finset.single_le_sum (fun e _ => hz e) (Finset.mem_univ d)
  have hz' : z d ≤ 1 + ∑ e, z e := by linarith
  have h := (div_le_iff₀ (neg_pos.mpr (neg d))).mp hz'
  linarith only [h, le_abs_self (v d)]

/-- A finite union of systems of homogeneous weak inequalities which covers
all strictly positive barycentric coordinates also covers their boundary. -/
theorem boundary (A : D → J → I → ℝ)
    (cover : ∀ b : I → ℝ, (∀ i, 0 < b i) → (∑ i, b i) = 1 → ∃ d, Inside A d b)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) : ∃ d, Inside A d a := by
  classical
  by_contra bad
  have misses : ∀ d, ∃ j, row a (A d j) < 0 := by
    intro d
    by_contra! h
    exact bad ⟨d, h⟩
  choose j hj using misses
  obtain ⟨t, ht, hn⟩ := common_scale (fun d => row a (A d (j d)))
    (fun d => ∑ i, A d (j d) i) hj
  let b : I → ℝ := fun i => t * a i + 1
  have hb (i : I) : 0 < b i := by
    dsimp [b]
    linarith only [mul_nonneg ht.le (ha i)]
  let M : ℝ := ∑ i, b i
  have hM : 0 < M := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  let c : I → ℝ := fun i => M⁻¹ * b i
  have hc (i : I) : 0 < c i := mul_pos (inv_pos.mpr hM) (hb i)
  have h1 : (∑ i, c i) = 1 := by
    change (∑ i, M⁻¹ * b i) = 1
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hM.ne'
  obtain ⟨d, hd⟩ := cover c hc h1
  let v : I → ℝ := A d (j d)
  have he : row c v = M⁻¹ * (t * row a v + ∑ i, v i) := by
    unfold row
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [c, b]
    ring
  have hlt : row c v < 0 := he.trans_lt (mul_neg_of_pos_of_neg (inv_pos.mpr hM) (hn d))
  exact (not_lt_of_ge (hd (j d))) hlt

omit [Nonempty I] in
/-- A facet which is weakly negative on all source vertices and strictly
negative at one of them excludes the relative interior of their simplex. -/
theorem strict_row (a v : I → ℝ) (ha : ∀ i, 0 < a i)
    (hv : ∀ i, v i ≤ 0) (hs : ∃ i, v i < 0) : row a v < 0 := by
  obtain ⟨i, hi⟩ := hs
  have hn (j : I) : 0 ≤ -(a j * v j) := neg_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos (ha j).le (hv j))
  have hle : -(a i * v i) ≤ ∑ j, -(a j * v j) :=
    Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  have hp : a i * v i < 0 := mul_neg_of_pos_of_neg (ha i) hi
  rw [Finset.sum_neg_distrib] at hle
  unfold row
  linarith

/-- Transfer from a mesh to a selected collection of donor cells. Each
omitted cell has one signed facet. Boundary points may lie on omitted cells
as well, and still have at least one selected donor. -/
theorem selected (A : D → J → I → ℝ) (keep : D → Prop)
    (mesh : ∀ a : I → ℝ, (∀ i, 0 < a i) → (∑ i, a i) = 1 → ∃ d, Inside A d a)
    (sep : ∀ d, ¬keep d → ∃ j, (∀ i, A d j i ≤ 0) ∧ ∃ i, A d j i < 0)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) : ∃ d, keep d ∧ Inside A d a := by
  classical
  have h := boundary (D := {d // keep d}) (fun d => A d.val) (by
    intro c hc h1
    obtain ⟨d, hd⟩ := mesh c hc h1
    have hk : keep d := by
      by_contra hbad
      obtain ⟨j, hall, hone⟩ := sep d hbad
      exact (not_lt_of_ge (hd j)) (strict_row c _ hc hall hone)
    exact ⟨⟨d, hk⟩, hd⟩) a ha
  obtain ⟨d, hd⟩ := h
  exact ⟨d.val, d.property, hd⟩

end W160ClosedMesh
