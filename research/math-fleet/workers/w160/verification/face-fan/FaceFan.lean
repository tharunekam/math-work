import ClosedMesh

/-! One homogeneous step in a fan decomposition of a polyhedral cone.
Only the finitely many facet values and nonnegative row decompositions are
used. The remainder may vanish, in which case it is also a valid child point. -/
namespace W160FaceFan

open scoped BigOperators
open W160ClosedMesh

variable {X H F : Type*} [Fintype X] [Fintype F]

theorem row_sub_scaled (w v r : X → ℝ) (t : ℝ) :
    row (fun i => w i - t * v i) r = row w r - t * row v r := by
  unfold row
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- For a point and an apex in a node, select a positive-apex facet and a
nonnegative apex coefficient. Subtracting that multiple gives a feasible
point on the selected facet. -/
theorem ray (rows : H → X → ℝ) (facet : F → H) (w apex : X → ℝ)
    (hw : ∀ h, 0 ≤ row w (rows h)) (ha : ∀ h, 0 ≤ row apex (rows h))
    (live : ∃ f, 0 < row apex (rows (facet f)))
    (coef : H → F → ℝ) (nonneg : ∀ h f, 0 ≤ coef h f)
    (dual : ∀ h, row w (rows h) = ∑ f, coef h f * row w (rows (facet f)))
    (dualA : ∀ h, row apex (rows h) = ∑ f, coef h f * row apex (rows (facet f))) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ f : F, 0 < row apex (rows (facet f)) ∧
      row (fun i => w i - t * apex i) (rows (facet f)) = 0 ∧
      ∀ h, 0 ≤ row (fun i => w i - t * apex i) (rows h) := by
  classical
  let A : F → ℝ := fun f => row apex (rows (facet f))
  let B : F → ℝ := fun f => row w (rows (facet f))
  let pos := Finset.univ.filter (fun f => 0 < A f)
  have hp : pos.Nonempty := by
    obtain ⟨f, h⟩ := live
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, h⟩⟩
  obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image pos (fun j => B j / A j) hp
  have hA : 0 < A f := (Finset.mem_filter.mp hf).2
  let t := B f / A f
  have ht : 0 ≤ t := div_nonneg (hw _) hA.le
  have hface (j : F) : 0 ≤ B j - t * A j := by
    by_cases hj : 0 < A j
    · exact sub_nonneg.mpr ((le_div_iff₀ hj).mp
        (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)))
    · have h0 : A j = 0 := le_antisymm (le_of_not_gt hj) (ha _)
      rw [h0, mul_zero, sub_zero]
      exact hw _
  refine ⟨t, ht, f, hA, ?_, ?_⟩
  · rw [row_sub_scaled]
    change B f - (B f / A f) * A f = 0
    rw [div_mul_cancel₀ _ hA.ne', sub_self]
  · intro h
    rw [row_sub_scaled, dual h, dualA h, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg
    intro j _
    have hz := mul_nonneg (nonneg h j) (hface j)
    change 0 ≤ coef h j * (B j - t * A j) at hz
    change 0 ≤ coef h j * B j - t * (coef h j * A j)
    linarith only [hz]

/-- A finite nonnegative combination recorded in vertex order. -/
inductive Cone (X : Type*) : List (X → ℝ) → (X → ℝ) → Prop where
  | nil : Cone X [] (fun _ => 0)
  | cons {vs : List (X → ℝ)} {z : X → ℝ} (v : X → ℝ) (t : ℝ)
      (ht : 0 ≤ t) (hz : Cone X vs z) :
      Cone X (v :: vs) (fun i => t * v i + z i)

/-- A complete internal-node routing rule. The child-span hypothesis is the
finite rank test: the child is contained in the kernel and has codimension one
in the parent. The cone proof produced here includes an actual child simplex
and its nonnegative coefficients. -/
theorem branch (rows : H → X → ℝ) (facet : F → H) (P : Submodule ℝ (X → ℝ))
    (child : F → Submodule ℝ (X → ℝ)) (apex : X → ℝ)
    (haP : apex ∈ P) (ha : ∀ h, 0 ≤ row apex (rows h))
    (live : ∃ f, 0 < row apex (rows (facet f)))
    (coef : H → F → ℝ) (nonneg : ∀ h f, 0 ≤ coef h f)
    (dual : ∀ u ∈ P, ∀ h, row u (rows h) = ∑ f, coef h f * row u (rows (facet f)))
    (ker : ∀ f, 0 < row apex (rows (facet f)) → ∀ u ∈ P,
      row u (rows (facet f)) = 0 → u ∈ child f)
    (family : F → List (X → ℝ) → Prop)
    (covered : ∀ f, 0 < row apex (rows (facet f)) → ∀ u ∈ child f,
      (∀ h, 0 ≤ row u (rows h)) → ∃ vs, family f vs ∧ Cone X vs u)
    (w : X → ℝ) (hwP : w ∈ P) (hw : ∀ h, 0 ≤ row w (rows h)) :
    ∃ f vs, family f vs ∧ Cone X (apex :: vs) w := by
  obtain ⟨t, ht, f, hf, hzero, hrows⟩ := ray rows facet w apex hw ha live coef nonneg
    (dual w hwP) (dual apex haP)
  let z : X → ℝ := fun i => w i - t * apex i
  have hzP : z ∈ P := P.sub_mem hwP (P.smul_mem t haP)
  obtain ⟨vs, hv, hcone⟩ := covered f hf z (ker f hf z hzP hzero) hrows
  have he : (fun i => t * apex i + z i) = w := by
    funext i
    dsimp [z]
    ring
  exact ⟨f, vs, hv, he ▸ Cone.cons (X := X) (z := z) apex t ht hcone⟩

end W160FaceFan
