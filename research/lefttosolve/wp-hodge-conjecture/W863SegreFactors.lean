import W863SegreProduct

/-! A nonzero tensor belongs to the Segre cone of two specified vector spaces
exactly when all two-by-two minors vanish, its columns lie in the first space,
and its rows lie in the second. The proof constructs the factors at a nonzero
pivot entry; it includes subspaces of dimension zero. -/

namespace W863SegreFactors

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863SegreCalculus

variable {a b : ℕ}

def entry (u : Coordinates (dim a b)) (i : Fin (a + 1)) (j : Fin (b + 1)) : ℂ :=
  u (index a b (i, j))

def col (u : Coordinates (dim a b)) (j : Fin (b + 1)) : Coordinates a := fun i => entry u i j

def row (u : Coordinates (dim a b)) (i : Fin (a + 1)) : Coordinates b := fun j => entry u i j

def rankOneEquations (u : Coordinates (dim a b)) : Prop :=
  ∀ (i i' : Fin (a + 1)) (j j' : Fin (b + 1)),
    entry u i j * entry u i' j' = entry u i j' * entry u i' j

theorem tensor_minor (z : Coordinates a) (w : Coordinates b) : rankOneEquations (tensor z w) := by
  intro i i' j j'
  simp only [entry, tensor_apply]
  ring

theorem tensor_col (z : Coordinates a) (w : Coordinates b) (j : Fin (b + 1)) :
    col (tensor z w) j = w j • z := by
  funext i
  exact (tensor_apply z w i j).trans (mul_comm _ _)

theorem tensor_row (z : Coordinates a) (w : Coordinates b) (i : Fin (a + 1)) :
    row (tensor z w) i = z i • w :=
  funext (tensor_apply z w i)

theorem exists_pivot (u : Coordinates (dim a b)) (hu : u ≠ 0) :
    ∃ (i : Fin (a + 1)) (j : Fin (b + 1)), entry u i j ≠ 0 := by
  by_contra! h
  apply hu
  funext k
  obtain ⟨⟨i, j⟩, rfl⟩ := (index a b).surjective k
  exact h i j

theorem factors_iff (W : Submodule ℂ (Coordinates a)) (V : Submodule ℂ (Coordinates b))
    (u : Coordinates (dim a b)) (hu : u ≠ 0) :
    (∃ z ∈ W, z ≠ 0 ∧ ∃ w ∈ V, w ≠ 0 ∧ tensor z w = u) ↔
      rankOneEquations u ∧ (∀ j, col u j ∈ W) ∧ ∀ i, row u i ∈ V := by
  constructor
  · rintro ⟨z, hzW, _, w, hwV, _, rfl⟩
    refine ⟨tensor_minor z w, fun j => ?_, fun i => ?_⟩
    · rw [tensor_col]
      exact W.smul_mem _ hzW
    · rw [tensor_row]
      exact V.smul_mem _ hwV
  · rintro ⟨hm, hW, hV⟩
    obtain ⟨i₀, j₀, h₀⟩ := exists_pivot u hu
    let q := entry u i₀ j₀
    let z := col u j₀
    let w := q⁻¹ • row u i₀
    have hz : z ≠ 0 := fun he => h₀ (congrFun he i₀)
    have tensor_eq : tensor z w = u := by
      funext k
      obtain ⟨⟨i, j⟩, rfl⟩ := (index a b).surjective k
      rw [tensor_apply]
      change entry u i j₀ * (q⁻¹ * entry u i₀ j) = entry u i j
      calc
        _ = (entry u i j₀ * entry u i₀ j) / q := by rw [div_eq_mul_inv]; ring
        _ = _ := (div_eq_iff h₀).mpr (hm i i₀ j j₀).symm
    have hw : w ≠ 0 := by
      intro he
      apply hu
      rw [← tensor_eq, he]
      funext k
      simp [tensor]
    exact ⟨z, hW j₀, hz, w, V.smul_mem _ (hV i₀), hw, tensor_eq⟩

end W863SegreFactors
