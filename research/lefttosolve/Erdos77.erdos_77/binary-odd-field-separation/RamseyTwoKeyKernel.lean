import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel

namespace RamseyTwoKeyKernel

variable {F X Y A D : Type*} [Field F]

/-- In characteristic two subtraction is the bitwise addition used to join
the two keyed tables. The kernel calculation works over every field. -/
def difference (a : X → A) (d : Y → D) :
    ((X → D → F) × (A → Y → F)) →ₗ[F] (X → Y → F) where
  toFun p x y := p.1 x (d y) - p.2 (a x) y
  map_add' p q := by
    funext x y
    change (p.1 x (d y)+q.1 x (d y))-(p.2 (a x) y+q.2 (a x) y) =
      (p.1 x (d y)-p.2 (a x) y)+(q.1 x (d y)-q.2 (a x) y)
    abel
  map_smul' c p := by
    funext x y
    exact (smul_sub c (p.1 x (d y)) (p.2 (a x) y)).symm

/-- A zero output is specified by a single scalar for each occupied key
pair. The assumptions provide a representative full position for each key. -/
def keyKernelEquiv (a : X → A) (d : Y → D) (x₀ : A → X) (y₀ : D → Y)
    (ha : ∀ i, a (x₀ i)=i) (hd : ∀ j, d (y₀ j)=j) :
    (A → D → F) ≃ₗ[F] LinearMap.ker (difference (F := F) a d) where
  toFun z := ⟨(fun x j => z (a x) j, fun i y => z i (d y)), by
    funext x y
    exact sub_self _⟩
  invFun p i j := p.val.1 (x₀ i) j
  left_inv z := by
    funext i j
    exact congrArg (fun k => z k j) (ha i)
  right_inv p := by
    have agrees (x : X) (y : Y) : p.val.1 x (d y) = p.val.2 (a x) y := by
      have h : difference (F := F) a d p.val = 0 := p.property
      exact sub_eq_zero.mp (congrFun (congrFun h x) y)
    apply Subtype.ext
    apply Prod.ext
    · funext x j
      calc
        p.val.1 (x₀ (a x)) j = p.val.2 (a x) (y₀ j) := by
          simpa only [hd, ha] using agrees (x₀ (a x)) (y₀ j)
        _ = p.val.1 x j := by simpa only [hd] using (agrees x (y₀ j)).symm
    · funext i y
      simpa only [ha] using agrees (x₀ i) y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem table_dimension (I J : Type*) [Fintype I] [Fintype J] :
    Module.finrank F (I → J → F) = Fintype.card I * Fintype.card J := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_pi, nsmul_eq_mul]

/-- Exact codimension identity for the image of two finite overlapping bit
tables, counted using the two lists' numbers of distinct keys. -/
theorem image_dimension [Fintype X] [Fintype Y] [Fintype A] [Fintype D]
    (a : X → A) (d : Y → D) (x₀ : A → X) (y₀ : D → Y)
    (ha : ∀ i, a (x₀ i)=i) (hd : ∀ j, d (y₀ j)=j) :
    Module.finrank F (LinearMap.range (difference (F := F) a d)) +
        Fintype.card A * Fintype.card D =
      Fintype.card X * Fintype.card D + Fintype.card A * Fintype.card Y := by
  have h := (difference (F := F) a d).finrank_range_add_finrank_ker
  rw [← (keyKernelEquiv (F := F) a d x₀ y₀ ha hd).finrank_eq, Module.finrank_prod] at h
  simpa only [table_dimension] using h

end RamseyTwoKeyKernel

#print axioms RamseyTwoKeyKernel.keyKernelEquiv
#print axioms RamseyTwoKeyKernel.image_dimension
