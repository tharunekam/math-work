namespace MathFleetVegaAutomorphisms

open scoped BigOperators
abbrev V := MathFleetVegaStructure.V

def leftMap (k : Fin 4) (p : Fin 8) : Fin 8 :=
  if k.val < 2 then p else ![5, 4, 3, 2, 1, 0, 7, 6] p

def rightMap (k : Fin 4) (p : Fin 8) : Fin 8 :=
  match k.val with
  | 0 => p
  | 1 => ![3, 4, 5, 0, 1, 2, 7, 6] p
  | 2 => ![1, 0, 5, 4, 3, 2, 7, 6] p
  | _ => ![4, 3, 2, 1, 0, 5, 6, 7] p

def transform (k : Fin 4) : V → V
  | Sum.inl p => Sum.inl (leftMap k p)
  | Sum.inr p => Sum.inr (rightMap k p)

@[simp] theorem transform_twice : ∀ k : Fin 4, ∀ v : V,
    transform k (transform k v) = v := by decide

def equiv (k : Fin 4) : V ≃ V where
  toFun := transform k
  invFun := transform k
  left_inv := transform_twice k
  right_inv := transform_twice k

@[simp] theorem equiv_apply (k : Fin 4) (v : V) :
    equiv k v = transform k v := rfl

@[simp] theorem equiv_symm_apply (k : Fin 4) (v : V) :
    (equiv k).symm v = transform k v := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem preserves_adjacency : ∀ k : Fin 4, ∀ u v : V,
    MathFleetVegaStructure.adj (transform k u) (transform k v) ↔
      MathFleetVegaStructure.adj u v := by
  decide

theorem sum_transform (k : Fin 4) (f : V → ℝ) :
    (∑ v : V, f (transform k v)) = ∑ v : V, f v := by
  simpa only [equiv_apply] using (equiv k).sum_comp f

theorem groupMass_transform {K : Type*} [DecidableEq K]
    (g : V → K) (w : V → ℝ) (k : Fin 4) (i : K) :
    MathFleetCapacityProfiles.groupMass (fun v => g (transform k v)) w i =
      MathFleetCapacityProfiles.groupMass g (fun v => w (transform k v)) i := by
  classical
  unfold MathFleetCapacityProfiles.groupMass
  have h := (equiv k).sum_comp
    (fun v : V => if g v = i then w (transform k v) else 0)
  simpa only [equiv_apply, transform_twice] using h

theorem covers_transformed_label {K : Type*}
    (g : V → K) (E : K → K → Prop)
    (hcover : ∀ u v : V, MathFleetVegaStructure.adj u v → E (g u) (g v))
    (k : Fin 4) :
    ∀ u v : V, MathFleetVegaStructure.adj u v →
      E (g (transform k u)) (g (transform k v)) := by
  intro u v huv
  exact hcover _ _ ((preserves_adjacency k u v).mpr huv)

theorem orderedEnergy_transform (k : Fin 4) (f : V → ℝ) :
    MathFleetCapacityProfiles.orderedEnergy MathFleetVegaStructure.adj
        (fun v => f (transform k v)) =
      MathFleetCapacityProfiles.orderedEnergy MathFleetVegaStructure.adj f := by
  classical
  unfold MathFleetCapacityProfiles.orderedEnergy
  have inner (x : V) :
      (∑ y : V, if MathFleetVegaStructure.adj x y then
          f (transform k x) * f (transform k y) else 0) =
        ∑ y : V, if MathFleetVegaStructure.adj (transform k x) y then
          f (transform k x) * f y else 0 := by
    have h := (equiv k).sum_comp
      (fun y : V => if MathFleetVegaStructure.adj (transform k x) y then
        f (transform k x) * f y else 0)
    simpa only [equiv_apply, preserves_adjacency] using h
  calc
    (∑ x : V, ∑ y : V, if MathFleetVegaStructure.adj x y then
      f (transform k x) * f (transform k y) else 0) =
        ∑ x : V, ∑ y : V, if MathFleetVegaStructure.adj (transform k x) y then
          f (transform k x) * f y else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      exact inner x
    _ = ∑ x : V, ∑ y : V, if MathFleetVegaStructure.adj x y then
        f x * f y else 0 := by
      refine Fintype.sum_equiv (equiv k) _ _ ?_
      intro x
      apply Finset.sum_congr rfl
      intro y _
      by_cases hxy : MathFleetVegaStructure.adj (transform k x) y
      · simp only [equiv_apply, if_pos hxy]
      · simp only [equiv_apply, if_neg hxy]

theorem fractional_half_transport
    (w f : V → ℝ) (k : Fin 4)
    (hf : ∀ v : V, 0 ≤ f v ∧ f v ≤ w (transform k v))
    (hs : (∑ v : V, f v) = 1 / 2)
    (hc : MathFleetCapacityProfiles.orderedEnergy MathFleetVegaStructure.adj f ≤ 1 / 25) :
    (∀ v : V, 0 ≤ f (transform k v) ∧ f (transform k v) ≤ w v) ∧
    (∑ v : V, f (transform k v)) = 1 / 2 ∧
    MathFleetCapacityProfiles.orderedEnergy MathFleetVegaStructure.adj
      (fun v => f (transform k v)) ≤ 1 / 25 := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    simpa only [transform_twice] using hf (transform k v)
  · simpa only [sum_transform] using hs
  · simpa only [orderedEnergy_transform] using hc

end MathFleetVegaAutomorphisms
