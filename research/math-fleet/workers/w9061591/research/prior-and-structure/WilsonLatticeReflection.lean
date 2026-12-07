import WilsonOrderedProduct
import WilsonSiteTranslations

namespace W9061591.WilsonReflection
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy WilsonOrdered
open scoped BigOperators

def reflected {l : ℕ+} (t : Axis) (x : Site l) : Site l :=
  fun i => if i=t then -x i else x i

theorem reflected_twice {l : ℕ+} (t : Axis) (x : Site l) : reflected t (reflected t x) = x := by
  ext i
  by_cases h : i=t <;> simp [reflected,h]

theorem reflected_spatial {l : ℕ+} (t i : Axis) (hi : i ≠ t) (x : Site l) :
    reflected t (x+Pi.single i 1) = reflected t x + Pi.single i 1 := by
  ext k
  by_cases hk : k=t
  · subst k
    simp [reflected,Pi.single_eq_of_ne hi.symm]
  · simp [reflected,hk]

theorem reflected_time {l : ℕ+} (t : Axis) (x : Site l) :
    reflected t (x+Pi.single t 1) = reflected t x - Pi.single t 1 := by
  ext k
  by_cases hk : k=t
  · subst k
    simp [reflected]
    <;> abel
  · simp [reflected,hk,Pi.single_eq_of_ne hk]

def corner {l : ℕ+} (t : Axis) (x : Site l) := reflected t x - Pi.single t 1

theorem corner_spatial {l : ℕ+} (t i : Axis) (hi : i ≠ t) (x : Site l) :
    corner t (x+Pi.single i 1) = corner t x + Pi.single i 1 := by
  rw [corner,reflected_spatial t i hi,corner]
  abel

theorem corner_time {l : ℕ+} (t : Axis) (x : Site l) : corner t x + Pi.single t 1 = reflected t x := by
  simp [corner]

theorem corner_twice {l : ℕ+} (t : Axis) (x : Site l) : corner t (corner t x) = x := by
  ext k
  by_cases h : k=t
  · subst k
    simp [corner,reflected]
    <;> abel
  · simp [corner,reflected,h,Pi.single_eq_of_ne h]

def reflectConfig {g : GaugeGroup} {l : ℕ+} (t : Axis) (U : Configuration g l) : Configuration g l :=
  fun k => if k.2=t then (U (corner t k.1,t))⁻¹ else U (reflected t k.1,k.2)

theorem reflectConfig_twice {g : GaugeGroup} {l : ℕ+} (t : Axis) (U : Configuration g l) :
    reflectConfig t (reflectConfig t U) = U := by
  funext ⟨x,i⟩
  by_cases h : i=t
  · subst i
    simp [reflectConfig,corner_twice]
  · simp [reflectConfig,h,reflected_twice]

theorem spatial_plaquette {g : GaugeGroup} {l : ℕ+} (t i j : Axis)
    (hi : i ≠ t) (hj : j ≠ t) (U : Configuration g l) (x : Site l) :
    plaquette (reflectConfig t U) x i j = plaquette U (reflected t x) i j := by
  simp only [plaquette,reflectConfig,if_neg hi,if_neg hj,reflected_spatial t i hi,reflected_spatial t j hj]

theorem temporal_plaquette {g : GaugeGroup} {l : ℕ+} (t i : Axis)
    (hi : i ≠ t) (U : Configuration g l) (x : Site l) :
    plaquette (reflectConfig t U) x i t =
      (U (corner t x,t))⁻¹ * (plaquette U (corner t x) i t)⁻¹ * U (corner t x,t) := by
  simp only [plaquette,reflectConfig,if_neg hi,if_pos rfl,reflected_time,corner_spatial t i hi,corner_time]
  dsimp only [corner]
  group

theorem swap_plaquette {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) (x : Site l) (i j : Axis) :
    plaquette U x j i = (plaquette U x i j)⁻¹ := by
  unfold plaquette
  group

theorem temporal_action {g : GaugeGroup} {l : ℕ+} (t i : Axis)
    (hi : i ≠ t) (U : Configuration g l) (x : Site l) :
    action (plaquette (reflectConfig t U) x i t) = action (plaquette U (corner t x) i t) := by
  rw [temporal_plaquette t i hi]
  simpa only [inv_inv,action_inverse] using
    action_conjugation (U (corner t x,t))⁻¹ (plaquette U (corner t x) i t)⁻¹

def cell {l : ℕ+} (t : Axis) (p : Site l × Directions) : Site l × Directions :=
  (if p.2.1.1=t ∨ p.2.1.2=t then corner t p.1 else reflected t p.1,p.2)

theorem cell_twice {l : ℕ+} (t : Axis) (p : Site l × Directions) : cell t (cell t p) = p := by
  rcases p with ⟨x,d⟩
  by_cases h : d.1.1=t ∨ d.1.2=t <;> simp [cell,h,corner_twice,reflected_twice]

theorem cell_action {g : GaugeGroup} {l : ℕ+} (t : Axis) (U : Configuration g l) (p : Site l × Directions) :
    action (plaquette (reflectConfig t U) p.1 p.2.1.1 p.2.1.2) =
      action (plaquette U (cell t p).1 p.2.1.1 p.2.1.2) := by
  rcases p with ⟨x,⟨⟨i,j⟩,hij⟩⟩
  change i<j at hij
  dsimp only [cell]
  by_cases hi : i=t
  · subst i
    have hj : j ≠ t := (ne_of_lt hij).symm
    rw [if_pos (Or.inl rfl), swap_plaquette (reflectConfig t U) x j t, action_inverse,
      temporal_action t j hj,swap_plaquette U (corner t x) t j,action_inverse]
  · by_cases hj : j=t
    · subst j
      rw [if_pos (Or.inr rfl),temporal_action t i hi]
    · rw [if_neg (not_or.mpr ⟨hi,hj⟩),spatial_plaquette t i j hi hj]

theorem reflection_energy {g : GaugeGroup} {l : ℕ+} (t : Axis) (U : Configuration g l) :
    wilsonEnergy (reflectConfig t U) = wilsonEnergy U := by
  let e : Site l × Directions ≃ Site l × Directions :=
    ⟨cell t,cell t,cell_twice t,cell_twice t⟩
  let A (p : Site l × Directions) := action (plaquette U p.1 p.2.1.1 p.2.1.2)
  change (∑ p : Site l × Directions, action (plaquette (reflectConfig t U) p.1 p.2.1.1 p.2.1.2)) = ∑ p, A p
  calc
    _ = ∑ p, A (e p) := Finset.sum_congr rfl fun p _ => cell_action t U p
    _ = _ := e.sum_comp A

end W9061591.WilsonReflection
