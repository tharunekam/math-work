import SingerCyclicLags
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Uniformly smoothed cyclic lag atoms as densities with respect to Lebesgue measure. -/

open MeasureTheory Set
open scoped BigOperators

namespace W91.SingerSmoothedLags

noncomputable section

/-- Right-closed lattice cell of width s centered at s·n. -/
def cell (s : ℝ) (n : ℕ) : Set ℝ := Ioc (s*((n:ℝ)-1/2)) (s*((n:ℝ)+1/2))

private theorem before {n m : ℕ} (hnm : n < m) {s : ℝ} (hs : 0 ≤ s) :
    s*((n:ℝ)+1/2) ≤ s*((m:ℝ)-1/2) := by
  have hh : (n:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast hnm
  apply mul_le_mul_of_nonneg_left _ hs
  linarith

theorem disjoint_cells {s : ℝ} (hs : 0 ≤ s) {n m : ℕ} (hne : n ≠ m) :
    Disjoint (cell s n) (cell s m) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt_of_ge (hx.2.trans (before h hs))) hy.1
  · exact (not_lt_of_ge (hy.2.trans (before h hs))) hx.1

def box (s w : ℝ) (n : ℕ) : ℝ → ℝ := (cell s n).indicator (fun _ => w)

def density {I : Type*} [Fintype I] (f : I → ℕ) (s w x : ℝ) : ℝ :=
  ∑ i, box s w (f i) x

/-- At most one positive-height cell contributes at any real coordinate,
including a shared endpoint of adjacent cells. -/
theorem density_le_height {I : Type*} [Fintype I] (f : I → ℕ) (hf : Function.Injective f)
    {s w : ℝ} (hs : 0 ≤ s) (hw : 0 ≤ w) (x : ℝ) : density f s w x ≤ w := by
  classical
  by_cases h : ∃ i, x ∈ cell s (f i)
  · obtain ⟨i,hi⟩ := h
    calc
      density f s w x = box s w (f i) x := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          have hnot : x ∉ cell s (f j) := by
            intro hj
            exact Set.disjoint_left.mp (disjoint_cells hs (hf.ne hji)) hj hi
          exact Set.indicator_of_notMem hnot _
        · simp
      _ ≤ w := le_of_eq (Set.indicator_of_mem hi _)
  · calc
      density f s w x = 0 := Finset.sum_eq_zero (fun i _ =>
        Set.indicator_of_notMem (fun hi => h ⟨i,hi⟩) _)
      _ ≤ w := hw

theorem density_nonneg {I : Type*} [Fintype I] (f : I → ℕ) (s : ℝ) {w : ℝ}
    (hw : 0 ≤ w) (x : ℝ) : 0 ≤ density f s w x := by
  apply Finset.sum_nonneg
  intro i _
  by_cases h : x ∈ cell s (f i)
  · simpa only [box, Set.indicator_of_mem h] using hw
  · simp only [box, Set.indicator_of_notMem h, le_refl]

private theorem integrable_cell (s : ℝ) (n : ℕ) (g : ℝ → ℝ) (hg : Continuous g) :
    Integrable ((cell s n).indicator g) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  have hi : IntegrableOn g (Icc (s*((n:ℝ)-1/2)) (s*((n:ℝ)+1/2))) :=
    hg.continuousOn.integrableOn_Icc
  exact hi.mono_set Ioc_subset_Icc_self

private theorem mul_box (s w : ℝ) (n : ℕ) :
    (fun x => x*box s w n x)=(cell s n).indicator (fun x => x*w) := by
  funext x
  by_cases h : x ∈ cell s n <;> simp [box,h]

theorem density_integrable {I : Type*} [Fintype I] (f : I → ℕ) (s w : ℝ) :
    Integrable (density f s w) :=
  integrable_finsetSum Finset.univ (fun i _ => integrable_cell s (f i) (fun _ : ℝ => w) continuous_const)

private theorem endpoints (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    s*((n:ℝ)-1/2) ≤ s*((n:ℝ)+1/2) := mul_le_mul_of_nonneg_left (by linarith) hs

private theorem box_mass (s w : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    (∫ x, box s w n x)=s*w := by
  unfold box cell
  rw [integral_indicator_const _ measurableSet_Ioc,
    Real.volume_real_Ioc_of_le (endpoints s hs n), smul_eq_mul]
  ring

private theorem box_moment (s w : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    (∫ x, x*box s w n x)=(s*s*w)*(n:ℝ) := by
  rw [mul_box]
  unfold cell
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (endpoints s hs n),
    intervalIntegral.integral_mul_const, integral_id]
  ring

theorem mass {I : Type*} [Fintype I] (f : I → ℕ) (s w : ℝ) (hs : 0 ≤ s) :
    (∫ x, density f s w x)=(Fintype.card I:ℝ)*(s*w) := by
  unfold density
  have hbox (i : I) : Integrable (box s w (f i)) :=
    integrable_cell s (f i) (fun _ => w) continuous_const
  rw [integral_finsetSum Finset.univ (f := fun i => box s w (f i)) (fun i _ => hbox i)]
  simp only [box_mass s w hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem first_moment {I : Type*} [Fintype I] (f : I → ℕ) (s w : ℝ) (hs : 0 ≤ s) :
    (∫ x, x*density f s w x)=(s*s*w)*∑ i, (f i:ℝ) := by
  have hI (i : I) : Integrable (fun x => x*box s w (f i) x) := by
    rw [mul_box]
    exact integrable_cell s (f i) _ (continuous_id.mul continuous_const)
  simp only [density, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (fun i _ => hI i)]
  exact Finset.sum_congr rfl (fun i _ => box_moment s w hs (f i))

open W91.SingerCyclicLags

variable {k M : ℕ} [NeZero k] [NeZero M]

/-- Lebesgue density obtained by choosing a start uniformly and smoothing
its j-lag by centered uniform noise of width k/M. -/
def lagDensity (p : ZMod k → ZMod M) (j : ℕ) : ℝ → ℝ :=
  density (fun i => distance p i j) ((k:ℝ)/M) ((M:ℝ)/(k:ℝ)^2)

theorem lag_mass (p : ZMod k → ZMod M) (j : ℕ) : (∫ x, lagDensity p j x)=1 := by
  have hk : (k:ℝ)≠0 := by exact_mod_cast (NeZero.ne k)
  have hM : (M:ℝ)≠0 := by exact_mod_cast (NeZero.ne M)
  unfold lagDensity
  rw [mass (fun i => distance p i j) ((k:ℝ)/M) ((M:ℝ)/(k:ℝ)^2) (by positivity), ZMod.card]
  field_simp [hk,hM]

theorem lag_first_moment {p : ZMod k → ZMod M} (hp : ordered p) (j : ℕ) (hj : j < k) :
    (∫ x, x*lagDensity p j x)=(j:ℝ) := by
  have hk : (k:ℝ)≠0 := by exact_mod_cast (NeZero.ne k)
  have hM : (M:ℝ)≠0 := by exact_mod_cast (NeZero.ne M)
  have hsum : (∑ i : ZMod k, (distance p i j:ℝ))=(j:ℝ)*(M:ℝ) := by
    exact_mod_cast sum_distance hp j hj
  unfold lagDensity
  rw [first_moment (fun i => distance p i j) ((k:ℝ)/M) ((M:ℝ)/(k:ℝ)^2) (by positivity), hsum]
  field_simp [hk,hM]

/-- The combined density of any initial block of positive lags has the
same height bound as a single smoothing cell. -/
theorem sum_lagDensity_le_one {p : ZMod k → ZMod M} (hp : ordered p)
    (hS : IsSidon (Set.range p)) (J : ℕ) (hJ : J < k) (hsize : M ≤ k^2) (x : ℝ) :
    (∑ j : Fin J, lagDensity p (j.val+1) x) ≤ 1 := by
  let f (z : ZMod k × Fin J) := distance p z.1 (z.2.val+1)
  have hk : (0:ℝ)<k := by exact_mod_cast (NeZero.pos k)
  have hw : (M:ℝ)/(k:ℝ)^2 ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hk)).mpr
    simpa only [one_mul] using (show (M:ℝ) ≤ (k:ℝ)^2 by exact_mod_cast hsize)
  have hh := density_le_height f (lag_injective hp hS J hJ)
    (s := (k:ℝ)/M) (w := (M:ℝ)/(k:ℝ)^2) (by positivity) (by positivity) x
  unfold density at hh
  rw [Fintype.sum_prod_type_right] at hh
  exact hh.trans hw

end

end W91.SingerSmoothedLags
