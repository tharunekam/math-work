module

prelude
public import TwoDilationBounds

@[expose] public section
namespace Erdos41.TwoDilationRecurrence
open Set Filter CubicLimitAsymptotics CubicDilationObstruction CubicSlowVariation
open TwoDilationCounting SmoothDilationRatios
open scoped Topology

private theorem chain (A : Set ℕ) (g : ℕ→ℕ) (a b k : ℕ)
    (above : DriftOn A g (b*k) a) (below : DriftOn A g k b) : DriftOn A g k (a*b) := by
  unfold DriftOn at above below ⊢
  simp only [Nat.mul_assoc] at above below ⊢
  have sum := above.add below
  simp only [add_zero] at sum
  apply sum.congr'
  exact Filter.Eventually.of_forall (fun n => by dsimp; ring)

private theorem powers (A : Set ℕ) (g : ℕ→ℕ) (s : ℕ) (sp : 0<s)
    (step : ∀k : ℕ,0<k → DriftOn A g k s) (i k : ℕ) (kp : 0<k) : DriftOn A g k (s^i) := by
  induction i generalizing k with
  | zero => simp [DriftOn]
  | succ i ih =>
    rw [pow_succ]
    exact chain A g (s^i) s k (ih (s*k) (Nat.mul_pos sp kp)) (step k kp)

private theorem smooth (A : Set ℕ) (g : ℕ→ℕ)
    (two : ∀k : ℕ,0<k → DriftOn A g k 2) (three : ∀k : ℕ,0<k → DriftOn A g k 3) :
    ∀s k : ℕ,Smooth s → 0<k → DriftOn A g k s := by
  intro s k hs kp
  obtain ⟨i,j,rfl⟩ := hs
  exact chain A g (2^i) (3^j) k
    (powers A g 2 (by decide) two i _ (Nat.mul_pos (Nat.pow_pos (by decide)) kp))
    (powers A g 3 (by decide) three j k kp)

private theorem reciprocal_bound (f : ℕ→ℝ) (B : ℕ)
    (bound : ∀n,B≤n → |f n|<1/((n+1:ℕ):ℝ)) : Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨M,cap⟩ := exists_nat_gt (1/ε)
  have one := (div_lt_iff₀ ep).mp cap
  filter_upwards [eventually_ge_atTop (max M B)] with n big
  have mb : M≤n+1 := (le_max_left _ _).trans (by omega : max M B≤n+1)
  have mbr : (M:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast mb
  have gain := mul_le_mul_of_nonneg_right mbr ep.le
  have small : (1:ℝ)/((n+1:ℕ):ℝ)<ε :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  rw [Real.dist_eq,sub_zero]
  exact (bound n ((le_max_right _ _).trans big)).trans small

/-- Every dense base has a bounded integer multiple at which either the
factor-two or the factor-three count drift is bounded away from zero.
The neighborhood and tolerance depend only on P and the fixed set A. -/
theorem local_recurrence (A : Set ℕ) (B3 : NtupleCondition A 3) (P : ℕ) (pp : 0<P) :
    ∃K t : ℕ,0<t ∧ ∀v : ℕ,0<v → v≤P*count A v →
      ∃m : ℕ,0<m ∧ m≤K ∧
        (1/(t:ℝ)≤|density A (2*(m*v))-density A (m*v)| ∨
         1/(t:ℝ)≤|density A (3*(m*v))-density A (m*v)|) := by
  classical
  by_contra! failed
  choose g pos dense step using fun n : ℕ => failed (n+1) (n+1) (by omega)
  have two (m : ℕ) (mp : 0<m) : DriftOn A g m 2 := by
    apply reciprocal_bound _ m
    intro n hn
    exact (step n m mp (by omega)).1
  have three (m : ℕ) (mp : 0<m) : DriftOn A g m 3 := by
    apply reciprocal_bound _ m
    intro n hn
    exact (step n m mp (by omega)).2
  have positive : ∀ᶠ n : ℕ in atTop,0<g n := Filter.Eventually.of_forall pos
  have all : ∀ᶠ n : ℕ in atTop,∀d<radius P+1,0<d → LinearAt A (g n) d := by
    apply uniform_eventual
    intro d _
    by_cases dp : 0<d
    · have stable := stable_from_smooth_on A B3 g positive (smooth A g two three) d dp
      filter_upwards [eventually_linear_on dp g positive stable] with n h
      exact fun _ => h
    · exact Filter.Eventually.of_forall fun _ h => False.elim (dp h)
  obtain ⟨n,all⟩ := all.exists
  obtain ⟨d,d0,hi,bad⟩ := exists_dilation A B3 P (g n) pp (pos n) (dense n)
  exact bad (all d (by omega) (by omega))

end Erdos41.TwoDilationRecurrence
#print axioms Erdos41.TwoDilationRecurrence.local_recurrence
