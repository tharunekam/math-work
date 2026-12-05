module

prelude
public import CubicDilationObstruction
public import CubicLimitAsymptotics
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section
namespace Erdos41.CubicSlowVariation
open Set Filter CubicLimitBins CubicLimitAsymptotics CubicDilationObstruction
open scoped Topology

noncomputable def density (A : Set ℕ) (v : ℕ) : ℝ := (count A v:ℝ)/(v:ℝ)

def StableAt (A : Set ℕ) (d : ℕ) :=
  Tendsto (fun v : ℕ => density A (d*v)-density A v) atTop (𝓝 0)

theorem eventually_linear_family {sets : ℕ→Set ℕ} {d : ℕ} (d0 : 0<d) (g : ℕ→ℕ)
    (positive : ∀ᶠ n : ℕ in atTop, 0<g n)
    (stable : Tendsto (fun n => density (sets n) (d*g n)-density (sets n) (g n)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, LinearAt (sets n) (g n) d := by
  have dr : 0<(d:ℝ) := by exact_mod_cast d0
  have eps : 0<(1:ℝ)/d := by positivity
  have near := stable.eventually (Ioo_mem_nhds (neg_lt_zero.mpr eps) eps)
  filter_upwards [near,positive] with n between pos
  let A := sets n
  let v := g n
  have vr : 0<(v:ℝ) := by exact_mod_cast pos
  have scale : 0<(d:ℝ)*v := mul_pos dr vr
  have id : density A (d*v)-density A v=
      ((count A (d*v):ℝ)-(d:ℝ)*(count A v:ℝ))/((d:ℝ)*v) := by
    unfold density
    push_cast
    field_simp [ne_of_gt dr,ne_of_gt vr] <;> ring
  change -((1:ℝ)/d)<density A (d*v)-density A v ∧ density A (d*v)-density A v<(1:ℝ)/d at between
  rw [id] at between
  have lo := (lt_div_iff₀ scale).mp between.1
  have hi := (div_lt_iff₀ scale).mp between.2
  have cancel : ((1:ℝ)/d)*((d:ℝ)*v)=v := by field_simp [ne_of_gt dr]
  rw [neg_mul,cancel] at lo
  rw [cancel] at hi
  constructor
  · exact_mod_cast (show (count A (d*v):ℝ)≤(d:ℝ)*(count A v:ℝ)+(v:ℝ) by linarith)
  · exact_mod_cast (show (d:ℝ)*(count A v:ℝ)≤(count A (d*v):ℝ)+(v:ℝ) by linarith)

theorem eventually_linear_on {A : Set ℕ} {d : ℕ} (d0 : 0<d) (g : ℕ→ℕ)
    (positive : ∀ᶠ n : ℕ in atTop, 0<g n)
    (stable : Tendsto (fun n => density A (d*g n)-density A (g n)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, LinearAt A (g n) d :=
  eventually_linear_family (sets:=fun _ => A) d0 g positive stable

private theorem eventually_linear {A : Set ℕ} {d : ℕ} (d0 : 0<d) (stable : StableAt A d) :
    ∀ᶠ v : ℕ in atTop, LinearAt A v d :=
  eventually_linear_on d0 (fun v => v) (eventually_ge_atTop 1) stable

/-- If every fixed integer multiplier changes the normalized counting function
by an amount tending to zero, its cube-radius counts converge to zero. -/
theorem cube_zero_of_stable (A : Set ℕ) (B3 : NtupleCondition A 3)
    (stable : ∀d : ℕ, 0<d → StableAt A d) :
    Tendsto (density A) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a neg
    exact Filter.Eventually.of_forall fun v =>
      lt_of_lt_of_le neg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · intro b bp
    obtain ⟨P,large⟩ := exists_nat_gt (1/b)
    have one : 1<(P:ℝ)*b := (div_lt_iff₀ bp).1 large
    have pp : 0<P := by
      by_contra! z
      have e : P=0 := by omega
      simp [e] at one
    have all : ∀ᶠ v : ℕ in atTop, ∀d<radius P+1,0<d → LinearAt A v d := by
      apply uniform_eventual
      intro d _
      by_cases pos : 0<d
      · filter_upwards [eventually_linear pos (stable d pos)] with v h
        exact fun _ => h
      · exact Filter.Eventually.of_forall fun _ h => False.elim (pos h)
    filter_upwards [all,eventually_ge_atTop (1:ℕ)] with v admissible vpos
    by_contra! high
    have vr : (0:ℝ)<v := by exact_mod_cast (show 0<v by omega)
    change b≤(count A v:ℝ)/(v:ℝ) at high
    have hv := (le_div_iff₀ vr).1 high
    have mul := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg P : (0:ℝ)≤P)
    have gain := mul_lt_mul_of_pos_right one vr
    have required : v≤P*count A v := by
      exact_mod_cast (show (v:ℝ)≤(P:ℝ)*(count A v:ℝ) by linarith)
    obtain ⟨d,lo,hi,bad⟩ := exists_dilation A B3 P v pp (by omega) required
    exact bad (admissible d (by omega) (by omega))

end Erdos41.CubicSlowVariation
#print axioms Erdos41.CubicSlowVariation.cube_zero_of_stable
