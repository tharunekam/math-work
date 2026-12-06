module

prelude
public import DirectedCountFrequency
public import TwoDilationLowerDensity

@[expose] public section
namespace Erdos41.DirectedDensityCriterion
open Set Filter CubicDilationObstruction CubicSlowVariation DirectedCountFrequency
open scoped Topology

noncomputable def rate (E : ℕ→Prop) (N : ℕ) : ℝ := ((occurrences E N).card:ℝ)/(N:ℝ)

def LowerZero (E : ℕ→Prop) := ∀ε : ℝ,0<ε → ∀n : ℕ,∃N : ℕ,n≤N ∧ rate E N<ε

theorem monotone_count (E : ℕ→Prop) {n N : ℕ} (h : n≤N) :
    (occurrences E n).card≤(occurrences E N).card := by
  classical
  apply Finset.card_le_card
  intro x hx
  obtain ⟨bounds,marked⟩ := Finset.mem_filter.mp hx
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp bounds
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo,hi.trans h⟩,marked⟩

noncomputable def fraction (marks : ℕ→ℕ) (N : ℕ) : ℝ := (marks N:ℝ)/(N:ℝ)

def LowerZeroCount (marks : ℕ→ℕ) := ∀ε : ℝ,0<ε → ∀n : ℕ,
  ∃N : ℕ,n≤N ∧ fraction marks N<ε

theorem eventually_low_count (C marks : ℕ→ℕ) (P K T B : ℕ) (kp : 0<K) (tp : 0<T)
    (transfer : ∀v : ℕ,B≤v → v≤P*C v → v≤K*marks (T*v))
    (thin : Tendsto (fraction marks) atTop (𝓝 0)) : ∀ᶠ v : ℕ in atTop,P*C v<v := by
  have cof : Tendsto (fun v : ℕ => T*v) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with v h
    exact h.trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right v (show 1≤T by omega))
  have kr : (0:ℝ)<K := by exact_mod_cast kp
  have tr : (0:ℝ)<T := by exact_mod_cast tp
  have sm := (thin.comp cof).eventually (Iio_mem_nhds (show 0<(1:ℝ)/((K:ℝ)*T) by positivity))
  filter_upwards [sm,eventually_ge_atTop (max B 1)] with v less late
  by_contra! dense
  let q := marks (T*v)
  have low := transfer v ((le_max_left _ _).trans late) dense
  have lr : (v:ℝ)≤(K:ℝ)*(q:ℝ) := by exact_mod_cast low
  have vr : (0:ℝ)<v := by exact_mod_cast (show 0<v by have := le_max_right B 1; omega)
  change (q:ℝ)/((T*v:ℕ):ℝ)<1/((K:ℝ)*T) at less
  rw [Nat.cast_mul] at less
  have h := (div_lt_div_iff₀ (mul_pos tr vr) (mul_pos kr tr)).mp less
  have p := mul_le_mul_of_nonneg_left lr tr.le
  nlinarith only [h,p]

theorem cofinal_low_count (C marks : ℕ→ℕ) (mono : Monotone marks) (P K T B : ℕ) (kp : 0<K) (tp : 0<T)
    (transfer : ∀v : ℕ,B≤v → v≤P*C v → v≤K*marks (T*v))
    (thin : LowerZeroCount marks) (n : ℕ) : ∃v : ℕ,n<v ∧ P*C v<v := by
  have kr : (0:ℝ)<K := by exact_mod_cast kp
  have tr : (0:ℝ)<T := by exact_mod_cast tp
  obtain ⟨N,big,rare⟩ := thin (1/(2*(K:ℝ)*T)) (by positivity) ((n+B+1)*T)
  let v := N/T
  have vl : n+B+1≤v := (Nat.le_div_iff_mul_le tp).mpr big
  have npos : 0<N := lt_of_lt_of_le (Nat.mul_pos (by omega) tp) big
  have nr : (0:ℝ)<N := by exact_mod_cast npos
  refine ⟨v,by omega,?_⟩
  by_contra! dense
  have base := transfer v (by omega) dense
  have below : T*v≤N := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self N T
  have h := Nat.mul_le_mul_left K (mono below)
  let q := marks N
  have low : v≤K*q := base.trans h
  have stop : N<(v+1)*T := by
    simpa only [Nat.mul_comm] using Nat.lt_mul_of_div_lt (show N/T<v+1 by omega) tp
  have next : v+1≤2*(K*q) := by omega
  have cap := Nat.mul_le_mul_right T next
  have strict : N<2*(K*q)*T := stop.trans_le cap
  change (q:ℝ)/(N:ℝ)<1/(2*(K:ℝ)*T) at rare
  have observed := (div_lt_div_iff₀ nr (by positivity)).mp rare
  have cert : (N:ℝ)<2*((K:ℝ)*q)*T := by exact_mod_cast strict
  linarith

private theorem eventually_low (C : ℕ→ℕ) (E : ℕ→Prop) (P K T B : ℕ) (kp : 0<K) (tp : 0<T)
    (transfer : ∀v : ℕ,B≤v → v≤P*C v → v≤K*(occurrences E (T*v)).card)
    (thin : Tendsto (rate E) atTop (𝓝 0)) : ∀ᶠ v : ℕ in atTop,P*C v<v :=
  eventually_low_count C (fun N => (occurrences E N).card) P K T B kp tp transfer thin

private theorem cofinal_low (C : ℕ→ℕ) (E : ℕ→Prop) (P K T B : ℕ) (kp : 0<K) (tp : 0<T)
    (transfer : ∀v : ℕ,B≤v → v≤P*C v → v≤K*(occurrences E (T*v)).card)
    (thin : LowerZero E) (n : ℕ) : ∃v : ℕ,n<v ∧ P*C v<v :=
  cofinal_low_count C (fun N => (occurrences E N).card) (fun _ _ h => monotone_count E h)
    P K T B kp tp transfer thin n

/-- For each tolerance, either large rises or large falls may be rare.
The choice may depend on the tolerance. This suffices for full convergence. -/
theorem full_zero (A : Set ℕ) (B3 : NtupleCondition A 3)
    (thin : ∀δ : ℝ,0<δ → Tendsto (rate (RiseAt A δ)) atTop (𝓝 0) ∨
      Tendsto (rate (FallAt A δ)) atTop (𝓝 0)) :
    Tendsto (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
  apply CubicCountInterpolation.full_zero_of_cube
  apply TwoDilationStatistical.cube_zero_of_integer
  intro P pp
  obtain ⟨S,δ,sp,δp,all⟩ := both_sign_counts P pp
  have kp : 0<S^2 := Nat.pow_pos sp
  have tp : 0<4*S := Nat.mul_pos (by decide) sp
  rcases thin δ δp with up|down
  · exact eventually_low (count A) (RiseAt A δ) P (S^2) (4*S) S kp tp
      (fun v hv h => (all A B3 v hv h).1) up
  · exact eventually_low (count A) (FallAt A δ) P (S^2) (4*S) S kp tp
      (fun v hv h => (all A B3 v hv h).2) down

/-- For the upstream liminf, it suffices that one of the two one-sided
exception sets has lower natural density zero at each fixed threshold. -/
theorem liminf_zero (A : Set ℕ) (B3 : NtupleCondition A 3)
    (thin : ∀δ : ℝ,0<δ → LowerZero (RiseAt A δ) ∨ LowerZero (FallAt A δ)) :
    Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 := by
  apply TwoDilationLowerDensity.liminf_of_low_cubes
  intro P n pp
  obtain ⟨S,δ,sp,δp,all⟩ := both_sign_counts P pp
  have kp : 0<S^2 := Nat.pow_pos sp
  have tp : 0<4*S := Nat.mul_pos (by decide) sp
  rcases thin δ δp with up|down
  · exact cofinal_low (count A) (RiseAt A δ) P (S^2) (4*S) S kp tp
      (fun v hv h => (all A B3 v hv h).1) up n
  · exact cofinal_low (count A) (FallAt A δ) P (S^2) (4*S) S kp tp
      (fun v hv h => (all A B3 v hv h).2) down n

end Erdos41.DirectedDensityCriterion
#print axioms Erdos41.DirectedDensityCriterion.full_zero
#print axioms Erdos41.DirectedDensityCriterion.liminf_zero
