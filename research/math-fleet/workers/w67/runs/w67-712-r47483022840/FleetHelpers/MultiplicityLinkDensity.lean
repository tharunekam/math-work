import FleetHelpers.MultiplicityLinkInternal
import Mathlib.Tactic.FieldSimp

/-! Limit transport for the simultaneous finite multiplicity bound.
Uses only normalized extremal-count convergence and elementary fixed-rank
binomial convergence; it does not postulate any value of the density.
Candidate source awaiting the official Mathlib/Lean replay. -/

namespace FleetHelpers.MultiplicityLink

open Filter
open scoped Topology BigOperators

/-- A fixed descending factorial has leading coefficient one. -/
theorem desc_normalized (s : ℕ) :
    Tendsto (fun t : ℕ => (t.descFactorial s : ℝ) / (t : ℝ)^s)
      atTop (𝓝 1) := by
  induction s with
  | zero =>
    simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  | succ s ih =>
    have hinv : Tendsto (fun t : ℕ => (t : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun t : ℕ => (s : ℝ) * (t : ℝ)⁻¹)
        atTop (𝓝 ((s : ℝ) * 0)) := tendsto_const_nhds.mul hinv
    have hsub : Tendsto (fun t : ℕ => 1 - (s : ℝ) * (t : ℝ)⁻¹)
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hmul :
        Tendsto (fun t : ℕ => (1 : ℝ) - (s : ℝ) * (t : ℝ)⁻¹)
          atTop (𝓝 (1 - (s : ℝ)*0)))
    have product := hsub.mul ih
    rw [one_mul] at product
    apply product.congr'
    filter_upwards [eventually_ge_atTop (s+1)] with t ht
    have hs : s ≤ t := by omega
    have hp : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hn : (t : ℝ) ≠ 0 := ne_of_gt hp
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hs, pow_succ]
    field_simp [hn] <;> ring

/-- Fixed-rank binomial asymptotics, including rank zero. -/
theorem choose_normalized (s : ℕ) :
    Tendsto (fun t : ℕ => (t.choose s : ℝ) / (t : ℝ)^s)
      atTop (𝓝 (1/(s.factorial : ℝ))) := by
  have h := (desc_normalized s).div_const (s.factorial : ℝ)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
  have hp : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hF : (s.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero s
  have eq : (t.descFactorial s : ℝ) =
      (s.factorial : ℝ)*(t.choose s : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose t s
  rw [eq]
  field_simp [ne_of_gt hp,hF] <;> ring

/-- Convert convergence normalized by binomial coefficients to convergence
normalized by the top-degree monomial. -/
theorem extremal_normalized {r k : ℕ} {d : ℝ}
    (hd : Tendsto (fun t : ℕ => (Hypergraph.cliqueExtremalNumber t r k : ℝ) /
      t.choose r) atTop (𝓝 d)) :
    Tendsto (fun t : ℕ => (Hypergraph.cliqueExtremalNumber t r k : ℝ) /
      (t : ℝ)^r) atTop (𝓝 (d/(r.factorial : ℝ))) := by
  have h := hd.mul (choose_normalized r)
  rw [mul_one_div] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (max r 1)] with t ht
  have hr : r ≤ t := (le_max_left _ _).trans ht
  have hp : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hc : (0 : ℝ) < (t.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  field_simp [ne_of_gt hp,ne_of_gt hc] <;> ring

private theorem sum_limit {ι : Type*} (A : Finset ι)
    {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (h : ∀ i ∈ A, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun t : ℕ => ∑ i ∈ A, f i t) atTop (𝓝 (∑ i ∈ A, l i)) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  | @insert a A ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- The exact simultaneous multiplicity finite inequality transports to
a lower bound for the existing density, including the internal-block
recursion. No claim of equality is made. -/
theorem registered_density {m r k : ℕ} (hm : 0<m) (hr : 4≤r) (hk : r≤k)
    (S : Finset ℕ) (allowed : ∀ s ∈ S, 2≤s ∧ s≤r-2) {d : ℝ}
    (hd : Tendsto (fun t : ℕ => (Hypergraph.cliqueExtremalNumber t r k : ℝ) /
      t.choose r) atTop (𝓝 d)) :
    (r.factorial : ℝ) *
      ((Hypergraph.cliqueExtremalNumber (m+1) r k : ℝ) +
        ∑ s : ↥S, ((m+1 : ℕ) : ℝ) *
          (Hypergraph.cliqueExtremalNumber m (r-s.val) (k-s.val) : ℝ) /
          (s.val.factorial : ℝ))
      ≤ (((m+1 : ℕ) : ℝ)^r - ((m+1 : ℕ) : ℝ))*d := by
  classical
  let n := m+1
  let E : ℝ := Hypergraph.cliqueExtremalNumber n r k
  let F : ℝ := r.factorial
  let C (s : ↥S) : ℝ := (n : ℝ) *
    (Hypergraph.cliqueExtremalNumber m (r-s.val) (k-s.val) : ℝ)
  let P (t : ℕ) : ℝ := E +
    (∑ s : ↥S, C s * ((t.choose s.val : ℝ)/(t : ℝ)^s.val)) +
      (n : ℝ)*((Hypergraph.cliqueExtremalNumber t r k : ℝ)/(t : ℝ)^r)
  have hsum : Tendsto
      (fun t : ℕ => ∑ s : ↥S, C s*((t.choose s.val : ℝ)/(t : ℝ)^s.val))
      atTop (𝓝 (∑ s : ↥S, C s*(1/(s.val.factorial : ℝ)))) := by
    exact sum_limit Finset.univ
      (fun s _ => tendsto_const_nhds.mul (choose_normalized s.val))
  have hP : Tendsto P atTop
      (𝓝 (E + (∑ s : ↥S, C s*(1/(s.val.factorial : ℝ))) + (n : ℝ)*(d/F))) := by
    exact (tendsto_const_nhds.add hsum).add
      (tendsto_const_nhds.mul (extremal_normalized hd))
  have nonnegF : 0 ≤ F := Nat.cast_nonneg _
  have posF : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hbound : ∀ᶠ t : ℕ in atTop, F*P t ≤ d*(n : ℝ)^r := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    have hp : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have nz : (t : ℝ) ≠ 0 := ne_of_gt hp
    have finite : E*(t : ℝ)^r +
        (∑ s : ↥S, (n : ℝ)*(t.choose s.val : ℝ)*
          (Hypergraph.cliqueExtremalNumber m (r-s.val) (k-s.val) : ℝ)*
          (t : ℝ)^(r-s.val)) +
        (n : ℝ)*(Hypergraph.cliqueExtremalNumber t r k : ℝ)
        ≤ (Hypergraph.cliqueExtremalNumber (n*t) r k : ℝ) := by
      dsimp only [E,n]
      exact_mod_cast registered hm hr hk S allowed t
    have each (s : ↥S) : (t : ℝ)^r *
        (C s * ((t.choose s.val : ℝ)/(t : ℝ)^s.val)) =
        (n : ℝ)*(t.choose s.val : ℝ)*
        (Hypergraph.cliqueExtremalNumber m (r-s.val) (k-s.val) : ℝ)*
        (t : ℝ)^(r-s.val) := by
      have hs : s.val ≤ r := by
        have := (allowed s.val s.property).2
        omega
      have powers : (t : ℝ)^r = (t : ℝ)^(r-s.val)*(t : ℝ)^s.val := by
        rw [←pow_add,Nat.sub_add_cancel hs]
      rw [powers]
      dsimp only [C]
      field_simp [nz] <;> ring
    have inner : (t : ℝ)^r *
        ((n : ℝ)*((Hypergraph.cliqueExtremalNumber t r k : ℝ)/(t : ℝ)^r)) =
        (n : ℝ)*(Hypergraph.cliqueExtremalNumber t r k : ℝ) := by
      field_simp [nz] <;> ring
    have scale : (t : ℝ)^r*P t ≤ (Hypergraph.cliqueExtremalNumber (n*t) r k : ℝ) := by
      dsimp only [P]
      rw [mul_add,mul_add,Finset.mul_sum,inner]
      rw [Finset.sum_congr rfl (fun s _ => each s)]
      simpa only [mul_comm ((t : ℝ)^r) E] using finite
    have big : (0 : ℝ) < ((n*t : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos _) (by omega))
    have upper := (div_le_iff₀ (pow_pos big r)).mp
      (FleetHelpers.extremalDensity_le_of_tendsto (n*t) (by omega : 2≤r) hk hd)
    rw [Nat.cast_mul,mul_pow] at upper
    have combined := (mul_le_mul_of_nonneg_left scale nonnegF).trans upper
    have cancelled : (t : ℝ)^r*(F*P t) ≤ (t : ℝ)^r*(d*(n : ℝ)^r) := by
      convert combined using 1 <;> ring
    exact le_of_not_gt fun bad =>
      (not_lt_of_ge cancelled) (mul_lt_mul_of_pos_left bad (pow_pos hp r))
  have lim := le_of_tendsto (tendsto_const_nhds.mul hP) hbound
  have fincancel : F*((n : ℝ)*(d/F)) = (n : ℝ)*d := by
    field_simp [ne_of_gt posF] <;> ring
  rw [mul_add,fincancel] at lim
  change F*(E+∑ s : ↥S, C s/(s.val.factorial : ℝ)) ≤ ((n : ℝ)^r-(n : ℝ))*d
  simp only [mul_one_div] at lim
  linarith only [lim]

end FleetHelpers.MultiplicityLink
