import Mathlib
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
import FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal

/-! # Interpolating sparse upper bounds for the triangle Ramsey number

At adjacent checkpoints a ≤ b, monotonicity bounds every normalized value by the
normalized value at b times (b/a)². Consequently any asymptotically sharp upper
coefficient proved on a mesh of relative gap tending to one holds at every integer.
-/

open Filter
open scoped Topology

namespace RamseyMesh

noncomputable def normalized (f : ℕ → ℕ) (n : ℕ) : ℝ :=
  (f n : ℝ) * Real.log n / (n : ℝ)^2

theorem brackets {a : ℕ → ℕ} (ha : StrictMono a) {K n : ℕ} (hn : a K ≤ n) :
    ∃ i, K ≤ i ∧ a i ≤ n ∧ n < a (i+1) := by
  let j := Nat.findGreatest (fun t => a t ≤ n) n
  have hKn : K ≤ n := (ha.id_le K).trans hn
  have hKj : K ≤ j := Nat.le_findGreatest hKn hn
  have hj : a j ≤ n := Nat.findGreatest_spec (P := fun t => a t ≤ n) hKn hn
  refine ⟨j, hKj, hj, ?_⟩
  by_contra! h
  have hsn : j+1 ≤ n := (ha.id_le (j+1)).trans h
  have hsj : j+1 ≤ j := Nat.le_findGreatest hsn h
  omega

theorem upper_between {f : ℕ → ℕ} (hf : Monotone f) {a n b : ℕ}
    (ha : 1 ≤ a) (han : a ≤ n) (hnb : n ≤ b) :
    normalized f n ≤ normalized f b * ((b : ℝ) / a)^2 := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have an : (a : ℝ) ≤ n := by exact_mod_cast han
  have nb : (n : ℝ) ≤ b := by exact_mod_cast hnb
  have apos : (0 : ℝ) < a := by linarith
  have npos : (0 : ℝ) < n := apos.trans_le an
  have bpos : (0 : ℝ) < b := npos.trans_le nb
  have logn := Real.log_nonneg (ha'.trans an)
  have logb := Real.log_nonneg ((ha'.trans an).trans nb)
  have prod : (f n : ℝ) * Real.log n ≤ (f b : ℝ) * Real.log b :=
    mul_le_mul (by exact_mod_cast hf hnb) (Real.log_le_log npos nb) logn (Nat.cast_nonneg _)
  calc
    normalized f n ≤ (f b : ℝ) * Real.log b / (a : ℝ)^2 :=
      div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) logb) prod (sq_pos_of_pos apos)
        (pow_le_pow_left₀ apos.le an 2)
    _ = normalized f b * ((b : ℝ) / a)^2 := by
      unfold normalized
      field_simp

theorem upper_of_mesh {f a : ℕ → ℕ} {c : ℝ} (hf : Monotone f) (ha : StrictMono a)
    (gap : Tendsto (fun i => (a (i+1) : ℝ) / a i) atTop (𝓝 1))
    (checkpoints : ∀ δ > (0 : ℝ), ∀ᶠ i : ℕ in atTop, normalized f (a i) ≤ c + δ) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, normalized f n ≤ c + ε := by
  intro ε he
  obtain ⟨M,hM⟩ := eventually_atTop.mp (checkpoints (ε/2) (half_pos he))
  have conv : Tendsto (fun i => (c + ε/2) * ((a (i+1) : ℝ) / a i)^2)
      atTop (𝓝 ((c + ε/2) * (1 : ℝ)^2)) := tendsto_const_nhds.mul (gap.pow 2)
  have limit_lt : (c + ε/2) * (1 : ℝ)^2 < c + ε := by nlinarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (conv.eventually_lt_const limit_lt)
  let K := max 1 (max M N)
  refine eventually_atTop.mpr ⟨a K, fun n hn => ?_⟩
  obtain ⟨i,hi,hlo,hhi⟩ := brackets ha hn
  have hKi : max 1 (max M N) ≤ i := hi
  have hiM : M ≤ i := by omega
  have hiN : N ≤ i := by omega
  have h1 : 1 ≤ a i := (show 1 ≤ i by omega).trans (ha.id_le i)
  calc
    normalized f n ≤ normalized f (a (i+1)) * ((a (i+1) : ℝ) / a i)^2 :=
      upper_between hf h1 hlo hhi.le
    _ ≤ (c+ε/2) * ((a (i+1) : ℝ) / a i)^2 :=
      mul_le_mul_of_nonneg_right (hM _ (by omega)) (sq_nonneg _)
    _ ≤ c+ε := (hN i hiN).le

theorem normalized_le_iff {f : ℕ → ℕ} {n : ℕ} {c : ℝ} (hn : 2 ≤ n) :
    normalized f n ≤ c ↔ (f n : ℝ) ≤ c * (n : ℝ)^2 / Real.log n := by
  have one : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  rw [normalized, div_le_iff₀ (sq_pos_of_pos (by linarith : (0 : ℝ) < n)),
      le_div_iff₀ (Real.log_pos one)]

/-- The binomial Ramsey bound certifies that the set defining the classical Ramsey number
is nonempty. The two-color argument follows @gdyan2022's finite witness proof in
the merged Erdős 165 lower-bound formalization. -/
private theorem ramsey_nonempty (k : ℕ) :
    {v : ℕ | ∀ H : SimpleGraph (Fin v),
      (SimpleGraph.completeGraph (Fin 3)).IsContained H ∨
      (SimpleGraph.completeGraph (Fin k)).IsContained Hᶜ}.Nonempty := by
  classical
  refine ⟨(k + 3).choose k, fun H => ?_⟩
  let c : Finset (Fin ((k + 3).choose k)) → Bool := fun e => decide (H.IsClique (e : Set _))
  obtain ⟨S, _, hcard, hS⟩ | ⟨S, _, hcard, hS⟩ :=
    Combinatorics.Diagonal.hasRamseyProperty_choose k 3 c Finset.univ (by simp)
  · right
    rw [← SimpleGraph.not_cliqueFree_iff_top_isContained]
    intro hcf
    refine hcf S ⟨?_, hcard⟩
    intro x hx y hy hxy
    have hfalse := hS {x, y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      (Finset.card_pair hxy)
    have hnot : ¬ H.IsClique (({x, y} : Finset _) : Set _) := by
      simpa [c] using hfalse
    rw [SimpleGraph.compl_adj]
    refine ⟨hxy, fun hadj => hnot ?_⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hab rfl)
    · exact hadj
    · exact hadj.symm
    · exact False.elim (hab rfl)
  · left
    rw [← SimpleGraph.not_cliqueFree_iff_top_isContained]
    intro hcf
    refine hcf S ⟨?_, hcard⟩
    intro x hx y hy hxy
    have htrue := hS {x, y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      (Finset.card_pair hxy)
    have hcl : H.IsClique (({x, y} : Finset _) : Set _) := of_decide_eq_true htrue
    exact hcl (by simp) (by simp) hxy

theorem ramsey_monotone : Monotone (SimpleGraph.classicalRamsey 3) := by
  intro a b hab
  apply Nat.sInf_le
  intro H
  have hR := Nat.sInf_mem (ramsey_nonempty b)
  rcases hR H with triangle | blue
  · exact Or.inl triangle
  · right
    rw [← SimpleGraph.not_cliqueFree_iff_top_isContained] at blue ⊢
    exact fun free => blue (SimpleGraph.CliqueFree.mono hab free)

/-- It suffices to obtain the conjectured upper coefficient 1/2 at integer checkpoints
whose successive ratio tends to one. -/
theorem half_upper_of_checkpoints {a : ℕ → ℕ} (ha : StrictMono a)
    (gap : Tendsto (fun i => (a (i+1) : ℝ) / a i) atTop (𝓝 1))
    (checkpoints : ∀ δ > (0 : ℝ), ∀ᶠ i : ℕ in atTop,
      (SimpleGraph.classicalRamsey 3 (a i) : ℝ) ≤
        (1/2 + δ) * (a i : ℝ)^2 / Real.log (a i)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (SimpleGraph.classicalRamsey 3 n : ℝ) ≤ (1/2 + ε) * (n : ℝ)^2 / Real.log n := by
  have hp : ∀ δ > (0 : ℝ), ∀ᶠ i : ℕ in atTop,
      normalized (SimpleGraph.classicalRamsey 3) (a i) ≤ 1/2 + δ := by
    intro δ hδ
    filter_upwards [checkpoints δ hδ, eventually_ge_atTop (2 : ℕ)] with i hi hi2
    exact (normalized_le_iff (hi2.trans (ha.id_le i))).mpr hi
  intro ε hε
  filter_upwards [upper_of_mesh ramsey_monotone ha gap hp ε hε,
    eventually_ge_atTop (2 : ℕ)] with n hn hn2
  exact (normalized_le_iff hn2).mp hn


/-- For every fixed positive degree, checking the upper bound at perfect powers suffices. -/
theorem half_upper_of_power_checkpoints (p : ℕ) (hp : 0 < p)
    (checkpoints : ∀ δ > (0 : ℝ), ∀ᶠ i : ℕ in atTop,
      (SimpleGraph.classicalRamsey 3 ((i+1)^p) : ℝ) ≤
        (1/2 + δ) * (((i+1)^p : ℕ) : ℝ)^2 / Real.log ((i+1)^p : ℕ)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (SimpleGraph.classicalRamsey 3 n : ℝ) ≤ (1/2 + ε) * (n : ℝ)^2 / Real.log n := by
  refine half_upper_of_checkpoints (a := fun i => (i+1)^p) ?_ ?_ checkpoints
  · intro i j hij
    exact Nat.pow_lt_pow_left (by omega) hp.ne'
  · have base : Tendsto (fun i : ℕ => (1 : ℝ) + 1 / ((i : ℝ)+1)) atTop (𝓝 1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    have power : Tendsto (fun i : ℕ => ((1 : ℝ) + 1 / ((i : ℝ)+1))^p) atTop (𝓝 1) := by
      simpa only [one_pow] using base.pow p
    refine power.congr fun i => ?_
    push_cast
    rw [← div_pow]
    congr 1
    field_simp

end RamseyMesh

#print axioms RamseyMesh.brackets
#print axioms RamseyMesh.upper_between
#print axioms RamseyMesh.upper_of_mesh
#print axioms RamseyMesh.ramsey_monotone
#print axioms RamseyMesh.half_upper_of_checkpoints
#print axioms RamseyMesh.half_upper_of_power_checkpoints
