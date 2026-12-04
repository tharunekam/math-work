import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Unit-circle families with translated direction-pair-sum coverage

This is a restricted-family theorem, not unrestricted Erdős104.
The extra hypothesis is explicit: a translate of every sum of two distinct,
non-antipodal directions from D must lie in P. No existing Erdős104 reduction
is asserted to provide that hypothesis for arbitrary point configurations.

The finite result combines the verified direction-incidence budget, planar
unit-vector pair-sum rigidity, and numerical estimates. If D consists of unit
vectors and every selected center has at least three P-points with displacement
in D, the coverage hypothesis yields

  9 * |C|^2 ≤ 4 * |P|^2 * (|P| + 1).

For any sequence satisfying these hypotheses with |P_n| = n, |C_n| is o(n^2).
The translation and direction set may vary with n.

Mathematical source: Mpouralntinio, Left to Solve Erdős104 note759244,
2026-11-30. Formalization and integration: math-fleet worker w15, 2026-12-04.
Frozen helper provenance is recorded at each copied block and in
structured-families-provenance.json. This file has no local-module imports.
-/

/- BEGIN FROZEN HELPER: DirectionBudget.lean
Full-source SHA256: 1c9a325df7e8e4169fdcaba07d80f2193a7ca8e8ae4691686f16dee6ea0883a7
All non-import source text below is copied without alteration. -/

/-!
# A finite radial-direction incidence budget

The counting observation is attributed to Left to Solve site note 759244 for
Erdős Problem 104. An incidence `(c, p)` with `p - c ∈ D` is encoded by
`(p, p - c) ∈ P × D`; cancellation recovers `c` from its code.

These lemmas concern a finite set of allowed displacement vectors. They are
research helpers for the full problem and do not assert its asymptotic bound.
-/

namespace W15DirectionBudget

open scoped BigOperators

variable {α : Type*} [AddGroup α] [DecidableEq α]

/-- The total number of incidences using displacements from `D` is at most
`P.card * D.card`. No restriction on the finite set of centers is required. -/
theorem radial_incidence_sum_le (P C D : Finset α) :
    (∑ c ∈ C, (P.filter fun p => p - c ∈ D).card) ≤ P.card * D.card := by
  classical
  let I : Finset (Σ _ : α, α) := C.sigma fun c => P.filter fun p => p - c ∈ D
  have hcard : I.card ≤ (P.product D).card := by
    apply Finset.card_le_card_of_injOn
      (fun x : (Σ _ : α, α) => (x.2, x.2 - x.1))
    · intro x hx
      obtain ⟨_, hpx⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hpx
      exact Finset.mem_product.mpr ⟨hp, hd⟩
    · intro x _ y _ hxy
      rcases x with ⟨c, p⟩
      rcases y with ⟨c', p'⟩
      have hp : p = p' := congrArg Prod.fst hxy
      have hd : p - c = p' - c' := congrArg Prod.snd hxy
      have hc : c = c' := sub_right_inj.mp (hp ▸ hd)
      cases hp
      cases hc
      rfl
  have htotal : I.card ≤ P.card * D.card :=
    hcard.trans_eq (Finset.card_product P D)
  simpa only [I, Finset.card_sigma] using htotal

/-- If every center has at least `k` admissible incidences, the number of
centers consumes at least `k` units of the point-displacement budget. -/
theorem radial_direction_budget (P C D : Finset α) (k : ℕ)
    (hdegree : ∀ c ∈ C, k ≤ (P.filter fun p => p - c ∈ D).card) :
    k * C.card ≤ P.card * D.card := by
  calc
    k * C.card = ∑ _c ∈ C, k := by simp [Nat.mul_comm]
    _ ≤ ∑ c ∈ C, (P.filter fun p => p - c ∈ D).card := Finset.sum_le_sum hdegree
    _ ≤ P.card * D.card := radial_incidence_sum_le P C D

/-- The three-incidence specialization used for circles containing at least
three selected points, once their displacement vectors lie in `D`. -/
theorem three_mul_card_le_point_direction_budget (P C D : Finset α)
    (hdegree : ∀ c ∈ C, 3 ≤ (P.filter fun p => p - c ∈ D).card) :
    3 * C.card ≤ P.card * D.card :=
  radial_direction_budget P C D 3 hdegree

end W15DirectionBudget

#print axioms W15DirectionBudget.radial_incidence_sum_le
#print axioms W15DirectionBudget.radial_direction_budget
#print axioms W15DirectionBudget.three_mul_card_le_point_direction_budget

/- END FROZEN HELPER: DirectionBudget.lean -/

/- BEGIN FROZEN HELPER: PairSumRigidity.lean
Full-source SHA256: 2980e66e4425ce89f43d8d9352c7a8f1ffdbeee76a376551e415e379fac44467
All non-import source text below is copied without alteration. -/

/-!
# Unit-direction pair sums and a finite packing bound

Mathematical source: Mpouralntinio, Left to Solve Erdős104 note759244,
2026-11-30. Formalization: math-fleet worker w15, 2026-12-04.

In a two-dimensional real inner product space, a nonzero sum of two unit vectors
determines their unordered pair. Consequently, if a finite set P contains a
translate of every sum of two distinct, non-antipodal members of a unit-vector
set D, then |D| (|D| - 2) ≤ 2 |P| (with natural-number subtraction).

These are restricted structural lemmas, not a proof of Erdős104.
-/

namespace Erdos104Research

open EuclideanGeometry
open scoped BigOperators

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A nonzero sum determines a distinct pair of unit vectors up to swapping. -/
theorem unit_pair_sum_rigidity_of_ne (hdim : Module.finrank ℝ V = 2)
    {a b c d : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hab : a ≠ b) (hsum : a + b = c + d) (hnz : a + b ≠ 0) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha0 : dist a 0 = 1 := by simpa using ha
  have hb0 : dist b 0 = 1 := by simpa using hb
  have hc0 : dist c 0 = 1 := by simpa using hc
  have has : dist a (a + b) = 1 := by
    simp [dist_eq_norm, hb]
  have hbs : dist b (a + b) = 1 := by
    rw [add_comm a b]
    simp [dist_eq_norm, ha]
  have hcs : dist c (a + b) = 1 := by
    rw [hsum]
    simp [dist_eq_norm, hd]
  rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hdim hnz.symm hab
      ha0 hb0 hc0 has hbs hcs with hca | hcb
  · exact Or.inl ⟨hca.symm, add_left_cancel (a := a) (by simpa only [hca] using hsum)⟩
  · refine Or.inr ⟨?_, hcb.symm⟩
    apply add_right_cancel (b := b)
    calc
      a + b = b + d := by simpa [hcb] using hsum
      _ = d + b := add_comm _ _

/-- A nonzero sum determines any pair of unit vectors up to swapping, including
the case when one or both pairs repeat a vector. -/
theorem unit_pair_sum_rigidity (hdim : Module.finrank ℝ V = 2)
    {a b c d : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hsum : a + b = c + d) (hnz : a + b ≠ 0) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hab : a = b
  · by_cases hcd : c = d
    · have hac : a = c := by
        have htwo : (2 : ℝ) • a = (2 : ℝ) • c := by
          simpa only [two_smul, ← hab, ← hcd] using hsum
        have hhalf := congrArg (fun z : V => (2 : ℝ)⁻¹ • z) htwo
        simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]
          using hhalf
      exact Or.inl ⟨hac, hab.symm.trans (hac.trans hcd)⟩
    · have hnz' : c + d ≠ 0 := by simpa only [hsum] using hnz
      rcases unit_pair_sum_rigidity_of_ne hdim hc hd ha hb hcd hsum.symm hnz'
        with ⟨hca, hdb⟩ | ⟨hcb, hda⟩
      · exact Or.inl ⟨hca.symm, hdb.symm⟩
      · exact Or.inr ⟨hda.symm, hcb.symm⟩
  · exact unit_pair_sum_rigidity_of_ne hdim ha hb hc hd hab hsum hnz

open scoped Classical in
/-- At most two ordered pairs of distinct, non-antipodal unit directions have
any given translated sum, so at most twice |P| have translated sum in P.
No hypothesis that P contains all pair sums is needed. -/
theorem covered_unit_pairs_card_le_twice_card
    (hdim : Module.finrank ℝ V = 2) (D P : Finset V) (x : V)
    (hD : ∀ d ∈ D, ‖d‖ = 1) :
    ((D ×ˢ D).filter (fun q => q.1 ≠ q.2 ∧ q.1 + q.2 ≠ 0 ∧
      x + (q.1 + q.2) ∈ P)).card ≤ 2 * P.card := by
  classical
  let E : Finset (V × V) := (D ×ˢ D).filter fun q =>
    q.1 ≠ q.2 ∧ q.1 + q.2 ≠ 0 ∧ x + (q.1 + q.2) ∈ P
  change E.card ≤ 2 * P.card
  have hfiber : ∀ s : V, (E.filter fun q => x + (q.1 + q.2) = s).card ≤ 2 := by
    intro s
    by_cases hnonempty : (E.filter fun q => x + (q.1 + q.2) = s).Nonempty
    · obtain ⟨⟨a, b⟩, habmem⟩ := hnonempty
      obtain ⟨habE, habs⟩ := Finset.mem_filter.mp habmem
      obtain ⟨habD, hab, hnz, _⟩ := Finset.mem_filter.mp habE
      obtain ⟨haD, hbD⟩ := Finset.mem_product.mp habD
      have hsub : (E.filter fun q => x + (q.1 + q.2) = s) ⊆ {(a, b), (b, a)} := by
        rintro ⟨c, d⟩ hcdmem
        obtain ⟨hcdE, hcds⟩ := Finset.mem_filter.mp hcdmem
        obtain ⟨hcdD, _, _, _⟩ := Finset.mem_filter.mp hcdE
        obtain ⟨hcD, hdD⟩ := Finset.mem_product.mp hcdD
        have heq : a + b = c + d := add_left_cancel (habs.trans hcds.symm)
        rcases unit_pair_sum_rigidity_of_ne hdim (hD a haD) (hD b hbD)
            (hD c hcD) (hD d hdD) hab heq hnz with ⟨hac, hbd⟩ | ⟨had, hbc⟩
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext hac.symm hbd.symm))
        · exact Finset.mem_insert.mpr
            (Or.inr (Finset.mem_singleton.mpr (Prod.ext hbc.symm had.symm)))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hnonempty]
      simp
  have hmap : (E : Set (V × V)).MapsTo (fun q => x + (q.1 + q.2)) P := by
    rintro ⟨a, b⟩ habE
    exact (Finset.mem_filter.mp habE).2.2.2
  calc
    E.card = ∑ s ∈ P, (E.filter fun q => x + (q.1 + q.2) = s).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _s ∈ P, 2 := Finset.sum_le_sum fun s _ => hfiber s
    _ = 2 * P.card := by simp [mul_comm]

/-- Counting ordered pairs gives the packing bound for a translate of all
 distinct, non-antipodal unit-direction sums. Natural subtraction handles |D|<2. -/
theorem direction_card_mul_sub_two_le_twice_card
    (hdim : Module.finrank ℝ V = 2) (D P : Finset V) (x : V)
    (hD : ∀ d ∈ D, ‖d‖ = 1)
    (hsums : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → a + b ≠ 0 → x + (a + b) ∈ P) :
    D.card * (D.card - 2) ≤ 2 * P.card := by
  classical
  let E : Finset (V × V) := (D ×ˢ D).filter fun q => q.1 ≠ q.2 ∧ q.1 + q.2 ≠ 0
  have hEcard : E.card = ∑ a ∈ D, (D.filter fun b => a ≠ b ∧ a + b ≠ 0).card := by
    simp only [E, Finset.card_filter, Finset.sum_product]
  have hrow : ∀ a : V, D.card - 2 ≤ (D.filter fun b => a ≠ b ∧ a + b ≠ 0).card := by
    intro a
    have hsub : D \ {a, -a} ⊆ D.filter (fun b => a ≠ b ∧ a + b ≠ 0) := by
      intro b hb
      obtain ⟨hbD, hbn⟩ := Finset.mem_sdiff.mp hb
      have hba : b ≠ a ∧ b ≠ -a := by simpa using hbn
      refine Finset.mem_filter.mpr ⟨hbD, hba.1.symm, ?_⟩
      intro hzero
      apply hba.2
      apply add_left_cancel (a := a)
      exact hzero.trans (add_neg_cancel a).symm
    calc
      D.card - 2 ≤ D.card - ({a, -a} : Finset V).card :=
        Nat.sub_le_sub_left Finset.card_le_two _
      _ ≤ (D \ {a, -a}).card := Finset.le_card_sdiff _ _
      _ ≤ _ := Finset.card_le_card hsub
  have hlower : D.card * (D.card - 2) ≤ E.card := by
    calc
      _ = ∑ _a ∈ D, (D.card - 2) := by simp
      _ ≤ ∑ a ∈ D, (D.filter fun b => a ≠ b ∧ a + b ≠ 0).card :=
        Finset.sum_le_sum fun a _ => hrow a
      _ = E.card := hEcard.symm
  have hcover : E ⊆ (D ×ˢ D).filter (fun q =>
      q.1 ≠ q.2 ∧ q.1 + q.2 ≠ 0 ∧ x + (q.1 + q.2) ∈ P) := by
    rintro ⟨a, b⟩ habE
    obtain ⟨habD, hab, hnz⟩ := Finset.mem_filter.mp habE
    obtain ⟨haD, hbD⟩ := Finset.mem_product.mp habD
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨haD, hbD⟩, hab, hnz, hsums a haD b hbD hab hnz⟩
  exact hlower.trans ((Finset.card_le_card hcover).trans
    (covered_unit_pairs_card_le_twice_card hdim D P x hD))

end Erdos104Research

#print axioms Erdos104Research.unit_pair_sum_rigidity
#print axioms Erdos104Research.covered_unit_pairs_card_le_twice_card
#print axioms Erdos104Research.direction_card_mul_sub_two_le_twice_card

/- END FROZEN HELPER: PairSumRigidity.lean -/

/- BEGIN FROZEN HELPER: CountsFromDirections.lean
Full-source SHA256: a1da9c8652e9d00637c4c8527af368adc58de1fc75d5bf03ad5ba5f4ddb1e098
All non-import source text below is copied without alteration. -/

/-!
# Numerical consequences of direction and pair-sum budgets

The geometric idea is attributed to Left to Solve note 759244.
These theorems are conditional helpers, not a proof of Erdős 104.
In an application, `n` is the number of points, `m` the number of
3-rich unit circles, and `d` the number of radial directions.
The pair-sum coverage hypothesis is a genuine additional restriction.
-/

namespace Erdos104Research

theorem quadratic_budget_of_direction_budgets
    {n m d : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hinc : 3 * m ≤ n * d) (hpair : d ^ 2 ≤ 2 * n + 2 * d) :
    9 * m ^ 2 ≤ 6 * n * m + 2 * n ^ 3 := by
  have hscaled := mul_le_mul_of_nonneg_left hpair (sq_nonneg n)
  by_cases h : 2 * n ≤ n * d + 3 * m
  · have hprod := mul_nonneg (sub_nonneg.mpr hinc) (sub_nonneg.mpr h)
    nlinarith
  · have hnd : 0 ≤ n * d := mul_nonneg hn hd
    have hsmall : 3 * m ≤ 2 * n := by linarith
    have hprod := mul_nonneg hm (sub_nonneg.mpr hsmall)
    have hn3 : 0 ≤ n ^ 3 := pow_nonneg hn 3
    nlinarith

theorem square_budget_of_quadratic_budget
    {n m : ℝ} (h : 9 * m ^ 2 ≤ 6 * n * m + 2 * n ^ 3) :
    9 * m ^ 2 ≤ 4 * n ^ 2 * (n + 1) := by
  nlinarith [sq_nonneg (3 * m - 2 * n)]

theorem square_budget_of_direction_budgets
    {n m d : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hinc : 3 * m ≤ n * d) (hpair : d ^ 2 ≤ 2 * n + 2 * d) :
    9 * m ^ 2 ≤ 4 * n ^ 2 * (n + 1) :=
  square_budget_of_quadratic_budget
    (quadratic_budget_of_direction_budgets hn hm hd hinc hpair)

theorem multiplier_bound_of_square_budget
    {n m k : ℝ} (hn : 1 ≤ n)
    (hkn : k ^ 2 ≤ n)
    (h : 9 * m ^ 2 ≤ 4 * n ^ 2 * (n + 1)) :
    k * m ≤ n ^ 2 := by
  have hn0 : 0 ≤ n := by linarith
  have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg k)
  have h2 := mul_le_mul_of_nonneg_right hkn
    (mul_nonneg (sq_nonneg n) (by linarith : 0 ≤ n + 1))
  have h3 : n + 1 ≤ 2 * n := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hn0 3)
  by_contra hbad
  have hlt : n ^ 2 < k * m := lt_of_not_ge hbad
  have hsq := mul_self_lt_mul_self (sq_nonneg n) hlt
  nlinarith [sq_nonneg (n ^ 2)]

theorem isLittleO_sq_of_square_budget
    (m : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n)
    (h : ∀ n : ℕ, 9 * (m n) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1)) :
    m =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  apply Asymptotics.isLittleO_iff_nat_mul_le.mpr
  intro k
  filter_upwards [Filter.eventually_ge_atTop (max 1 (k ^ 2))] with n hn
  rw [Real.norm_of_nonneg (hm n), Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
  apply multiplier_bound_of_square_budget
  · exact_mod_cast (le_max_left 1 (k ^ 2)).trans hn
  · exact_mod_cast (le_max_right 1 (k ^ 2)).trans hn
  · exact h n

theorem isLittleO_sq_of_direction_budgets
    (m d : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n) (hd : ∀ n, 0 ≤ d n)
    (hinc : ∀ n : ℕ, 3 * m n ≤ (n : ℝ) * d n)
    (hpair : ∀ n : ℕ, (d n) ^ 2 ≤ 2 * (n : ℝ) + 2 * d n) :
    m =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2) :=
  isLittleO_sq_of_square_budget m hm fun n =>
    square_budget_of_direction_budgets (Nat.cast_nonneg n) (hm n) (hd n)
      (hinc n) (hpair n)

#print axioms quadratic_budget_of_direction_budgets
#print axioms square_budget_of_quadratic_budget
#print axioms square_budget_of_direction_budgets
#print axioms multiplier_bound_of_square_budget
#print axioms isLittleO_sq_of_square_budget
#print axioms isLittleO_sq_of_direction_budgets

end Erdos104Research

/- END FROZEN HELPER: CountsFromDirections.lean -/

namespace Erdos104Research

/-- A natural-number pair budget implies the real quadratic direction budget.
The inequality d ≤ (d-2)+2 handles d=0 and d=1 without casting truncated
subtraction as real subtraction. -/
theorem real_direction_square_bound_of_nat_pair_budget {d n : ℕ}
    (hpair : d * (d - 2) ≤ 2 * n) :
    (d : ℝ) ^ 2 ≤ 2 * (n : ℝ) + 2 * (d : ℝ) := by
  have hsub : d ≤ (d - 2) + 2 := le_tsub_add
  have hnat : d ^ 2 ≤ 2 * n + 2 * d := by
    calc
      d ^ 2 = d * d := pow_two d
      _ ≤ d * ((d - 2) + 2) := Nat.mul_le_mul_left d hsub
      _ = d * (d - 2) + 2 * d := by rw [Nat.mul_add, Nat.mul_comm d 2]
      _ ≤ 2 * n + 2 * d := Nat.add_le_add_right hpair (2 * d)
  exact_mod_cast hnat

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

open scoped Classical in
/-- A finite unit-circle family satisfies the stated square bound when its
unit directions have full translated coverage of distinct, non-antipodal pair
sums in P. This coverage condition is an additional restriction. -/
theorem structured_family_card_square_le
    (hdim : Module.finrank ℝ V = 2) (P C D : Finset V) (x : V)
    (hunit : ∀ d ∈ D, ‖d‖ = 1)
    (hdegree : ∀ c ∈ C, 3 ≤ (P.filter fun p => p - c ∈ D).card)
    (hcoverage : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → a + b ≠ 0 → x + (a + b) ∈ P) :
    9 * C.card ^ 2 ≤ 4 * P.card ^ 2 * (P.card + 1) := by
  classical
  have hinc_nat : 3 * C.card ≤ P.card * D.card :=
    W15DirectionBudget.three_mul_card_le_point_direction_budget P C D hdegree
  have hpair_nat : D.card * (D.card - 2) ≤ 2 * P.card :=
    direction_card_mul_sub_two_le_twice_card hdim D P x hunit hcoverage
  have hinc : 3 * (C.card : ℝ) ≤ (P.card : ℝ) * (D.card : ℝ) := by
    exact_mod_cast hinc_nat
  have hpair : (D.card : ℝ) ^ 2 ≤ 2 * (P.card : ℝ) + 2 * (D.card : ℝ) :=
    real_direction_square_bound_of_nat_pair_budget hpair_nat
  have hreal : 9 * (C.card : ℝ) ^ 2 ≤
      4 * (P.card : ℝ) ^ 2 * ((P.card : ℝ) + 1) :=
    square_budget_of_direction_budgets (Nat.cast_nonneg P.card)
      (Nat.cast_nonneg C.card) (Nat.cast_nonneg D.card) hinc hpair
  exact_mod_cast hreal

open scoped Classical in
/-- Along any sequence of n-point configurations satisfying the explicit
unit-direction, three-contact, and translated pair-sum coverage hypotheses,
the selected center count is o(n^2). This is a restricted-family theorem. -/
theorem structured_families_isLittleO_sq
    (hdim : Module.finrank ℝ V = 2)
    (P C D : ℕ → Finset V) (x : ℕ → V)
    (hcard : ∀ n : ℕ, (P n).card = n)
    (hunit : ∀ n : ℕ, ∀ d ∈ D n, ‖d‖ = 1)
    (hdegree : ∀ n : ℕ, ∀ c ∈ C n,
      3 ≤ ((P n).filter fun p => p - c ∈ D n).card)
    (hcoverage : ∀ n : ℕ, ∀ a ∈ D n, ∀ b ∈ D n,
      a ≠ b → a + b ≠ 0 → x n + (a + b) ∈ P n) :
    (fun n : ℕ => ((C n).card : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  refine isLittleO_sq_of_square_budget (fun n : ℕ => ((C n).card : ℝ))
    (fun n => Nat.cast_nonneg ((C n).card)) ?_
  intro n
  have hfinite := structured_family_card_square_le hdim (P n) (C n) (D n) (x n)
    (hunit n) (hdegree n) (hcoverage n)
  rw [hcard n] at hfinite
  exact_mod_cast hfinite

end Erdos104Research

#print axioms Erdos104Research.structured_family_card_square_le
#print axioms Erdos104Research.structured_families_isLittleO_sq
