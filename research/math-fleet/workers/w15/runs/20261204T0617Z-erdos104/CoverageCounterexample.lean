import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# A finite certificate against automatic pair-sum coverage

This is a counterexample to automatic translated pair-sum coverage, not a
counterexample to Erdős104. The six explicit rational unit directions cannot
have all their distinct, non-antipodal pair sums translated into any point set
of cardinality at most four. The four points and two centers from the exact
arithmetic example have at least three permitted contacts per center.

The verified PairSumRigidity helper body is copied unchanged below.
Full-source SHA256:
2980e66e4425ce89f43d8d9352c7a8f1ffdbeee76a376551e415e379fac44467
The pair-sum counting idea is credited there to site note759244.
This explicit finite certificate was constructed by math-fleet worker w15.
-/

/- BEGIN FROZEN PairSumRigidity.lean BODY -/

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

/- END FROZEN PairSumRigidity.lean BODY -/

namespace CoverageCounterexample

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def vec (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

theorem vec_eq_iff {x y u v : ℝ} : vec x y = vec u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    exact ⟨congrArg (fun z : Plane => z 0) h, congrArg (fun z : Plane => z 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem vec_sub (x y u v : ℝ) :
    vec x y - vec u v = vec (x - u) (y - v) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem vec_norm_sq (x y : ℝ) : ‖vec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

open scoped Classical in
def sixDirections : Finset Plane :=
  {vec 1 0, vec (-1) 0,
   vec (3 / 5) (4 / 5), vec (3 / 5) (-4 / 5),
   vec (-3 / 5) (4 / 5), vec (-3 / 5) (-4 / 5)}

theorem six_directions_card : sixDirections.card = 6 := by
  classical
  norm_num [sixDirections, vec_eq_iff]

theorem six_directions_unit : ∀ d ∈ sixDirections, ‖d‖ = 1 := by
  classical
  intro d hd
  simp only [sixDirections, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply (sq_eq_sq₀ (norm_nonneg _) (show (0 : ℝ) ≤ 1 by norm_num)).mp
    norm_num [vec_norm_sq]

/-- The established pair-sum budget would require 24 ≤ 8. -/
theorem six_directions_no_translate (P : Finset Plane) (hP : P.card ≤ 4) :
    ¬ ∃ x : Plane, ∀ a ∈ sixDirections, ∀ b ∈ sixDirections,
      a ≠ b → a + b ≠ 0 → x + (a + b) ∈ P := by
  classical
  rintro ⟨x, hx⟩
  have hbudget := Erdos104Research.direction_card_mul_sub_two_le_twice_card
    (show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin)
    sixDirections P x six_directions_unit hx
  have hfalse : (24 : ℕ) ≤ 8 := by
    calc
      24 = sixDirections.card * (sixDirections.card - 2) := by
        rw [six_directions_card]
      _ ≤ 2 * P.card := hbudget
      _ ≤ 2 * 4 := Nat.mul_le_mul_left 2 hP
      _ = 8 := rfl
  norm_num at hfalse

def pointLeft : Plane := vec 0 1
def pointRight : Plane := vec (16 / 5) 1
def pointUpper : Plane := vec (8 / 5) (9 / 5)
def pointLower : Plane := vec (8 / 5) (1 / 5)
def centerLeft : Plane := vec 1 1
def centerRight : Plane := vec (11 / 5) 1

open scoped Classical in
def samplePoints : Finset Plane := {pointLeft, pointRight, pointUpper, pointLower}

open scoped Classical in
def sampleCenters : Finset Plane := {centerLeft, centerRight}

theorem sample_points_card : samplePoints.card = 4 := by
  classical
  norm_num [samplePoints, pointLeft, pointRight, pointUpper, pointLower, vec_eq_iff]

theorem sample_centers_card : sampleCenters.card = 2 := by
  classical
  norm_num [sampleCenters, centerLeft, centerRight, vec_eq_iff]

/-- Six selected unit displacements, followed by the two remaining displacements.
The separate exact-arithmetic note enumerates all circumcircles; this certificate
only records the finite coordinates needed for noncoverage and three contacts. -/
theorem sample_displacement_equalities :
    pointLeft - centerLeft = vec (-1) 0 ∧
    pointUpper - centerLeft = vec (3 / 5) (4 / 5) ∧
    pointLower - centerLeft = vec (3 / 5) (-4 / 5) ∧
    pointRight - centerRight = vec 1 0 ∧
    pointUpper - centerRight = vec (-3 / 5) (4 / 5) ∧
    pointLower - centerRight = vec (-3 / 5) (-4 / 5) ∧
    pointRight - centerLeft = vec (11 / 5) 0 ∧
    pointLeft - centerRight = vec (-11 / 5) 0 := by
  norm_num [pointLeft, pointRight, pointUpper, pointLower, centerLeft, centerRight,
    vec_sub, vec_eq_iff]

open scoped Classical in
/-- Both selected centers have three contacts whose displacements are in D. -/
theorem sample_three_contacts : ∀ c ∈ sampleCenters,
    3 ≤ (samplePoints.filter fun p => p - c ∈ sixDirections).card := by
  classical
  intro c hc
  simp only [sampleCenters, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · have hcard : ({pointLeft, pointUpper, pointLower} : Finset Plane).card = 3 := by
      norm_num [pointLeft, pointUpper, pointLower, vec_eq_iff]
    have hsub : ({pointLeft, pointUpper, pointLower} : Finset Plane) ⊆
        samplePoints.filter (fun p => p - centerLeft ∈ sixDirections) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      all_goals
        norm_num [Finset.mem_filter, samplePoints, pointLeft, pointRight,
          pointUpper, pointLower, centerLeft, sixDirections, vec_sub, vec_eq_iff]
    calc
      3 = ({pointLeft, pointUpper, pointLower} : Finset Plane).card := hcard.symm
      _ ≤ (samplePoints.filter fun p => p - centerLeft ∈ sixDirections).card :=
        Finset.card_le_card hsub
  · have hcard : ({pointRight, pointUpper, pointLower} : Finset Plane).card = 3 := by
      norm_num [pointRight, pointUpper, pointLower, vec_eq_iff]
    have hsub : ({pointRight, pointUpper, pointLower} : Finset Plane) ⊆
        samplePoints.filter (fun p => p - centerRight ∈ sixDirections) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      all_goals
        norm_num [Finset.mem_filter, samplePoints, pointLeft, pointRight,
          pointUpper, pointLower, centerRight, sixDirections, vec_sub, vec_eq_iff]
    calc
      3 = ({pointRight, pointUpper, pointLower} : Finset Plane).card := hcard.symm
      _ ≤ (samplePoints.filter fun p => p - centerRight ∈ sixDirections).card :=
        Finset.card_le_card hsub

theorem sample_points_no_translate :
    ¬ ∃ x : Plane, ∀ a ∈ sixDirections, ∀ b ∈ sixDirections,
      a ≠ b → a + b ≠ 0 → x + (a + b) ∈ samplePoints :=
  six_directions_no_translate samplePoints (by rw [sample_points_card])

end

end CoverageCounterexample

#print axioms CoverageCounterexample.six_directions_card
#print axioms CoverageCounterexample.six_directions_unit
#print axioms CoverageCounterexample.six_directions_no_translate
#print axioms CoverageCounterexample.sample_points_card
#print axioms CoverageCounterexample.sample_centers_card
#print axioms CoverageCounterexample.sample_displacement_equalities
#print axioms CoverageCounterexample.sample_three_contacts
#print axioms CoverageCounterexample.sample_points_no_translate
