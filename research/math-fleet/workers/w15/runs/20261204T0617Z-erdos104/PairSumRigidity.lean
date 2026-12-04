import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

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
