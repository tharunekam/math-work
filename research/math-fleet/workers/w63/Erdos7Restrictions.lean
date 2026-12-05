import Erdos7Support
import DigitBox
import MixedWeightBound

/-!
# A lower bound for mixed moduli in odd covering systems

The finite digit-box estimate and the reciprocal-mass bound imply that any odd
strict covering system must contain at least 39 moduli divisible by two
distinct primes. The final statement uses the original ideal-valued structure.
-/

open scoped BigOperators

namespace Erdos7Research

/-- Recover a finite family of distinct positive odd moduli with its original
residues from the ideal-valued statement of Erdős 7. -/
theorem odd_congruence_data (C : StrictCoveringSystem ℤ)
    (hodd : ∀ i, ¬ C.moduli i ≤ Ideal.span {2}) :
    ∃ S : Finset ℕ, ∃ r : ℕ → ℤ,
      (∀ n ∈ S, 2 ≤ n ∧ n % 2 = 1 ∧ ∃ i, C.moduli i = Ideal.span {(n : ℤ)}) ∧
      ∀ z : ℤ, ∃ n ∈ S, (n : ℤ) ∣ z - r n := by
  classical
  let _ : Fintype C.ι := C.fintypeIndex
  choose m hm hg using fun i => positive_modulus (C.moduli i) (C.ne_bot i) (C.ne_top i)
  have hinj : Function.Injective m := by
    intro i j hij
    apply C.injective_moduli
    rw [hg i, hg j, hij]
  let S := Finset.univ.image m
  let r (n : ℕ) : ℤ := if h : ∃ i, m i = n then C.residue h.choose else 0
  have hres (i : C.ι) : r (m i) = C.residue i := by
    have h : ∃ j, m j = m i := ⟨i, rfl⟩
    dsimp only [r]
    rw [dif_pos h, hinj h.choose_spec]
  refine ⟨S, r, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    refine ⟨hm i, ?_, i, hg i⟩
    have hnd : ¬ 2 ∣ m i := by
      intro hd
      apply hodd i
      rw [hg i]
      apply Ideal.span_le.mpr
      intro z hz
      have heq : z = (m i : ℤ) := hz
      rw [heq]
      exact Ideal.mem_span_singleton.mpr (by exact_mod_cast hd)
    omega
  · intro z
    obtain ⟨i, hi⟩ := covered C.toCoveringSystem z
    refine ⟨m i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
    rw [hres]
    change z - C.residue i ∈ C.moduli i at hi
    rw [hg i] at hi
    exact Ideal.mem_span_singleton.mp hi

#print axioms Erdos7Research.odd_congruence_data

end Erdos7Research

namespace Erdos7Research

/-- The prescribed digit of an integer class is a true base-p digit. -/
theorem slotResidue_lt {bases : Finset ℕ} {height : ℕ → ℕ} (r : ℤ)
    (s : Slot bases height) (hp : 2 ≤ s.1.val) : slotResidue r s < s.1.val := by
  obtain ⟨hlen, hvalid, _⟩ := residueDigits_spec hp (height s.1) r
  have hj : s.2.val < (residueDigits s.1 (height s.1) r).length := by
    rw [hlen]
    exact s.2.isLt
  simpa [slotResidue, List.getElem?_eq_getElem hj] using
    hvalid _ (List.getElem_mem (l := residueDigits s.1 (height s.1) r) hj)

/-- A finite cover of the integers with distinct moduli exceeding one has
mixed-modulus weight at least one. Its weights involve only the prime factors
of the actual modulus, to their actual exponents. -/
theorem congruence_cover_mixed_mass (rows : Finset ℕ) (r : ℕ → ℤ)
    (hn : ∀ n ∈ rows, 2 ≤ n)
    (hcover : ∀ x : ℤ, ∃ n ∈ rows, Int.ModEq (n : ℤ) x (r n)) :
    1 ≤ ∑ n ∈ rows.filter (fun m => m.primeFactors.Nontrivial),
      (1 : ℚ) / (∏ p ∈ n.primeFactors, (p - 1) ^ n.factorization p : ℕ) := by
  classical
  let bases := rows.biUnion Nat.primeFactors
  let height (p : ℕ) := rows.sup (fun m => m.factorization p)
  let kept := rows.filter (fun m => m.primeFactors.Nontrivial)
  have hsub (m : ℕ) (hm : m ∈ rows) : m.primeFactors ⊆ bases :=
    fun _ h => Finset.mem_biUnion.mpr ⟨m, hm, h⟩
  have hpr (p : ℕ) (hp : p ∈ bases) : p.Prime := by
    obtain ⟨m, _, h⟩ := Finset.mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors h
  have hlarge (p : ℕ) (hp : p ∈ bases) : 2 ≤ p := (hpr p hp).two_le
  have hc : (bases : Set ℕ).Pairwise Nat.Coprime := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (hpr p hp) (hpr q hq)).mpr hne
  have hlevel (m : ℕ) (hm : m ∈ rows) (p : ℕ) : m.factorization p ≤ height p :=
    Finset.le_sup (f := fun a => a.factorization p) hm
  let support (m : ℕ) := exponentSlots bases height (fun p => m.factorization p)
  let erased (s : Slot bases height) := slotResidue (r (s.1.val ^ (s.2.val + 1))) s
  have hdiscard (m : ℕ) (hm : m ∈ rows) (habs : m ∉ kept) :
      ∃ s ∈ support m, slotResidue (r m) s = erased s := by
    have hsingle : ¬ m.primeFactors.Nontrivial :=
      fun h => habs (Finset.mem_filter.mpr ⟨hm, h⟩)
    have hpure : IsPrimePow m := by
      by_contra h
      exact hsingle ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (hn m hm)).mp h)
    obtain ⟨p, k, hp, hk, heq⟩ := (isPrimePow_nat_iff m).mp hpure
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hfac : m.factorization p = j + 1 := by
      rw [← heq, hp.factorization_pow, Finsupp.single_eq_same]
    have hpb : p ∈ bases := hsub m hm (by
      change p ∈ m.factorization.support
      exact Finsupp.mem_support_iff.mpr (by omega))
    have hj : j < height p := by have := hlevel m hm p; omega
    let s : Slot bases height := ⟨⟨p, hpb⟩, ⟨j, hj⟩⟩
    refine ⟨s, ?_, ?_⟩
    · change s ∈ Finset.univ.filter (fun z : Slot bases height => z.2.val < m.factorization z.1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change j < m.factorization p; omega⟩
    · change slotResidue (r m) s = slotResidue (r (p ^ (j + 1))) s
      rw [heq]
  have H := integer_cover_mass bases height rows kept id r (fun n p => n.factorization p)
    hlarge hc (fun m hm p _ => hlevel m hm p) (fun m _ p _ => Nat.ordProj_dvd m p) hcover
    support (fun _ _ _ hs => (Finset.mem_filter.mp hs).2)
    erased (fun s => slotResidue_lt _ s (hlarge _ s.1.property)) hdiscard
  refine H.trans_eq ?_
  apply Finset.sum_congr rfl
  intro m hm
  have hrow : m ∈ rows := (Finset.mem_filter.mp hm).1
  have hprod : (∏ s ∈ support m, (s.1.val - 1)) =
      ∏ p ∈ m.primeFactors, (p - 1) ^ m.factorization p := by
    rw [show support m = exponentSlots bases height (fun p => m.factorization p) from rfl,
      exponentSlots_product bases height _ (fun p _ => hlevel m hrow p)]
    symm
    apply Finset.prod_subset (hsub m hrow)
    intro p _ hp
    have hnot : p ∉ m.factorization.support := by simpa using hp
    rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]
  rw [hprod]

end Erdos7Research

namespace Erdos7Research

/-- The digit product denominator counts the prime factors with multiplicity. -/
theorem adjustedDenominator_eq_prime_product (n : ℕ) :
    (∏ p ∈ n.primeFactors, (p - 1) ^ n.factorization p) = adjustedDenominator n := by
  simpa only [adjustedDenominator, Nat.toFinset_factors, Nat.primeFactorsList_count_eq]
    using (Finset.prod_list_map_count n.primeFactorsList (fun p => p - 1)).symm

/-- Two distinct prime factors ensure that the finite census counts the modulus. -/
theorem mixedModulus_of_primeFactors_nontrivial {n : ℕ} (h : n.primeFactors.Nontrivial) :
    mixedModulus n = true := by
  obtain ⟨p, hp, q, hq, hpq⟩ := h
  have hlist (a : ℕ) (ha : a ∈ n.primeFactors) : a ∈ n.primeFactorsList := by
    exact Nat.mem_primeFactors_iff_mem_primeFactorsList.mp ha
  unfold mixedModulus
  apply List.any_eq_true.mpr
  by_cases heq : p = n.minFac
  · refine ⟨q, hlist q hq, ?_⟩
    have hne : q ≠ n.minFac := fun h => hpq (heq.trans h.symm)
    simp [hne]
  · exact ⟨p, hlist p hp, by simp [heq]⟩

/-- At least 39 distinct moduli with at least two different prime factors are
necessary for a finite odd covering system of the integers. -/
theorem integer_odd_cover_mixed_count (rows : Finset ℕ) (r : ℕ → ℤ)
    (hn : ∀ n ∈ rows, 2 ≤ n) (ho : ∀ n ∈ rows, n % 2 = 1)
    (hcover : ∀ x : ℤ, ∃ n ∈ rows, Int.ModEq (n : ℤ) x (r n)) :
    39 ≤ (rows.filter (fun n => n.primeFactors.Nontrivial)).card := by
  classical
  by_contra! h
  have lower := congruence_cover_mixed_mass rows r hn hcover
  simp_rw [adjustedDenominator_eq_prime_product] at lower
  have upper := mixed_mass_of_card_le_38 (rows.filter (fun n => n.primeFactors.Nontrivial))
    (fun n h => ho n (Finset.mem_filter.mp h).1)
    (fun _ h => mixedModulus_of_primeFactors_nontrivial (Finset.mem_filter.mp h).2)
    (by omega)
  have := lower.trans upper
  norm_num at this

end Erdos7Research

#print axioms Erdos7Research.slotResidue_lt
#print axioms Erdos7Research.congruence_cover_mixed_mass
#print axioms Erdos7Research.adjustedDenominator_eq_prime_product
#print axioms Erdos7Research.mixedModulus_of_primeFactors_nontrivial
#print axioms Erdos7Research.integer_odd_cover_mixed_count

namespace Erdos7Research

/-- The ideal-valued hypotheses in the registered Erdős 7 statement force at
least 39 distinct mixed positive generators among the moduli of the cover. -/
theorem strict_odd_cover_has_39_mixed_moduli (C : StrictCoveringSystem ℤ)
    (h : ∀ i, ¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤) :
    ∃ S : Finset ℕ, (∀ n ∈ S, ∃ i, C.moduli i = Ideal.span {(n : ℤ)}) ∧
      39 ≤ (S.filter (fun n => n.primeFactors.Nontrivial)).card := by
  obtain ⟨S, r, hs, hc⟩ := odd_congruence_data C (fun i => (h i).1)
  refine ⟨S, fun n hn => (hs n hn).2.2, ?_⟩
  apply integer_odd_cover_mixed_count S r (fun n hn => (hs n hn).1)
    (fun n hn => (hs n hn).2.1)
  intro x
  obtain ⟨n, hn, hx⟩ := hc x
  refine ⟨n, hn, Int.modEq_iff_dvd.mpr ?_⟩
  simpa only [neg_sub] using dvd_neg.mpr hx

#print axioms Erdos7Research.strict_odd_cover_has_39_mixed_moduli

end Erdos7Research
