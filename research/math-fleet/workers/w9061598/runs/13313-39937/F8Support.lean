import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.Fermat

/-! # A fifth repeated prime forced by the other Brent–Pollard factor of F₈ -/

namespace E1052Simultaneous.F8Support

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1

theorem large_seed_residue {p a : ℕ} (hp : p.Prime) (hne : p ≠ 2)
    (ha : a % 512 = 256) (hd : p ∣ 2 ^ a + 1) : p % 512 = 1 := by
  have hm : a = (a / 256) * 256 := by omega
  have hd' : p ∣ (2 ^ (a / 256)) ^ (2 ^ 8) + 1 := by
    rw [← Nat.pow_mul]
    simpa only [show (2 : ℕ) ^ 8 = 256 from rfl, ← hm] using hd
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt (n := 8) hp hne hd'
  change p = k * 512 + 1 at hk
  omega

theorem forced_f8_support {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hfloor : ∀ q ∈ S, 128 ≤ q) (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (ha : padicValNat 2 n % 512 = 256)
    (hP : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321) (hR : Nat.Prime 6813678835133) (hV : Nat.Prime 6858383112618019943789085627966716441736433191317) :
    93461639715357977769163558199606896584051237541638188580280321 ∈ S ∨ ({6813678835133, 6858383112618019943789085627966716441736433191317} : Finset ℕ) ⊆ S := by
  have h2n := even_two_of_48 (n := n) (by omega : 48 ≤ padicValNat 2 n)
  have seed := ufac hn Nat.prime_two h2n
  rw [Nat.factorization_def n Nat.prime_two] at seed
  have hpF : 93461639715357977769163558199606896584051237541638188580280321 ∣ 2 ^ 256 + 1 := by decide +kernel
  have hpn : 93461639715357977769163558199606896584051237541638188580280321 ∣ n :=
    odd_dvd_of_two_mul hP (by decide +kernel) ((hpF.trans (layer (d := 256) ha)).trans seed)
  by_cases inside : 93461639715357977769163558199606896584051237541638188580280321 ∈ S
  · exact Or.inl inside
  · have pos := hP.factorization_pos_of_dvd hn.2.ne' hpn
    have less : ¬2 ≤ n.factorization 93461639715357977769163558199606896584051237541638188580280321 := fun h => inside
      ((hS _).mpr ⟨hP, by decide +kernel, (hP.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    have h1 : n.factorization 93461639715357977769163558199606896584051237541638188580280321 = 1 := by omega
    have succ : 93461639715357977769163558199606896584051237541638188580280321 + 1 ∣ 2*n := by simpa only [h1, pow_one] using ufac hn hP hpn
    have mark {x : ℕ} (hx : x.Prime) (hx2 : x ≠ 2) (hx5 : x ≠ 5)
        (hres : 3 ∣ 1+x) (hd : x ∣ 93461639715357977769163558199606896584051237541638188580280321+1) : x ∈ S :=
      mem_S_of_mod3_two hn hS hfloor h3 h5 hx hx2 hx5 (odd_dvd_of_two_mul hx hx2 (hd.trans succ)) hres
    refine Or.inr (Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr ?_))
    · exact mark hR (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact mark hV (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cardinality_dichotomy {S : Finset ℕ} {a : ℕ} (ha : a % 512 = 256)
    (marked : ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S)
    (allprime : ∀ z ∈ S, z.Prime ∧ z ≠ 2)
    (old : ∃ z ∈ S, z ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) ∧ z % 3 = 2 ∧ z ∣ 2 ^ a + 1)
    (new : 93461639715357977769163558199606896584051237541638188580280321 ∈ S ∨ ({6813678835133, 6858383112618019943789085627966716441736433191317} : Finset ℕ) ⊆ S) :
    5 ≤ S.card ∧ (93461639715357977769163558199606896584051237541638188580280321 ∉ S → 6 ≤ S.card) := by
  obtain ⟨z,hz,oldoutside,hz3,hzdvd⟩ := old
  have hz512 := large_seed_residue (allprime z hz).1 (allprime z hz).2 ha hzdvd
  have five (hP : 93461639715357977769163558199606896584051237541638188580280321 ∈ S) : 5 ≤ S.card := by
    let T : Finset ℕ := {93461639715357977769163558199606896584051237541638188580280321, 13313, 39937, 1238926361552897}
    have hT : T ⊆ S := Finset.insert_subset hP marked
    have out : z ∉ T := by
      intro hm
      rcases Finset.mem_insert.mp hm with eq | inside
      · subst z
        exact (by decide +kernel : ¬ 93461639715357977769163558199606896584051237541638188580280321 % 3 = 2) hz3
      · exact oldoutside inside
    have hC : T.card = 4 := by decide +kernel
    have bound := Finset.card_le_card (Finset.insert_subset hz hT)
    rw [Finset.card_insert_of_notMem out, hC] at bound
    exact bound
  have six (hRV : ({6813678835133, 6858383112618019943789085627966716441736433191317} : Finset ℕ) ⊆ S) : 6 ≤ S.card := by
    let T : Finset ℕ := {6813678835133, 6858383112618019943789085627966716441736433191317, 13313, 39937, 1238926361552897}
    have hT : T ⊆ S := Finset.insert_subset (hRV (by simp)) (Finset.insert_subset (hRV (by simp)) marked)
    have out : z ∉ T := by
      intro hm
      rcases Finset.mem_insert.mp hm with eq | inside
      · subst z
        exact (by decide +kernel : ¬ 6813678835133 % 512 = 1) hz512
      rcases Finset.mem_insert.mp inside with eq | more
      · subst z
        exact (by decide +kernel : ¬ 6858383112618019943789085627966716441736433191317 % 512 = 1) hz512
      · exact oldoutside more
    have hC : T.card = 5 := by decide +kernel
    have bound := Finset.card_le_card (Finset.insert_subset hz hT)
    rw [Finset.card_insert_of_notMem out, hC] at bound
    exact bound
  rcases new with hp | hrv
  · exact ⟨five hp, fun no => (no hp).elim⟩
  · exact ⟨by have := six hrv; omega, fun _ => six hrv⟩

#print axioms cardinality_dichotomy
end E1052Simultaneous.F8Support
