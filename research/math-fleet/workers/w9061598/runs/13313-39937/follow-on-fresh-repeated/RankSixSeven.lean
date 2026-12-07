import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# A fresh repeated divisor raises the Fermat support ranks

The private Lucas certificates come from @gdyan2022's accepted upstream PR #81811
(Apache-2.0), which credits Asher Lanzone's earlier first-child argument.
-/
namespace E1052FreshRank

private theorem pow_binary {M : Type*} [Monoid M] (z : M) (n : ℕ) :
    z^n = npowBinRec n z := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [pow_succ, npowBinRec_succ, ih]

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (hp : ∀ p ∈ L, Nat.Prime p) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons p L ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp p List.mem_cons_self)).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hp r (List.mem_cons_of_mem p hr)) h))

private theorem lucas_factors (n : ℕ) (b : ZMod n) (L : List ℕ)
    (hs : L.prod = n-1)
    (hp : ∀ p ∈ L, Nat.Prime p)
    (hfull : npowBinRec (n-1) b = 1)
    (hshort : L.all (fun p => decide (npowBinRec ((n-1)/p) b ≠ 1)) = true) :
    n.Prime := by
  apply lucas_primality n b
  · rwa [pow_binary]
  · intro q hq hd
    rw [← hs] at hd
    have hmem := prime_mem_factors hq L hp hd
    rw [pow_binary]
    exact of_decide_eq_true (List.all_eq_true.mp hshort q hmem)


private theorem prime_131032285291 : Nat.Prime 131032285291 := by
  apply lucas_factors 131032285291 2 [2, 3, 3, 5, 32363, 44987]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_6813678835133 : Nat.Prime 6813678835133 := by
  apply lucas_factors 6813678835133 2 [2, 2, 13, 131032285291]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_131032285291
  · decide +kernel
  · decide +kernel

private theorem prime_1827937 : Nat.Prime 1827937 := by
  apply lucas_factors 1827937 7 [2, 2, 2, 2, 2, 3, 3, 11, 577]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_1642657 : Nat.Prime 1642657 := by
  apply lucas_factors 1642657 5 [2, 2, 2, 2, 2, 3, 71, 241]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_2020468111 : Nat.Prime 2020468111 := by
  apply lucas_factors 2020468111 15 [2, 3, 5, 41, 1642657]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_1642657
  · decide +kernel
  · decide +kernel

private theorem prime_11051587 : Nat.Prime 11051587 := by
  apply lucas_factors 11051587 2 [2, 3, 3, 3, 7, 13, 13, 173]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_2084307205027 : Nat.Prime 2084307205027 := by
  apply lucas_factors 2084307205027 3 [2, 3, 17, 43, 43, 11051587]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_11051587
  · decide +kernel
  · decide +kernel

private theorem prime_1396485827368091 : Nat.Prime 1396485827368091 := by
  apply lucas_factors 1396485827368091 2 [2, 5, 67, 2084307205027]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_2084307205027
  · decide +kernel
  · decide +kernel

private theorem prime_595163623 : Nat.Prime 595163623 := by
  apply lucas_factors 595163623 3 [2, 3, 6173, 16069]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_2324748392237119 : Nat.Prime 2324748392237119 := by
  apply lucas_factors 2324748392237119 3 [2, 3, 509, 1279, 595163623]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_595163623
  · decide +kernel
  · decide +kernel

private theorem prime_6858383112618019943789085627966716441736433191317 : Nat.Prime 6858383112618019943789085627966716441736433191317 := by
  apply lucas_factors 6858383112618019943789085627966716441736433191317 2 [2, 2, 11, 13, 1827937, 2020468111, 1396485827368091, 2324748392237119]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_1827937
    · exact prime_2020468111
    · exact prime_1396485827368091
    · exact prime_2324748392237119
  · decide +kernel
  · decide +kernel

private theorem prime_876769 : Nat.Prime 876769 := by
  apply lucas_factors 876769 7 [2, 2, 2, 2, 2, 3, 9133]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_31618624099079 : Nat.Prime 31618624099079 := by
  apply lucas_factors 31618624099079 17 [2, 1789, 10079, 876769]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_876769
  · decide +kernel
  · decide +kernel

private theorem prime_10608557 : Nat.Prime 10608557 := by
  apply lucas_factors 10608557 2 [2, 2, 7, 223, 1699]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_100297 : Nat.Prime 100297 := by
  apply lucas_factors 100297 13 [2, 2, 2, 3, 3, 7, 199]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_1604753 : Nat.Prime 1604753 := by
  apply lucas_factors 1604753 3 [2, 2, 2, 2, 100297]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl
    · norm_num1
    · exact prime_100297
  · decide +kernel
  · decide +kernel

private theorem prime_41723579 : Nat.Prime 41723579 := by
  apply lucas_factors 41723579 2 [2, 13, 1604753]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_1604753
  · decide +kernel
  · decide +kernel

private theorem prime_83447159 : Nat.Prime 83447159 := by
  apply lucas_factors 83447159 11 [2, 41723579]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · norm_num1
    · exact prime_41723579
  · decide +kernel
  · decide +kernel

private theorem prime_25353082741699 : Nat.Prime 25353082741699 := by
  apply lucas_factors 25353082741699 2 [2, 3, 3, 16879, 83447159]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_83447159
  · decide +kernel
  · decide +kernel

private theorem prime_10948139 : Nat.Prime 10948139 := by
  apply lucas_factors 10948139 2 [2, 23, 29, 29, 283]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · decide +kernel
  · decide +kernel

private theorem prime_6130957841 : Nat.Prime 6130957841 := by
  apply lucas_factors 6130957841 3 [2, 2, 2, 2, 5, 7, 10948139]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_10948139
  · decide +kernel
  · decide +kernel

private theorem prime_220714482277 : Nat.Prime 220714482277 := by
  apply lucas_factors 220714482277 5 [2, 2, 3, 3, 6130957841]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_6130957841
  · decide +kernel
  · decide +kernel

private theorem prime_9243081088796207 : Nat.Prime 9243081088796207 := by
  apply lucas_factors 9243081088796207 5 [2, 20939, 220714482277]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_220714482277
  · decide +kernel
  · decide +kernel

private theorem prime_1057372046781162536274034354686893329625329 : Nat.Prime 1057372046781162536274034354686893329625329 := by
  apply lucas_factors 1057372046781162536274034354686893329625329 11 [2, 2, 2, 2, 3, 8861, 10608557, 25353082741699, 9243081088796207]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_10608557
    · exact prime_25353082741699
    · exact prime_9243081088796207
  · decide +kernel
  · decide +kernel

private theorem prime_93461639715357977769163558199606896584051237541638188580280321 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 := by
  apply lucas_factors 93461639715357977769163558199606896584051237541638188580280321 43 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 13, 31618624099079, 1057372046781162536274034354686893329625329]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_31618624099079
    · exact prime_1057372046781162536274034354686893329625329
  · decide +kernel
  · decide +kernel

end E1052FreshRank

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

namespace E1052FreshRank

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1

theorem repeated_cardinality {n x : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hfloor : ∀ q ∈ S, 128 ≤ q) (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (marked : ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S)
    (ha : padicValNat 2 n % 512 = 256) (h13 : 13 ∣ padicValNat 2 n)
    (hx : x ∈ S) (hx128 : x % 128 = 1) (fresh : ¬x ∣ (2 * 3 * 5 * 7 * 19 * 31 * 223 * 607 * (2 ^ 3328 + 1) : ℕ)) :
    6 ≤ S.card ∧ (93461639715357977769163558199606896584051237541638188580280321 ∉ S → ({6813678835133, 6858383112618019943789085627966716441736433191317} : Finset ℕ) ⊆ S ∧ 7 ≤ S.card) := by
  classical
  have force := E1052Simultaneous.F8Support.forced_f8_support hn hS hfloor h3 h5 ha
    prime_93461639715357977769163558199606896584051237541638188580280321 prime_6813678835133 prime_6858383112618019943789085627966716441736433191317
  have disjoint {z : ℕ} (hz : z ∣ (2 * 3 * 5 * 7 * 19 * 31 * 223 * 607 * (2 ^ 3328 + 1) : ℕ)) : z ≠ x := fun e => fresh (e ▸ hz)
  have markedE : ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S.erase x := by
    intro z hz
    refine Finset.mem_erase.mpr ⟨disjoint ?_, marked hz⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with e | e | e <;> subst z <;> decide +kernel
  have allE : ∀ z ∈ S.erase x, z.Prime ∧ z ≠ 2 := by
    intro z hz
    obtain ⟨hp, h2, _⟩ := (hS z).mp (Finset.mem_of_mem_erase hz)
    exact ⟨hp, h2⟩
  have h2n := even_two_of_48 (n := n) (by omega : 48 ≤ padicValNat 2 n)
  have seed := ufac hn Nat.prime_two h2n
  rw [Nat.factorization_def _ Nat.prime_two] at seed
  obtain ⟨u, hu, hu2, hu5, h3u, hd, sep⟩ := exists_prime_cofactor_3328
  have hdu := hd.trans (seed_3328_dvd ha h13)
  have hun := odd_dvd_of_two_mul hu hu2 (hdu.trans seed)
  have hum := mem_S_of_mod3_two hn hS hfloor h3 h5 hu hu2 hu5 hun (dvd_one_add_of_mod3_two h3u)
  have outside : u ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) := by
    intro mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h | h | h <;> subst u <;> exact sep (by decide +kernel)
  have hOld : ∃ z ∈ S.erase x, z ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) ∧ z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1 :=
    ⟨u, Finset.mem_erase.mpr ⟨disjoint (hd.trans (Nat.dvd_mul_left _ _)), hum⟩, outside, h3u, hdu⟩
  have alternative : 93461639715357977769163558199606896584051237541638188580280321 ∈ S.erase x ∨ ({6813678835133, 6858383112618019943789085627966716441736433191317} : Finset ℕ) ⊆ S.erase x := by
    rcases force with hP | hRV
    · exact Or.inl (Finset.mem_erase.mpr ⟨disjoint (by decide +kernel), hP⟩)
    · refine Or.inr ?_
      intro z hz
      have hmod : z % 128 ≠ 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with e | e <;> subst z <;> decide +kernel
      exact Finset.mem_erase.mpr ⟨fun e => hmod (e.symm ▸ hx128), hRV hz⟩
  obtain ⟨h5E, h6E⟩ := E1052Simultaneous.F8Support.cardinality_dichotomy ha markedE allE hOld alternative
  have cardE := Finset.card_erase_of_mem hx
  have positive : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
  refine ⟨by omega, ?_⟩
  intro hp
  have hPout : 93461639715357977769163558199606896584051237541638188580280321 ∉ S.erase x := fun h => hp (Finset.mem_of_mem_erase h)
  have seven := h6E hPout
  exact ⟨force.resolve_left hp, by omega⟩

end E1052FreshRank

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-- The second prime factor of the eighth Fermat number repeats. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 5815 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 16 →
    ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S →
    (∃ r ∈ S, r ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) ∧
      r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2 ^ padicValNat 2 n + 1) →
    13313 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n % 512 = 256 → 13 ∣ padicValNat 2 n →
    (n.factorization 1238926361552897 % 16 = 8 ∨ 64 ∣ n.factorization 1238926361552897) →
    n.factorization 13313 % 128 = 64 →
    n.factorization 39937 % 128 = 64 →
    ∀ p q r s : ℕ, [p,q,r,s].Nodup →
    p ∣ ((13313 ^ 64 + 1) / 2 : ℕ) → q ∣ ((13313 ^ 64 + 1) / 2 : ℕ) → r ∣ ((39937 ^ 64 + 1) / 2 : ℕ) → s ∣ ((39937 ^ 64 + 1) / 2 : ℕ) →
    (∀ x ∈ [p,q,r,s], x.Prime ∧ x ∣ n ∧ 12582913 < x ∧ x % 128 = 1 ∧ ¬x ∣ (2 * 3 * 5 * 7 * 19 * 31 * 223 * 607 * (2 ^ 3328 + 1) : ℕ)) →
    (∃ x ∈ [p,q,r,s], x ∈ S) → 5 ≤ S.card →
    93461639715357977769163558199606896584051237541638188580280321 ∈ S → 6 ≤ S.card →
    padicValNat 2 n ≤ A

/-- The second prime factor of the eighth Fermat number is simple. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 5815 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 16 →
    ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S →
    (∃ r ∈ S, r ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) ∧
      r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2 ^ padicValNat 2 n + 1) →
    13313 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n % 512 = 256 → 13 ∣ padicValNat 2 n →
    (n.factorization 1238926361552897 % 16 = 8 ∨ 64 ∣ n.factorization 1238926361552897) →
    n.factorization 13313 % 128 = 64 →
    n.factorization 39937 % 128 = 64 →
    ∀ p q r s : ℕ, [p,q,r,s].Nodup →
    p ∣ ((13313 ^ 64 + 1) / 2 : ℕ) → q ∣ ((13313 ^ 64 + 1) / 2 : ℕ) → r ∣ ((39937 ^ 64 + 1) / 2 : ℕ) → s ∣ ((39937 ^ 64 + 1) / 2 : ℕ) →
    (∀ x ∈ [p,q,r,s], x.Prime ∧ x ∣ n ∧ 12582913 < x ∧ x % 128 = 1 ∧ ¬x ∣ (2 * 3 * 5 * 7 * 19 * 31 * 223 * 607 * (2 ^ 3328 + 1) : ℕ)) →
    (∃ x ∈ [p,q,r,s], x ∈ S) → 5 ≤ S.card →
    93461639715357977769163558199606896584051237541638188580280321 ∉ S → ({6813678835133, 6858383112618019943789085627966716441736433191317} : Finset ℕ) ⊆ S → 7 ≤ S.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  rintro ⟨A1, step1⟩ ⟨A2, step2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hnsf S hS hfloor hadm h3 h5 h7 h19 h31 h223 h607 hEnl hSmall hBudget hthick h4 h16 hmarked hr h13 ha513 h13a hF hA hB
  intro p q r s hnodup hpa hqa hrb hsb all hrep oldcard
  obtain ⟨x, hx, hxS⟩ := hrep
  have repeated : ∃ y ∈ [p,q,r,s], y ∈ S := ⟨x, hx, hxS⟩
  have hshape := all x hx
  obtain ⟨six, further⟩ := E1052FreshRank.repeated_cardinality hn hS (fun z hz => le_trans (by decide : 128 ≤ 5815) (hfloor z hz).1)
    h3 h5 hmarked ha513 h13a hxS hshape.2.2.2.1 hshape.2.2.2.2
  by_cases hp : 93461639715357977769163558199606896584051237541638188580280321 ∈ S
  · exact (step1 n hn hnsf S hS hfloor hadm h3 h5 h7 h19 h31 h223 h607 hEnl hSmall hBudget hthick h4 h16 hmarked hr h13 ha513 h13a hF hA hB p q r s hnodup hpa hqa hrb hsb all repeated oldcard hp six).trans (le_max_left _ _)
  · obtain ⟨both, seven⟩ := further hp
    exact (step2 n hn hnsf S hS hfloor hadm h3 h5 h7 h19 h31 h223 h607 hEnl hSmall hBudget hthick h4 h16 hmarked hr h13 ha513 h13a hF hA hB p q r s hnodup hpa hqa hrb hsb all repeated oldcard hp both seven).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
