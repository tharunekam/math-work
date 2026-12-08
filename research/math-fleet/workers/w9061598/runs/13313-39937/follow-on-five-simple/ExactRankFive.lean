import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Classification of the five repeated factors when the fresh primes are simple

The private Lucas certificates come from @gdyan2022's accepted upstream PR #81811
(Apache-2.0), which credits Asher Lanzone's earlier first-child argument.
-/
namespace E1052FiveRank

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

private theorem lucas_factors (n b : ℕ) (L : List ℕ) (hs : L.prod = n - 1)
    (hp : ∀ p ∈ L, Nat.Prime p) (hfull : (b : ZMod n) ^ (n - 1) = 1)
    (hshort : ∀ q ∈ L, (b : ZMod n) ^ ((n - 1) / q) ≠ 1) : n.Prime := by
  apply lucas_primality n (b : ZMod n) hfull
  intro q hq hd
  exact hshort q (prime_mem_factors hq L hp (hs.symm ▸ hd))

set_option maxHeartbeats 2000000 in
private theorem prime_131032285291 : Nat.Prime 131032285291 := by
  apply lucas_factors 131032285291 2 [2, 3, 3, 5, 32363, 44987]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · change (2 : ZMod 131032285291) ^ 131032285290 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · have reduced : (2 : ZMod 131032285291) ^ 65516142645 = 131032285290 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 131032285291) ^ 43677428430 = 85938292266 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 131032285291) ^ 26206457058 = 115636734432 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 131032285291) ^ 4048830 = 7259680624 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 131032285291) ^ 2912670 = 130833803359 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_6813678835133 : Nat.Prime 6813678835133 := by
  apply lucas_factors 6813678835133 2 [2, 2, 13, 131032285291]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_131032285291
  · change (2 : ZMod 6813678835133) ^ 6813678835132 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · have reduced : (2 : ZMod 6813678835133) ^ 3406839417566 = 6813678835132 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 6813678835133) ^ 524129141164 = 3815668333637 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 6813678835133) ^ 52 = 6571596182716 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_1827937 : Nat.Prime 1827937 := by
  apply lucas_factors 1827937 7 [2, 2, 2, 2, 2, 3, 3, 11, 577]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · change (7 : ZMod 1827937) ^ 1827936 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have reduced : (7 : ZMod 1827937) ^ 913968 = 1827936 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (7 : ZMod 1827937) ^ 609312 = 1678229 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (7 : ZMod 1827937) ^ 166176 = 1719328 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (7 : ZMod 1827937) ^ 3168 = 398608 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_1642657 : Nat.Prime 1642657 := by
  apply lucas_factors 1642657 5 [2, 2, 2, 2, 2, 3, 71, 241]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · change (5 : ZMod 1642657) ^ 1642656 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have reduced : (5 : ZMod 1642657) ^ 821328 = 1642656 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (5 : ZMod 1642657) ^ 547552 = 1042936 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (5 : ZMod 1642657) ^ 23136 = 851820 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (5 : ZMod 1642657) ^ 6816 = 389986 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_2020468111 : Nat.Prime 2020468111 := by
  apply lucas_factors 2020468111 15 [2, 3, 5, 41, 1642657]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_1642657
  · change (15 : ZMod 2020468111) ^ 2020468110 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · have reduced : (15 : ZMod 2020468111) ^ 1010234055 = 2020468110 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (15 : ZMod 2020468111) ^ 673489370 = 303610636 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (15 : ZMod 2020468111) ^ 404093622 = 768847112 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (15 : ZMod 2020468111) ^ 49279710 = 1141969197 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (15 : ZMod 2020468111) ^ 1230 = 1992014272 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_11051587 : Nat.Prime 11051587 := by
  apply lucas_factors 11051587 2 [2, 3, 3, 3, 7, 13, 13, 173]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · change (2 : ZMod 11051587) ^ 11051586 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · have reduced : (2 : ZMod 11051587) ^ 5525793 = 11051586 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 11051587) ^ 3683862 = 2300645 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 11051587) ^ 1578798 = 3931084 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 11051587) ^ 850122 = 9828796 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 11051587) ^ 63882 = 3080915 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_2084307205027 : Nat.Prime 2084307205027 := by
  apply lucas_factors 2084307205027 3 [2, 3, 17, 43, 43, 11051587]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_11051587
  · change (3 : ZMod 2084307205027) ^ 2084307205026 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · have reduced : (3 : ZMod 2084307205027) ^ 1042153602513 = 2084307205026 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (3 : ZMod 2084307205027) ^ 694769068342 = 816249997081 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (3 : ZMod 2084307205027) ^ 122606306178 = 531963867805 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (3 : ZMod 2084307205027) ^ 48472260582 = 463518304029 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (3 : ZMod 2084307205027) ^ 188598 = 1133227405150 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_1396485827368091 : Nat.Prime 1396485827368091 := by
  apply lucas_factors 1396485827368091 2 [2, 5, 67, 2084307205027]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_2084307205027
  · change (2 : ZMod 1396485827368091) ^ 1396485827368090 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have reduced : (2 : ZMod 1396485827368091) ^ 698242913684045 = 1396485827368090 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 1396485827368091) ^ 279297165473618 = 1346772324616554 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 1396485827368091) ^ 20843072050270 = 330049883806726 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 1396485827368091) ^ 670 = 662764787696835 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_595163623 : Nat.Prime 595163623 := by
  apply lucas_factors 595163623 3 [2, 3, 6173, 16069]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · change (3 : ZMod 595163623) ^ 595163622 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have reduced : (3 : ZMod 595163623) ^ 297581811 = 595163622 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (3 : ZMod 595163623) ^ 198387874 = 44477195 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (3 : ZMod 595163623) ^ 96414 = 89657013 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (3 : ZMod 595163623) ^ 37038 = 191009797 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_2324748392237119 : Nat.Prime 2324748392237119 := by
  apply lucas_factors 2324748392237119 3 [2, 3, 509, 1279, 595163623]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_595163623
  · change (3 : ZMod 2324748392237119) ^ 2324748392237118 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · have reduced : (3 : ZMod 2324748392237119) ^ 1162374196118559 = 2324748392237118 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (3 : ZMod 2324748392237119) ^ 774916130745706 = 2005802508725921 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (3 : ZMod 2324748392237119) ^ 4567285642902 = 1502591593600936 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (3 : ZMod 2324748392237119) ^ 1817629704642 = 1249622923650948 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (3 : ZMod 2324748392237119) ^ 3906066 = 1891116689477193 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_6858383112618019943789085627966716441736433191317 : Nat.Prime 6858383112618019943789085627966716441736433191317 := by
  apply lucas_factors 6858383112618019943789085627966716441736433191317 2 [2, 2, 11, 13, 1827937, 2020468111, 1396485827368091, 2324748392237119]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_1827937
    · exact prime_2020468111
    · exact prime_1396485827368091
    · exact prime_2324748392237119
  · change (2 : ZMod 6858383112618019943789085627966716441736433191317) ^ 6858383112618019943789085627966716441736433191316 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have reduced : (2 : ZMod 6858383112618019943789085627966716441736433191317) ^ 3429191556309009971894542813983358220868216595658 = 6858383112618019943789085627966716441736433191316 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 6858383112618019943789085627966716441736433191317) ^ 623489373874365449435371420724246949248766653756 = 1524114007898601288920271074361284289461691778415 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 6858383112618019943789085627966716441736433191317) ^ 527567931739847687983775817535901264748956399332 = 3540869497961368556541634824948595480874734220533 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 6858383112618019943789085627966716441736433191317) ^ 3751980025907905985703602272926647057166868 = 4668866237735447058593323283527768643875903511473 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 6858383112618019943789085627966716441736433191317) ^ 3394452540616227495504919467628616506156 = 2493740922664954647196195741816734576505684472984 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 6858383112618019943789085627966716441736433191317) ^ 4911172729582067904928685445780476 = 6473569865026091891118402395272311181649418015168 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 6858383112618019943789085627966716441736433191317) ^ 2950161460706789730037913003520364 = 4303883149006320675026614258590116262887128323907 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_876769 : Nat.Prime 876769 := by
  apply lucas_factors 876769 7 [2, 2, 2, 2, 2, 3, 9133]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
  · change (7 : ZMod 876769) ^ 876768 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · have reduced : (7 : ZMod 876769) ^ 438384 = 876768 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (7 : ZMod 876769) ^ 292256 = 792741 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (7 : ZMod 876769) ^ 96 = 26380 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_31618624099079 : Nat.Prime 31618624099079 := by
  apply lucas_factors 31618624099079 17 [2, 1789, 10079, 876769]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_876769
  · change (17 : ZMod 31618624099079) ^ 31618624099078 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have reduced : (17 : ZMod 31618624099079) ^ 15809312049539 = 31618624099078 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (17 : ZMod 31618624099079) ^ 17673909502 = 29562617958060 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (17 : ZMod 31618624099079) ^ 3137079482 = 2567499220655 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (17 : ZMod 31618624099079) ^ 36062662 = 2430134149481 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_10608557 : Nat.Prime 10608557 := by
  apply lucas_factors 10608557 2 [2, 2, 7, 223, 1699]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · change (2 : ZMod 10608557) ^ 10608556 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have reduced : (2 : ZMod 10608557) ^ 5304278 = 10608556 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 10608557) ^ 1515508 = 1882900 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 10608557) ^ 47572 = 5714002 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 10608557) ^ 6244 = 7016811 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_100297 : Nat.Prime 100297 := by
  apply lucas_factors 100297 13 [2, 2, 2, 3, 3, 7, 199]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · change (13 : ZMod 100297) ^ 100296 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have reduced : (13 : ZMod 100297) ^ 50148 = 100296 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (13 : ZMod 100297) ^ 33432 = 62984 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (13 : ZMod 100297) ^ 14328 = 30832 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (13 : ZMod 100297) ^ 504 = 98505 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_1604753 : Nat.Prime 1604753 := by
  apply lucas_factors 1604753 3 [2, 2, 2, 2, 100297]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl
    · norm_num1
    · exact prime_100297
  · change (3 : ZMod 1604753) ^ 1604752 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl
    · have reduced : (3 : ZMod 1604753) ^ 802376 = 1604752 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (3 : ZMod 1604753) ^ 16 = 1323143 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_41723579 : Nat.Prime 41723579 := by
  apply lucas_factors 41723579 2 [2, 13, 1604753]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_1604753
  · change (2 : ZMod 41723579) ^ 41723578 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · have reduced : (2 : ZMod 41723579) ^ 20861789 = 41723578 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 41723579) ^ 3209506 = 37940 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 41723579) ^ 26 = 25385285 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_83447159 : Nat.Prime 83447159 := by
  apply lucas_factors 83447159 11 [2, 41723579]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl
    · norm_num1
    · exact prime_41723579
  · change (11 : ZMod 83447159) ^ 83447158 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl
    · have reduced : (11 : ZMod 83447159) ^ 41723579 = 83447158 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (11 : ZMod 83447159) ^ 2 = 121 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_25353082741699 : Nat.Prime 25353082741699 := by
  apply lucas_factors 25353082741699 2 [2, 3, 3, 16879, 83447159]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_83447159
  · change (2 : ZMod 25353082741699) ^ 25353082741698 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have reduced : (2 : ZMod 25353082741699) ^ 12676541370849 = 25353082741698 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 25353082741699) ^ 8451027580566 = 11446870217152 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 25353082741699) ^ 1502048862 = 16882630707669 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 25353082741699) ^ 303822 = 18800649653813 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_10948139 : Nat.Prime 10948139 := by
  apply lucas_factors 10948139 2 [2, 23, 29, 29, 283]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  · change (2 : ZMod 10948139) ^ 10948138 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have reduced : (2 : ZMod 10948139) ^ 5474069 = 10948138 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 10948139) ^ 476006 = 2307381 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 10948139) ^ 377522 = 7332951 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (2 : ZMod 10948139) ^ 38686 = 1301661 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_6130957841 : Nat.Prime 6130957841 := by
  apply lucas_factors 6130957841 3 [2, 2, 2, 2, 5, 7, 10948139]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_10948139
  · change (3 : ZMod 6130957841) ^ 6130957840 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have reduced : (3 : ZMod 6130957841) ^ 3065478920 = 6130957840 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (3 : ZMod 6130957841) ^ 1226191568 = 3284402022 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (3 : ZMod 6130957841) ^ 875851120 = 4274928338 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (3 : ZMod 6130957841) ^ 560 = 5120004739 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_220714482277 : Nat.Prime 220714482277 := by
  apply lucas_factors 220714482277 5 [2, 2, 3, 3, 6130957841]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_6130957841
  · change (5 : ZMod 220714482277) ^ 220714482276 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · have reduced : (5 : ZMod 220714482277) ^ 110357241138 = 220714482276 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (5 : ZMod 220714482277) ^ 73571494092 = 166694823829 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (5 : ZMod 220714482277) ^ 36 = 74934897711 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_9243081088796207 : Nat.Prime 9243081088796207 := by
  apply lucas_factors 9243081088796207 5 [2, 20939, 220714482277]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · exact prime_220714482277
  · change (5 : ZMod 9243081088796207) ^ 9243081088796206 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl
    · have reduced : (5 : ZMod 9243081088796207) ^ 4621540544398103 = 9243081088796206 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (5 : ZMod 9243081088796207) ^ 441428964554 = 3274814531707971 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (5 : ZMod 9243081088796207) ^ 41878 = 8281156340241577 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_1057372046781162536274034354686893329625329 : Nat.Prime 1057372046781162536274034354686893329625329 := by
  apply lucas_factors 1057372046781162536274034354686893329625329 11 [2, 2, 2, 2, 3, 8861, 10608557, 25353082741699, 9243081088796207]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_10608557
    · exact prime_25353082741699
    · exact prime_9243081088796207
  · change (11 : ZMod 1057372046781162536274034354686893329625329) ^ 1057372046781162536274034354686893329625328 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · have reduced : (11 : ZMod 1057372046781162536274034354686893329625329) ^ 528686023390581268137017177343446664812664 = 1057372046781162536274034354686893329625328 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (11 : ZMod 1057372046781162536274034354686893329625329) ^ 352457348927054178758011451562297776541776 = 160474962978667992703038656428413028193196 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (11 : ZMod 1057372046781162536274034354686893329625329) ^ 119328749213538261626682581501737200048 = 15232208216323023451556138488548192984933 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (11 : ZMod 1057372046781162536274034354686893329625329) ^ 99671618560484949675439775144432304 = 851240748266619279167998037388979638769636 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (11 : ZMod 1057372046781162536274034354686893329625329) ^ 41705857135947811173358677072 = 548463805533731029726519354001654982196398 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (11 : ZMod 1057372046781162536274034354686893329625329) ^ 114396058697660058174591504 = 295674233794780180395211982415116020361957 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)

set_option maxHeartbeats 2000000 in
private theorem prime_93461639715357977769163558199606896584051237541638188580280321 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 := by
  apply lucas_factors 93461639715357977769163558199606896584051237541638188580280321 43 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 13, 31618624099079, 1057372046781162536274034354686893329625329]
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · exact prime_31618624099079
    · exact prime_1057372046781162536274034354686893329625329
  · change (43 : ZMod 93461639715357977769163558199606896584051237541638188580280321) ^ 93461639715357977769163558199606896584051237541638188580280320 = 1
    reduce_mod_char
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self_left] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have reduced : (43 : ZMod 93461639715357977769163558199606896584051237541638188580280321) ^ 46730819857678988884581779099803448292025618770819094290140160 = 93461639715357977769163558199606896584051237541638188580280320 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (43 : ZMod 93461639715357977769163558199606896584051237541638188580280321) ^ 31153879905119325923054519399868965528017079180546062860093440 = 28371365154748204329598688902694283949698693760514773870340218 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (43 : ZMod 93461639715357977769163558199606896584051237541638188580280321) ^ 18692327943071595553832711639921379316810247508327637716056064 = 75553568294268011048847627173077906074914357778134682555963481 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (43 : ZMod 93461639715357977769163558199606896584051237541638188580280321) ^ 13351662816479711109880508314229556654864462505948312654325760 = 72135576560597045413906449855946325664771283489110656611815884 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (43 : ZMod 93461639715357977769163558199606896584051237541638188580280321) ^ 7189356901181382905320273707662068968003941349356783736944640 = 52413399219389955318298865482450002459232661006166653981543094 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (43 : ZMod 93461639715357977769163558199606896584051237541638188580280321) ^ 2955904704217675493404788519214304040834199726080 = 63221658741807049267040691066550635688362357051848172807468675 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)
    · have reduced : (43 : ZMod 93461639715357977769163558199606896584051237541638188580280321) ^ 88390496041457326080 = 68100028649975611360377716467323995260385345866945090957664176 := by reduce_mod_char
      exact ne_of_eq_of_ne reduced (by decide +kernel)


end E1052FiveRank

namespace E1052FiveRank.F8Support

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
  have h2n := even_two_of_48 (n := n) ((by omega : ∀ a : ℕ, a % 512 = 256 → 48 ≤ a) _ ha)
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
    have h1 : n.factorization 93461639715357977769163558199606896584051237541638188580280321 = 1 := (by omega : ∀ k : ℕ, 0 < k → ¬2 ≤ k → k = 1) _ pos less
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

end E1052FiveRank.F8Support

namespace E1052FiveRank

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1

private theorem residual_progression {p : ℕ} (hp : p.Prime) (hne : p ≠ 2)
    (h3 : p % 3 = 2) (h512 : p % 512 = 1) (hbig : p ∣ 2 ^ 3328 + 1)
    (hc : p ∣ ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : ℕ)) : p % 39936 = 13313 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hzero : (2 : ZMod p) ^ 3328 + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (2 ^ 3328 + 1) p).mpr hbig
  have hneg : (2 : ZMod p) ^ 3328 = -1 := by linear_combination hzero
  obtain ⟨t, ht⟩ := (ZMod.exists_sq_eq_two_iff hne).mpr (Or.inl (by omega))
  have twice : p ∣ (t.val ^ 13) ^ (2 ^ 9) + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, ZMod.natCast_zmod_val, ← pow_mul]
    change t ^ 6656 + 1 = 0
    calc
      t ^ 6656 + 1 = (t*t) ^ 3328 + 1 := by rw [← pow_two, ← pow_mul]
      _ = 0 := by rw [← ht]; exact hzero
  obtain ⟨j, hj⟩ := Nat.pow_pow_add_primeFactors_one_lt (n := 9) hp hne twice
  change p = j * 1024 + 1 at hj
  have dyadic : 1024 ∣ p-1 := ⟨j, by omega⟩
  have hthirteen : ((2 : ZMod p)^512)^13 = 1 := by
    calc
      ((2 : ZMod p)^512)^13 = ((2 : ZMod p)^3328)^2 := by simp only [← pow_mul]
      _ = 1 := by rw [hneg]; norm_num
  have nontrivial : (2 : ZMod p)^512 ≠ 1 := by
    intro h
    have divisor : p ∣ 2 ^ 512 - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      rw [Nat.cast_sub (by decide +kernel : 1 ≤ 2 ^ 512)]
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] using h
    have both := Nat.dvd_gcd hc divisor
    rw [show Nat.gcd ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : ℕ) (2 ^ 512 - 1) = 1 by decide +kernel] at both
    exact hp.not_dvd_one both
  have nonzero : (2 : ZMod p)^512 ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 13 ≠ 0)] at hthirteen
    exact zero_ne_one hthirteen
  have ord : orderOf ((2 : ZMod p)^512) = 13 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp (orderOf_dvd_of_pow_eq_one hthirteen) with h | h
    · exact (nontrivial (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have oddPart : 13 ∣ p-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one nonzero
  have combined := Nat.lcm_dvd dyadic oddPart
  change 13312 ∣ p-1 at combined
  obtain ⟨k,hk⟩ := combined
  have formula : p = 13312*k+1 := by have := hp.one_lt; omega
  have congruence : (k%3+1)%3 = 2 := by
    calc
      (k%3+1)%3 = (13312*k+1)%3 := by
        rw [Nat.add_mod (13312*k) 1 3, Nat.mul_mod 13312 k 3]
        simp
      _ = 2 := formula ▸ h3
  have modk : k%3 = 1 := by omega
  have kr : k = 3*(k/3)+1 := by omega
  have pr : p = 39936*(k/3)+13313 := by omega
  rw [pr, Nat.add_mod, Nat.mul_mod]
  norm_num

theorem classify_five {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hfloor : ∀ q ∈ S, 128 ≤ q) (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (marked : ({13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S)
    (ha : padicValNat 2 n % 512 = 256) (h13 : 13 ∣ padicValNat 2 n) :
    (S.card = 5 ∧ (∃ u : ℕ, u.Prime ∧ u % 39936 = 13313 ∧ u ∣ ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : ℕ) ∧ S = {u, 93461639715357977769163558199606896584051237541638188580280321, 13313, 39937, 1238926361552897})) ∨ 6 ≤ S.card := by
  classical
  have force := E1052FiveRank.F8Support.forced_f8_support hn hS hfloor h3 h5 ha
    prime_93461639715357977769163558199606896584051237541638188580280321 prime_6813678835133 prime_6858383112618019943789085627966716441736433191317
  have h2n := even_two_of_48 (n := n) ((by omega : ∀ a : ℕ, a % 512 = 256 → 48 ≤ a) _ ha)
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
  have hold : ∃ z ∈ S, z ∉ ({13313, 39937, 1238926361552897} : Finset ℕ) ∧ z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1 :=
    ⟨u, hum, outside, h3u, hdu⟩
  have allprime (z : ℕ) (hz : z ∈ S) : z.Prime ∧ z ≠ 2 :=
    ⟨((hS z).mp hz).1, ((hS z).mp hz).2.1⟩
  obtain ⟨five, six⟩ := E1052FiveRank.F8Support.cardinality_dichotomy ha marked allprime hold force
  by_cases large : 6 ≤ S.card
  · exact Or.inr large
  · have size : S.card = 5 := by omega
    have hP : 93461639715357977769163558199606896584051237541638188580280321 ∈ S := by by_contra absent; exact large (six absent)
    have outsideP : u ≠ 93461639715357977769163558199606896584051237541638188580280321 := by
      intro e
      exact (by decide +kernel : ¬ 93461639715357977769163558199606896584051237541638188580280321 % 3 = 2) (e ▸ h3u)
    have outsideFour : u ∉ ({93461639715357977769163558199606896584051237541638188580280321, 13313, 39937, 1238926361552897} : Finset ℕ) := by
      intro h
      rcases Finset.mem_insert.mp h with equal | hm
      · exact outsideP equal
      · exact outside hm
    have fixedCard : ({93461639715357977769163558199606896584051237541638188580280321, 13313, 39937, 1238926361552897} : Finset ℕ).card = 4 := by decide +kernel
    have supportCard : (insert u ({93461639715357977769163558199606896584051237541638188580280321, 13313, 39937, 1238926361552897} : Finset ℕ)).card = 5 := by rw [Finset.card_insert_of_notMem outsideFour, fixedCard]
    have supportSub : insert u ({93461639715357977769163558199606896584051237541638188580280321, 13313, 39937, 1238926361552897} : Finset ℕ) ⊆ S := Finset.insert_subset hum (Finset.insert_subset hP marked)
    have eqS : S = {u, 93461639715357977769163558199606896584051237541638188580280321, 13313, 39937, 1238926361552897} := (Finset.eq_of_subset_of_card_le supportSub (by omega)).symm
    have noNamed (z : ℕ) (hz : z ∈ ({13313, 39937, 1238926361552897} : Finset ℕ)) : ¬u ∣ z := by
      intro h
      have e := (Nat.prime_dvd_prime_iff_eq hu (allprime z (marked hz)).1).mp h
      exact outside (e.symm ▸ hz)
    have noP : ¬u ∣ 93461639715357977769163558199606896584051237541638188580280321 := fun h => outsideP ((Nat.prime_dvd_prime_iff_eq hu prime_93461639715357977769163558199606896584051237541638188580280321).mp h)
    have hAB : ¬u ∣ 93461639715357977769163558199606896584051237541638188580280321 * 1238926361552897 * 13313 * 39937 := by
      intro h
      rcases hu.dvd_mul.mp h with h | h
      · rcases hu.dvd_mul.mp h with h | h
        · rcases hu.dvd_mul.mp h with h | h
          · exact noP h
          · exact noNamed 1238926361552897 (by simp) h
        · exact noNamed 13313 (by simp) h
      · exact noNamed 39937 (by simp) h
    have factorization : 2 ^ 3328 + 1 = (93461639715357977769163558199606896584051237541638188580280321 * 1238926361552897 * 13313 * 39937) * ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : ℕ) := by decide +kernel
    have hproduct : u ∣ (93461639715357977769163558199606896584051237541638188580280321 * 1238926361552897 * 13313 * 39937) * ((2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937) : ℕ) := factorization ▸ hd
    have residual := (hu.dvd_mul.mp hproduct).resolve_left hAB
    have mod512 := E1052FiveRank.F8Support.large_seed_residue hu hu2 ha hdu
    have progression := residual_progression hu hu2 h3u mod512 hd residual
    exact Or.inl ⟨size, u, hu, progression, residual, eqS⟩

end E1052FiveRank

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-- The repeated support has exactly five classified members. -/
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
  (∀ x ∈ [p,q,r,s], n.factorization x = 1 ∧ x+1 ∣ 2*n) →
  S.card = 5 → (∃ u : ℕ, u.Prime ∧ u % 39936 = 13313 ∧ u ∣ (2^3328+1)/((2^256+1)*13313*39937) ∧ S = {u, 93461639715357977769163558199606896584051237541638188580280321, 13313, 39937, 1238926361552897}) →
  padicValNat 2 n ≤ A

/-- At least six odd primes repeat. -/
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
    (∀ x ∈ [p,q,r,s], n.factorization x = 1 ∧ x+1 ∣ 2*n) →
    6 ≤ S.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  rintro ⟨A1, step1⟩ ⟨A2, step2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hnsf S hS hfloor hadm h3 h5 h7 h19 h31 h223 h607 hEnl hSmall hBudget hthick h4 h16 hmarked hr h13 ha513 h13a hF hA hB
  intro p q r s hnodup hpa hqa hrb hsb all simple
  rcases E1052FiveRank.classify_five hn hS (fun z hz => le_trans (by decide : 128 ≤ 5815) (hfloor z hz).1)
      h3 h5 hmarked ha513 h13a with ⟨size, classified⟩ | six
  · exact (step1 n hn hnsf S hS hfloor hadm h3 h5 h7 h19 h31 h223 h607 hEnl hSmall hBudget hthick h4 h16 hmarked hr h13 ha513 h13a hF hA hB p q r s hnodup hpa hqa hrb hsb all simple size classified).trans (le_max_left _ _)
  · exact (step2 n hn hnsf S hS hfloor hadm h3 h5 h7 h19 h31 h223 h607 hEnl hSmall hBudget hthick h4 h16 hmarked hr h13 ha513 h13a hF hA hB p q r s hnodup hpa hqa hrb hsb all simple six).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
