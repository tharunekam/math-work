import FormalConjectures.ErdosProblems.«647»

/-!
# Excluding every endpoint from 25 through 97368

The divisor-pair bound and the residue proofs below are adapted from
`reductions/Erdos647.erdos_647.R3.lean` in `lefttosolve2/open-math-agents`,
commit `953e2cd5d504d25f7cd57167baf6064f859530b9`, Git blob
`619f34e412ed0e90e4150fc5df614430fd672e63`. The guards are sharpened at
each intermediate wheel. The 94 remaining cases use explicit divisor lists.
-/

namespace W49.SmallExclusion

open ArithmeticFunction.sigma

private abbrev Pass (n : ℕ) :=
  ∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2

private theorem divisor_pair_lower {m d : ℕ} (dvd : d ∣ m) (large : d*d < m) :
    2*d.divisors.card ≤ m.divisors.card := by
  classical
  obtain ⟨q,rfl⟩ := dvd
  have hd : 0 < d := by
    by_contra! hz
    have he : d=0 := by omega
    simp [he] at large
  have hq : d < q := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_left d h)) large
  have hqp : 0 < q := by omega
  let B := d.divisors.image (q*·)
  have dis : Disjoint d.divisors B := by
    rw [Finset.disjoint_left]
    intro x hx hb
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    have hu := Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hx)
    have h1 := Nat.pos_of_mem_divisors hy
    have hl : q ≤ q*y := by simpa using Nat.mul_le_mul_left q h1
    omega
  have hsub : d.divisors ∪ B ⊆ (d*q).divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_,Nat.mul_ne_zero hd.ne' hqp.ne'⟩
    rcases Finset.mem_union.mp hx with h | h
    · exact (Nat.dvd_of_mem_divisors h).mul_right q
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      simpa only [Nat.mul_comm d q] using Nat.mul_dvd_mul_left q (Nat.dvd_of_mem_divisors hy)
  have bc : B.card=d.divisors.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hqp h)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint dis,bc] at hc
  omega

private theorem wheel_residue_impossible {n W P j k d cut : ℕ} (large : cut < n)
    (pass : ∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2)
    (rep : ∃ b : ℕ, n=W*j+(W*P)*b) (small : d*d+k ≤ cut)
    (hk : 0 < k) (before : k ≤ W*j) (period : d ∣ W*P)
    (offset : d ∣ W*j-k) (many : k+2 < 2*d.divisors.card) : False := by
  obtain ⟨b,rep⟩ := rep
  have hklt : k < n := by omega
  have eqn : n-k=(W*j-k)+(W*P)*b := by omega
  have dvd : d ∣ n-k := eqn ▸ dvd_add offset (period.mul_right b)
  have lower := divisor_pair_lower dvd (by omega)
  exact (not_lt_of_ge (lower.trans (pass k hk hklt))) many

private theorem mod24 {n : ℕ} (large : 68 < n) (pass : Pass n) : 24 ∣ n := by
  have wheel1 : 1 ∣ n := one_dvd _
  have wheel2 : 2 ∣ n := by
    obtain ⟨t,ht⟩ := wheel1
    have hlt := Nat.mod_lt t (by decide : 0 < 2)
    have hrep := Nat.mod_add_div t 2
    interval_cases h : t % 2
    · exact ⟨t/2,by omega⟩
    · exfalso
      apply wheel_residue_impossible (W:=1) (P:=2) (j:=1) (k:=1) (d:=2) large pass
      · exact ⟨t/2,by omega⟩
      all_goals decide
  have wheel4 : 4 ∣ n := by
    obtain ⟨t,ht⟩ := wheel2
    have hlt := Nat.mod_lt t (by decide : 0 < 2)
    have hrep := Nat.mod_add_div t 2
    interval_cases h : t % 2
    · exact ⟨t/2,by omega⟩
    · exfalso
      apply wheel_residue_impossible (W:=2) (P:=2) (j:=1) (k:=2) (d:=4) large pass
      · exact ⟨t/2,by omega⟩
      all_goals decide
  have wheel12 : 12 ∣ n := by
    obtain ⟨t,ht⟩ := wheel4
    have hlt := Nat.mod_lt t (by decide : 0 < 3)
    have hrep := Nat.mod_add_div t 3
    interval_cases h : t % 3
    · exact ⟨t/3,by omega⟩
    · exfalso
      apply wheel_residue_impossible (W:=4) (P:=3) (j:=1) (k:=1) (d:=3) large pass
      · exact ⟨t/3,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=4) (P:=3) (j:=2) (k:=2) (d:=6) large pass
      · exact ⟨t/3,by omega⟩
      all_goals decide
  have wheel24 : 24 ∣ n := by
    obtain ⟨t,ht⟩ := wheel12
    have hlt := Nat.mod_lt t (by decide : 0 < 2)
    have hrep := Nat.mod_add_div t 2
    interval_cases h : t % 2
    · exact ⟨t/2,by omega⟩
    · exfalso
      apply wheel_residue_impossible (W:=12) (P:=2) (j:=1) (k:=4) (d:=8) large pass
      · exact ⟨t/2,by omega⟩
      all_goals decide
  exact wheel24

private theorem mod120 {n : ℕ} (large : 228 < n) (pass : Pass n) : 120 ∣ n := by
  have wheel24 := mod24 (by omega : 68 < n) pass
  have wheel120 : 120 ∣ n := by
    obtain ⟨t,ht⟩ := wheel24
    have hlt := Nat.mod_lt t (by decide : 0 < 5)
    have hrep := Nat.mod_add_div t 5
    interval_cases h : t % 5
    · exact ⟨t/5,by omega⟩
    · exfalso
      apply wheel_residue_impossible (W:=24) (P:=5) (j:=1) (k:=4) (d:=10) large pass
      · exact ⟨t/5,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=24) (P:=5) (j:=2) (k:=3) (d:=15) large pass
      · exact ⟨t/5,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=24) (P:=5) (j:=3) (k:=2) (d:=10) large pass
      · exact ⟨t/5,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=24) (P:=5) (j:=4) (k:=1) (d:=5) large pass
      · exact ⟨t/5,by omega⟩
      all_goals decide
  exact wheel120

private theorem mod360 {n : ℕ} (large : 330 < n) (pass : Pass n) : 360 ∣ n := by
  have wheel120 := mod120 (by omega : 228 < n) pass
  have wheel360 : 360 ∣ n := by
    obtain ⟨t,ht⟩ := wheel120
    have hlt := Nat.mod_lt t (by decide : 0 < 3)
    have hrep := Nat.mod_add_div t 3
    interval_cases h : t % 3
    · exact ⟨t/3,by omega⟩
    · exfalso
      apply wheel_residue_impossible (W:=120) (P:=3) (j:=1) (k:=3) (d:=9) large pass
      · exact ⟨t/3,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=120) (P:=3) (j:=2) (k:=6) (d:=18) large pass
      · exact ⟨t/3,by omega⟩
      all_goals decide
  exact wheel360

private theorem mod2520 {n : ℕ} (large : 1770 < n) (pass : Pass n) : 2520 ∣ n := by
  have wheel360 := mod360 (by omega : 330 < n) pass
  have wheel2520 : 2520 ∣ n := by
    obtain ⟨t,ht⟩ := wheel360
    have hlt := Nat.mod_lt t (by decide : 0 < 7)
    have hrep := Nat.mod_add_div t 7
    interval_cases h : t % 7
    · exact ⟨t/7,by omega⟩
    · exfalso
      apply wheel_residue_impossible (W:=360) (P:=7) (j:=1) (k:=3) (d:=21) large pass
      · exact ⟨t/7,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=360) (P:=7) (j:=2) (k:=6) (d:=42) large pass
      · exact ⟨t/7,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=360) (P:=7) (j:=3) (k:=2) (d:=14) large pass
      · exact ⟨t/7,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=360) (P:=7) (j:=4) (k:=5) (d:=35) large pass
      · exact ⟨t/7,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=360) (P:=7) (j:=5) (k:=1) (d:=7) large pass
      · exact ⟨t/7,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=360) (P:=7) (j:=6) (k:=4) (d:=14) large pass
      · exact ⟨t/7,by omega⟩
      all_goals decide
  exact wheel2520

/-- A short list of distinct divisors suffices. Its entries need not be primes
and no exact divisor count or factorization of the witness is required. -/
private theorem reject_row {n m : ℕ} (ds : List ℕ) (pass : Pass n)
    (ok : 0 < m ∧ m < n ∧ n+2 < m+ds.length ∧ ds.Nodup ∧
      ds.all (fun d => decide (d ∣ m)) = true) : False := by
  obtain ⟨hm, hmn, strict, unique, divisible⟩ := ok
  have subset : ds.toFinset ⊆ m.divisors := by
    intro d hd
    have hit := List.all_eq_true.mp divisible d (List.mem_toFinset.mp hd)
    exact Nat.mem_divisors.mpr ⟨of_decide_eq_true hit, hm.ne'⟩
  have lower := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup unique] at lower
  have upper := pass (n-m) (by omega) (by omega)
  rw [show n-(n-m)=m by omega] at upper
  omega

set_option maxHeartbeats 3000000 in
theorem no_solution_upto_97368 :
    ∀ n : ℕ, 24 < n → n ≤ 97368 →
      ¬ (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n+2 := by
  intro n hlo hhi good
  have pass : Pass n := by
    intro k hk hkn
    have bound := (ciSup_le_iff' (Set.finite_range _).bddAbove).mp good
      (⟨n-k, by omega⟩ : Fin n)
    change n-k + σ 0 (n-k) ≤ n+2 at bound
    rw [ArithmeticFunction.sigma_zero_apply] at bound
    omega
  by_cases bound68 : n ≤ 68
  · interval_cases n
    · exact reject_row (m := 24) [1,2,3,4] pass (by decide)
    · exact reject_row (m := 24) [1,2,3,4,6] pass (by decide)
    · exact reject_row (m := 26) [1,2,13,26] pass (by decide)
    · exact reject_row (m := 27) [1,3,9,27] pass (by decide)
    · exact reject_row (m := 28) [1,2,4,7] pass (by decide)
    · exact reject_row (m := 28) [1,2,4,7,14] pass (by decide)
    · exact reject_row (m := 30) [1,2,3,5] pass (by decide)
    · exact reject_row (m := 30) [1,2,3,5,6] pass (by decide)
    · exact reject_row (m := 32) [1,2,4,8] pass (by decide)
    · exact reject_row (m := 33) [1,3,11,33] pass (by decide)
    · exact reject_row (m := 34) [1,2,17,34] pass (by decide)
    · exact reject_row (m := 35) [1,5,7,35] pass (by decide)
    · exact reject_row (m := 36) [1,2,3,4] pass (by decide)
    · exact reject_row (m := 36) [1,2,3,4,6] pass (by decide)
    · exact reject_row (m := 38) [1,2,19,38] pass (by decide)
    · exact reject_row (m := 39) [1,3,13,39] pass (by decide)
    · exact reject_row (m := 40) [1,2,4,5] pass (by decide)
    · exact reject_row (m := 40) [1,2,4,5,8] pass (by decide)
    · exact reject_row (m := 42) [1,2,3,6] pass (by decide)
    · exact reject_row (m := 42) [1,2,3,6,7] pass (by decide)
    · exact reject_row (m := 44) [1,2,4,11] pass (by decide)
    · exact reject_row (m := 45) [1,3,5,9] pass (by decide)
    · exact reject_row (m := 46) [1,2,23,46] pass (by decide)
    · exact reject_row (m := 45) [1,3,5,9,15,45] pass (by decide)
    · exact reject_row (m := 48) [1,2,3,4] pass (by decide)
    · exact reject_row (m := 48) [1,2,3,4,6] pass (by decide)
    · exact reject_row (m := 50) [1,2,5,10] pass (by decide)
    · exact reject_row (m := 51) [1,3,17,51] pass (by decide)
    · exact reject_row (m := 52) [1,2,4,13] pass (by decide)
    · exact reject_row (m := 52) [1,2,4,13,26] pass (by decide)
    · exact reject_row (m := 54) [1,2,3,6] pass (by decide)
    · exact reject_row (m := 55) [1,5,11,55] pass (by decide)
    · exact reject_row (m := 56) [1,2,4,7] pass (by decide)
    · exact reject_row (m := 57) [1,3,19,57] pass (by decide)
    · exact reject_row (m := 58) [1,2,29,58] pass (by decide)
    · exact reject_row (m := 56) [1,2,4,7,8,14,28] pass (by decide)
    · exact reject_row (m := 60) [1,2,3,4] pass (by decide)
    · exact reject_row (m := 60) [1,2,3,4,5] pass (by decide)
    · exact reject_row (m := 62) [1,2,31,62] pass (by decide)
    · exact reject_row (m := 63) [1,3,7,9] pass (by decide)
    · exact reject_row (m := 64) [1,2,4,8] pass (by decide)
    · exact reject_row (m := 65) [1,5,13,65] pass (by decide)
    · exact reject_row (m := 66) [1,2,3,6] pass (by decide)
    · exact reject_row (m := 66) [1,2,3,6,11] pass (by decide)
  by_cases bound228 : n ≤ 228
  · obtain ⟨t,rfl⟩ := mod24 (by omega : 68 < n) pass
    have low : 3 ≤ t := by omega
    have high : t ≤ 9 := by omega
    interval_cases t
    · exact reject_row (m := 70) [1,2,5,7,10] pass (by decide)
    · exact reject_row (m := 95) [1,5,19,95] pass (by decide)
    · exact reject_row (m := 119) [1,7,17,119] pass (by decide)
    · exact reject_row (m := 143) [1,11,13,143] pass (by decide)
    · exact reject_row (m := 165) [1,3,5,11,15,33] pass (by decide)
    · exact reject_row (m := 190) [1,2,5,10,19] pass (by decide)
    · exact reject_row (m := 215) [1,5,43,215] pass (by decide)
  by_cases bound330 : n ≤ 330
  · obtain ⟨t,rfl⟩ := mod120 (by omega : 228 < n) pass
    have low : 2 ≤ t := by omega
    have high : t ≤ 2 := by omega
    interval_cases t
    · exact reject_row (m := 238) [1,2,7,14,17] pass (by decide)
  by_cases bound1770 : n ≤ 1770
  · obtain ⟨t,rfl⟩ := mod360 (by omega : 330 < n) pass
    have low : 1 ≤ t := by omega
    have high : t ≤ 4 := by omega
    interval_cases t
    · exact reject_row (m := 357) [1,3,7,17,21,51] pass (by decide)
    · exact reject_row (m := 715) [1,5,11,13,55,65,143,715] pass (by decide)
    · exact reject_row (m := 1079) [1,13,83,1079] pass (by decide)
    · exact reject_row (m := 1435) [1,5,7,35,41,205,287,1435] pass (by decide)
  obtain ⟨t,rfl⟩ := mod2520 (by omega : 1770 < n) pass
  have low : 1 ≤ t := by omega
  have high : t ≤ 38 := by omega
  interval_cases t
  · exact reject_row (m := 2519) [1,11,229,2519] pass (by decide)
  · exact reject_row (m := 5038) [1,2,11,22,229] pass (by decide)
  · exact reject_row (m := 7557) [1,3,11,33,229,687] pass (by decide)
  · exact reject_row (m := 10076) [1,2,4,11,22,44,229] pass (by decide)
  · exact reject_row (m := 12599) [1,43,293,12599] pass (by decide)
  · exact reject_row (m := 15119) [1,13,1163,15119] pass (by decide)
  · exact reject_row (m := 17639) [1,31,569,17639] pass (by decide)
  · exact reject_row (m := 20159) [1,19,1061,20159] pass (by decide)
  · exact reject_row (m := 22678) [1,2,17,23,29] pass (by decide)
  · exact reject_row (m := 25199) [1,113,223,25199] pass (by decide)
  · exact reject_row (m := 27719) [1,53,523,27719] pass (by decide)
  · exact reject_row (m := 30239) [1,11,2749,30239] pass (by decide)
  · exact reject_row (m := 32759) [1,17,41,47] pass (by decide)
  · exact reject_row (m := 35278) [1,2,31,62,569] pass (by decide)
  · exact reject_row (m := 37797) [1,3,43,129,293,879] pass (by decide)
  · exact reject_row (m := 40319) [1,23,1753,40319] pass (by decide)
  · exact reject_row (m := 42837) [1,3,109,131,327,393] pass (by decide)
  · exact reject_row (m := 45359) [1,67,677,45359] pass (by decide)
  · exact reject_row (m := 47879) [1,13,29,127] pass (by decide)
  · exact reject_row (m := 50399) [1,101,499,50399] pass (by decide)
  · exact reject_row (m := 52917) [1,3,31,93,569,1707] pass (by decide)
  · exact reject_row (m := 55438) [1,2,53,106,523] pass (by decide)
  · exact reject_row (m := 57959) [1,11,121,479] pass (by decide)
  · exact reject_row (m := 60479) [1,197,307,60479] pass (by decide)
  · exact reject_row (m := 62999) [1,73,863,62999] pass (by decide)
  · exact reject_row (m := 65518) [1,2,17,34,41] pass (by decide)
  · exact reject_row (m := 68039) [1,19,3581,68039] pass (by decide)
  · exact reject_row (m := 70559) [1,37,1907,70559] pass (by decide)
  · exact reject_row (m := 73078) [1,2,61,122,599] pass (by decide)
  · exact reject_row (m := 75599) [1,17,4447,75599] pass (by decide)
  · exact reject_row (m := 78119) [1,191,409,78119] pass (by decide)
  · exact reject_row (m := 80639) [1,13,6203,80639] pass (by decide)
  · exact reject_row (m := 83159) [1,137,607,83159] pass (by decide)
  · exact reject_row (m := 85679) [1,11,7789,85679] pass (by decide)
  · exact reject_row (m := 88199) [1,89,991,88199] pass (by decide)
  · exact reject_row (m := 90719) [1,83,1093,90719] pass (by decide)
  · exact reject_row (m := 93236) [1,2,4,11,13,22,26] pass (by decide)
  · exact reject_row (m := 95759) [1,31,3089,95759] pass (by decide)

#print axioms W49.SmallExclusion.no_solution_upto_97368

end W49.SmallExclusion
