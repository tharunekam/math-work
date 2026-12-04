import FormalConjectures.ErdosProblems.«647»

/-!
# Passing from the finite wheel cover to all endpoints

The three lemmas from `divisor_pair_lower` through `necessary_wheel` are
reproduced verbatim from lines 66–329 of
`lefttosolve2/open-math-agents:reductions/Erdos647.erdos_647.R3.lean`
at commit `953e2cd5d504d25f7cd57167baf6064f859530b9`,
Git blob `619f34e412ed0e90e4150fc5df614430fd672e63`.
The interval adapter below uses exactly the supremum from Erdős 647.
-/

namespace W49.FrontierInterval

open ArithmeticFunction.sigma

/- Necessary filters for the witness search. If d is a divisor below the
square root, the divisors of d and their multiples by m/d form two disjoint
subsets of the divisors of m. Small concrete divisors then rule out all but
one residue at each stage of a wheel. -/
theorem divisor_pair_lower {m d : ℕ} (dvd : d ∣ m) (large : d*d < m) :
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

theorem wheel_residue_impossible {n W P j k d : ℕ} (large : 97368 < n)
    (pass : ∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2)
    (rep : ∃ b : ℕ, n=W*j+(W*P)*b) (small : d*d+k ≤ 97368)
    (hk : 0 < k) (before : k ≤ W*j) (period : d ∣ W*P)
    (offset : d ∣ W*j-k) (many : k+2 < 2*d.divisors.card) : False := by
  obtain ⟨b,rep⟩ := rep
  have hklt : k < n := by omega
  have eqn : n-k=(W*j-k)+(W*P)*b := by omega
  have dvd : d ∣ n-k := eqn ▸ dvd_add offset (period.mul_right b)
  have lower := divisor_pair_lower dvd (by omega)
  exact (not_lt_of_ge (lower.trans (pass k hk hklt))) many

theorem necessary_wheel {n : ℕ} (large : 97368 < n)
    (pass : ∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2) : 360360 ∣ n := by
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
  have wheel27720 : 27720 ∣ n := by
    obtain ⟨t,ht⟩ := wheel2520
    have hlt := Nat.mod_lt t (by decide : 0 < 11)
    have hrep := Nat.mod_add_div t 11
    interval_cases h : t % 11
    · exact ⟨t/11,by omega⟩
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=1) (k:=1) (d:=11) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=2) (k:=2) (d:=22) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=3) (k:=3) (d:=33) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=4) (k:=4) (d:=22) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=5) (k:=5) (d:=55) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=6) (k:=6) (d:=66) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=7) (k:=18) (d:=198) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=8) (k:=8) (d:=44) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=9) (k:=9) (d:=99) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=2520) (P:=11) (j:=10) (k:=10) (d:=110) large pass
      · exact ⟨t/11,by omega⟩
      all_goals decide
  have wheel360360 : 360360 ∣ n := by
    obtain ⟨t,ht⟩ := wheel27720
    have hlt := Nat.mod_lt t (by decide : 0 < 13)
    have hrep := Nat.mod_add_div t 13
    interval_cases h : t % 13
    · exact ⟨t/13,by omega⟩
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=1) (k:=4) (d:=26) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=2) (k:=8) (d:=52) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=3) (k:=12) (d:=78) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=4) (k:=3) (d:=39) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=5) (k:=20) (d:=260) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=6) (k:=24) (d:=312) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=7) (k:=2) (d:=26) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=8) (k:=6) (d:=78) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=9) (k:=10) (d:=130) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=10) (k:=1) (d:=13) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=11) (k:=5) (d:=65) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
    · exfalso
      apply wheel_residue_impossible (W:=27720) (P:=13) (j:=12) (k:=9) (d:=117) large pass
      · exact ⟨t/13,by omega⟩
      all_goals decide
  exact wheel360360

/-- A block cover in the coordinate used by `W49.WheelCover.covered` suffices
for every natural endpoint in the half-open interval. Both occurrences of
the supremum are the canonical predicate of the upstream problem. -/
theorem interval_of_wheel_cover
    (covered : ∀ i : ℕ, i < 27750028 →
      ¬ (⨆ m : Fin (360360 * (27750028 + i)), (m : ℕ) + σ 0 m) ≤
        360360 * (27750028 + i) + 2) :
    ∀ n : ℕ, 10000000000000 < n → n ≤ 20000000000000 →
      ¬ (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2 := by
  intro n hlo hhi good
  have pass : ∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2 := by
    intro k hk hkn
    have bound := (ciSup_le_iff' (Set.finite_range _).bddAbove).mp good
      (⟨n-k, by omega⟩ : Fin n)
    change n-k + σ 0 (n-k) ≤ n+2 at bound
    rw [ArithmeticFunction.sigma_zero_apply] at bound
    omega
  obtain ⟨t, ht⟩ := necessary_wheel (by omega : 97368 < n) pass
  have first : 27750028 ≤ t := by omega
  have last : t ≤ 55500055 := by omega
  have rep : 360360 * (27750028 + (t - 27750028)) = n := by omega
  exact covered (t - 27750028) (by omega) (by rwa [rep])

#print axioms W49.FrontierInterval.necessary_wheel
#print axioms W49.FrontierInterval.interval_of_wheel_cover

end W49.FrontierInterval

