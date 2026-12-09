module
prelude
public import CanonicalContract
public import ForestAdapter
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    padicValNat 2 n % 4 = 2 →
    64 ≤ padicValNat 2 n → 1048576 ∣ n.factorization 41 →
    13 ∣ n → 127 ∣ n → 163 ∣ n → 1303 ∣ n → 3301 ∣ n → 3361 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q ≤ 5641 → q ≠ 2 → q ≠ 41 →
      q ∈ ([3, 5, 7, 13, 127, 163, 1303, 3301, 3361] : List ℕ)) →
    8191 ∣ n
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1

namespace Force8191Supply
private def pick (M q : ℕ) : ℕ := if q ∣ M then q else 1
private def part (M : ℕ) : ℕ := pick M 1303 * pick M 3301 * pick M 3361

private theorem part_dvd (M : ℕ) : part M ∣ M := by
  have pickDvd (q : ℕ) : pick M q ∣ M := by unfold pick; split <;> simp_all
  have h12 : Nat.Coprime (pick M 1303) (pick M 3301) := by unfold pick; split_ifs <;> decide
  have h123 : Nat.Coprime (pick M 1303 * pick M 3301) (pick M 3361) := by
    unfold pick; split_ifs <;> decide
  exact h123.mul_dvd_of_dvd_of_dvd (h12.mul_dvd_of_dvd_of_dvd (pickDvd _) (pickDvd _)) (pickDvd _)

private theorem part_mem (M : ℕ) : part M ∈ caps := by
  unfold part pick
  split_ifs <;> decide

private theorem part_odd (M : ℕ) : part M % 2 = 1 := by
  unfold part pick
  split_ifs <;> decide

private theorem dvd_part {q M : ℕ} (hq : q ∈ terminals) (hd : q ∣ M) : q ∣ part M := by
  have selected : q ∣ pick M q := by simp [pick,hd]
  simp only [terminals, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact (selected.mul_right _).mul_right _
  · exact (selected.mul_left _).mul_right _
  · exact selected.mul_left _

private theorem remove_terminals (input : Canonical8191Inputs) {p : ℕ} (podd : p % 2=1)
    (support : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 41 → q ∣ p+1 → q ∈ terminals)
    (simple : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 41 → ¬ q*q ∣ p+1) :
    ∃ b c C : ℕ, 1 ≤ b ∧ C ∈ caps ∧ p+1 = 2^b * 41^c * C := by
  let C := part (p+1)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, p+1 = C*M := part_dvd (p+1)
  have nz : M ≠ 0 := by rintro rfl; simp at hM
  obtain ⟨b,c,hfac⟩ := input.two_pow_mul_pow_of_odd_primes_eq (z:=41) nz (by
    intro q prime q2 qM
    by_contra q41
    have hd : q ∣ p+1 := by rw [hM]; exact qM.mul_left C
    have qc : q ∣ C := dvd_part (support q prime q2 q41 hd) hd
    apply simple q prime q2 q41
    rw [hM]
    exact Nat.mul_dvd_mul qc qM)
  have hfull : p+1 = 2^b*41^c*C := calc
    p+1 = C*M := hM
    _ = C*(2^b*41^c) := congrArg (C*·) hfac
    _ = _ := Nat.mul_comm ..
  have oddC : C%2=1 := part_odd _
  have odd41 (j : ℕ) : 41^j%2=1 := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  have hb : 1 ≤ b := by
    by_contra h
    have hz : b=0 := by omega
    rw [hz,pow_zero,one_mul] at hfull
    have hh : (41^c*C)%2=1 := by rw [Nat.mul_mod,odd41 c,oddC]
    omega
  exact ⟨b,c,C,hb,part_mem _,hfull⟩

private theorem mem_core_of_list {p : ℕ}
    (hp : p ∈ ([3,5,7,13,127,163,1303,3301,3361] : List ℕ)) : p ∈ core := by
  simpa only [core, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
    List.not_mem_nil, or_false] using hp

set_option maxHeartbeats 1000000 in
/-- The canonical balance and supplier exclusivity, specialized to the nine forced ordinary primes. -/
theorem supply (input : Canonical8191Inputs) {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41) (ha : padicValNat 2 n % 4=2)
    (h13 : 13∣n) (h127 : 127∣n) (h163 : 163∣n) (h1303 : 1303∣n)
    (h3301 : 3301∣n) (h3361 : 3361∣n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 5641 → q ≠ 2 → q ≠ 41 →
      q ∈ ([3,5,7,13,127,163,1303,3301,3361] : List ℕ)) : OutsideData n := by
  classical
  obtain ⟨h41n,hsimp⟩ := input.simple_of_unique_repeated hn.2.ne' hs
  have prime41 : Nat.Prime 41 := by norm_num
  obtain ⟨hP,E⟩ := input.kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨prime41,h41n,hn.2.ne'⟩)
    (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨ch,seed,uniq,blockedSeed,_,sq,_,_⟩ :=
    input.facts hP (input.prime_dvd_prime_pow (e:=n.factorization 41) prime41) E
  have mem {p : ℕ} (hp : p.Prime) (h2 : p≠2) (h41 : p≠41) (hd : p∣n) : p∈P n :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩⟩,
      by simpa only [Finset.mem_singleton] using h41⟩
  have ord (p : ℕ) (hp : p∈P n) : p.Prime ∧ p≠2 ∧ p≠41 ∧ p∣n := by
    obtain ⟨inEra,h41⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2,inN⟩ := Finset.mem_erase.mp inEra
    exact ⟨(Nat.mem_primeFactors.mp inN).1,h2,by simpa only [Finset.mem_singleton] using h41,
      (Nat.mem_primeFactors.mp inN).2.1⟩
  have m5 : 5∈P n := seed 5 (by norm_num) (by decide) (by decide) (input.five_dvd_two_pow_add_one ha)
  have m3 : 3∈P n := ch 3 (by norm_num) (by decide) (by decide) 5 m5 (by decide)
  have m13 := mem (by norm_num) (by decide) (by decide) h13
  have m7 : 7∈P n := ch 7 (by norm_num) (by decide) (by decide) 13 m13 (by decide)
  have m127 := mem (by norm_num) (by decide) (by decide) h127
  have m163 := mem (by norm_num) (by decide) (by decide) h163
  have m1303 := mem (by norm_num) (by decide) (by decide) h1303
  have m3301 := mem (by norm_num) (by decide) (by decide) h3301
  have m3361 := mem (by norm_num) (by decide) (by decide) h3361
  have hcore : core ⊆ P n := by
    intro q hq
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have child' (q : ℕ) (hp : q.Prime) (h2 : q≠2) (h41 : q≠41) (p : ℕ) (hm : p∈P n)
      (hd : q∣p+1) : q∈P n := ch q hp h2 (by simpa only [Finset.mem_singleton] using h41) p hm hd
  have unique' (q : ℕ) (hq : q∈P n) := uniq q (ord q hq).1 (ord q hq).2.1
    (show q∉({41}:Finset ℕ) by simpa only [Finset.mem_singleton] using (ord q hq).2.2.1)
  have fixed {p q : ℕ} (hp : p∈outside n) (hq : q∈core) (hd : q∣p+1) : q∈terminals := by
    obtain ⟨hpP,hpn⟩ := Finset.mem_sdiff.mp hp
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := unique' 3 m3 p hpP 5 m5 hd (by decide)
      exact (hpn (h.symm ▸ (by decide : 5∈core))).elim
    · exact (blockedSeed 5 (by norm_num) (by decide) (by decide) (input.five_dvd_two_pow_add_one ha) p hpP hd).elim
    · have h := unique' 7 m7 p hpP 13 m13 hd (by decide)
      exact (hpn (h.symm ▸ (by decide : 13∈core))).elim
    · have h := unique' 13 m13 p hpP 3301 m3301 hd (by decide)
      exact (hpn (h.symm ▸ (by decide : 3301∈core))).elim
    · have h := unique' 127 m127 p hpP 3301 m3301 hd (by decide)
      exact (hpn (h.symm ▸ (by decide : 3301∈core))).elim
    · have h := unique' 163 m163 p hpP 1303 m1303 hd (by decide)
      exact (hpn (h.symm ▸ (by decide : 1303∈core))).elim
    all_goals decide
  refine ⟨ord,hcore,E,?_,child',unique',?_,?_⟩
  · intro p hp
    obtain ⟨hpP,hpc⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨prime,h2,h41,hd⟩ := ord p hpP
    exact lt_of_not_ge (fun hle => hpc (mem_core_of_list (hsmall p prime hd hle h2 h41)))
  · intro p hp q hq hd
    have pq := ord p (Finset.mem_sdiff.mp hp).1
    have qq := ord q (Finset.mem_sdiff.mp hq).1
    exact input.two_mul_le qq.1 qq.2.1 pq.1 pq.2.1 hd
  · intro p hp leaf
    have hpP := (Finset.mem_sdiff.mp hp).1
    obtain ⟨prime,h2,_,_⟩ := ord p hpP
    refine remove_terminals input (prime.eq_two_or_odd.resolve_left h2) ?_ ?_
    · intro q qp q2 q41 hd
      have hqP := child' q qp q2 q41 p hpP hd
      by_cases hc : q∈core
      · exact fixed hp hc hd
      · exact (leaf q (Finset.mem_sdiff.mpr ⟨hqP,hc⟩) hd).elim
    · intro q qp q2 q41
      exact sq q qp q2 (by simpa only [Finset.mem_singleton] using q41) p hpP

end Force8191Supply

namespace Force8191Registered

private theorem core_numerator :
    (∏ p ∈ Force8191Supply.core, (p+1)) = Force8191Euler.eulerNum Force8191Euler.core := by
  decide +kernel

private theorem core_denominator :
    (∏ p ∈ Force8191Supply.core, p) = Force8191Euler.core.prod := by
  decide +kernel

private theorem split_product {n : ℕ} (s : Force8191Supply.OutsideData n) (f : ℕ → ℕ) :
    (∏ p ∈ Force8191Supply.P n, f p) =
      (∏ p ∈ Force8191Supply.core, f p) * (((Force8191Supply.outside n).toList.map f).prod) := by
  calc
    _ = (∏ p ∈ Force8191Supply.outside n, f p) * (∏ p ∈ Force8191Supply.core, f p) :=
      (Finset.prod_sdiff s.base).symm
    _ = _ := by rw [Finset.prod_map_toList, Nat.mul_comm]

/-- Split the stock kernel balance into the forced core and the residual forest. -/
private theorem split_balance {n : ℕ} (s : Force8191Supply.OutsideData n) :
    let V := (Force8191Supply.outside n).toList
    (2^(padicValNat 2 n)+1)*(41^(n.factorization 41)+1)*
      Force8191Euler.eulerNum Force8191Euler.core*Force8191Euler.eulerNum V =
      2*2^(padicValNat 2 n)*41^(n.factorization 41)*Force8191Euler.core.prod*V.prod := by
  let V := (Force8191Supply.outside n).toList
  have num : (∏ p ∈ Force8191Supply.P n, (p+1)) =
      Force8191Euler.eulerNum Force8191Euler.core * Force8191Euler.eulerNum V := by
    have h := split_product s (fun p => p+1)
    rw [core_numerator] at h
    exact h
  have den : (∏ p ∈ Force8191Supply.P n, p) = Force8191Euler.core.prod * V.prod := by
    simpa only [core_denominator,List.map_id'] using split_product s (fun p => p)
  have h := s.balance
  rw [num,den,Nat.pow_succ] at h
  simpa only [Nat.add_comm 1 (41^(n.factorization 41)),Nat.mul_assoc,Nat.mul_left_comm,
    Nat.mul_comm] using h

theorem forced {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41) (h64 : 64 ≤ padicValNat 2 n)
    (he : 1048576 ∣ n.factorization 41) (s : Force8191Supply.OutsideData n) : 8191 ∣ n := by
  classical
  by_contra absent
  let V := (Force8191Supply.outside n).toList
  have positive : 0<V.prod := List.prod_pos_iff_forall_pos_nat.mpr (by
    intro p hp
    have hm : p ∈ Force8191Supply.outside n := Finset.mem_toList.mp hp
    exact Nat.lt_trans (by decide : 0 < 5641) (s.large p hm))
  have h41n : 41 ∣ n := (by decide : 41 ∣ 41^2).trans (((hs 41).mpr rfl).2.2)
  have prime41 : Nat.Prime 41 := by norm_num
  have epos := prime41.factorization_pos_of_dvd hn.2.ne' h41n
  have elo := Nat.le_of_dvd epos he
  have hu : 2^32 ≤ 2^(padicValNat 2 n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hv : 41^4 ≤ 41^(n.factorization 41) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Force8191Euler.impossible hu hv V positive
    (Force8191ForestRegistered.outside_residual s absent) (split_balance s)

end Force8191Registered

theorem OMA.conditional_solution (input : Canonical8191Inputs) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n hn hs ha h64 he h13 h127 h163 h1303 h3301 h3361 hsmall
  exact Force8191Registered.forced hn hs h64 he
    (Force8191Supply.supply input hn hs ha h13 h127 h163 h1303 h3301 h3361 hsmall)

#print axioms OMA.conditional_solution
