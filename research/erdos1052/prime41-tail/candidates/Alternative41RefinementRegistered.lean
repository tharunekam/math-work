import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1
import Alternative41RefinementSupplier

namespace Alternative41RefinementSupply

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow five_dvd_two_pow_add_one
   two_pow_mul_pow_of_odd_primes_eq two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def P (n : ℕ) : Finset ℕ := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
def core : Finset ℕ := {3,5,7,13,127,163,1303,3301,3361,8191,26407}
def terminals : Finset ℕ := {1303,3361,8191,26407}
def outside (n : ℕ) : Finset ℕ := P n \ core
def caps : List ℕ := [1, 1303, 3361, 8191, 26407, 4379383, 10672873, 34408321, 27529951, 88753927, 216299737, 35871526153, 115646366881, 281838557311, 726983416057, 947259391122271]

private def pick (M q : ℕ) : ℕ := if q ∣ M then q else 1
private def part (M : ℕ) : ℕ := pick M 1303 * pick M 3361 * pick M 8191 * pick M 26407

private theorem part_dvd (M : ℕ) : part M ∣ M := by
  have pickDvd (q : ℕ) : pick M q ∣ M := by unfold pick; split <;> simp_all
  have h12 : Nat.Coprime (pick M 1303) (pick M 3361) := by unfold pick; split_ifs <;> decide
  have h123 : Nat.Coprime (pick M 1303 * pick M 3361) (pick M 8191) := by
    unfold pick; split_ifs <;> decide
  have h1234 : Nat.Coprime (pick M 1303 * pick M 3361 * pick M 8191) (pick M 26407) := by
    unfold pick; split_ifs <;> decide
  exact h1234.mul_dvd_of_dvd_of_dvd
    (h123.mul_dvd_of_dvd_of_dvd (h12.mul_dvd_of_dvd_of_dvd (pickDvd _) (pickDvd _)) (pickDvd _)) (pickDvd _)

private theorem part_mem (M : ℕ) : part M ∈ caps := by
  unfold part pick
  split_ifs <;> decide

private theorem part_odd (M : ℕ) : part M % 2 = 1 := by
  unfold part pick
  split_ifs <;> decide

private theorem dvd_part {q M : ℕ} (hq : q ∈ terminals) (hd : q ∣ M) : q ∣ part M := by
  have selected : q ∣ pick M q := by simp [pick,hd]
  simp only [terminals, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ((selected.mul_right _).mul_right _).mul_right _
  · exact ((selected.mul_left _).mul_right _).mul_right _
  · exact (selected.mul_left _).mul_right _
  · exact selected.mul_left _

private theorem remove_terminals {p : ℕ} (podd : p % 2=1)
    (support : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 41 → q ∣ p+1 → q ∈ terminals)
    (simple : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 41 → ¬ q*q ∣ p+1) :
    ∃ b c C : ℕ, 1 ≤ b ∧ C ∈ caps ∧ p+1 = 2^b * 41^c * C := by
  let C := part (p+1)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, p+1 = C*M := part_dvd (p+1)
  have nz : M ≠ 0 := by rintro rfl; simp at hM
  obtain ⟨b,c,hfac⟩ := two_pow_mul_pow_of_odd_primes_eq (z:=41) nz (by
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
    | succ j ih => rw [Nat.pow_succ,Nat.mul_mod,ih] <;> decide
  have hb : 1 ≤ b := by
    by_contra h
    have hz : b=0 := by omega
    rw [hz,pow_zero,one_mul] at hfull
    have hh : (41^c*C)%2=1 := by rw [Nat.mul_mod,odd41 c,oddC]
    omega
  exact ⟨b,c,C,hb,part_mem _,hfull⟩

structure OutsideData (n : ℕ) : Prop where
  ordinary : ∀ q ∈ P n, q.Prime ∧ q ≠ 2 ∧ q ≠ 41 ∧ q ∣ n
  base : core ⊆ P n
  balance : (2^(padicValNat 2 n)+1)*(1+41^(n.factorization 41))*
      (∏ p ∈ P n, p+1) = 2^(padicValNat 2 n + 1)*41^(n.factorization 41)*(∏ p ∈ P n,p)
  large : ∀ p ∈ outside n, 18128 < p
  child : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 41 → ∀ p ∈ P n, q ∣ p+1 → q ∈ P n
  unique_supplier : ∀ q ∈ P n, ∀ p ∈ P n, ∀ p' ∈ P n, q ∣ p+1 → q ∣ p'+1 → p=p'
  banned : ∀ p ∈ outside n, ∀ z ∈ Alternative41Forest.occupied, ¬ z ∣ p+1
  edge_bound : ∀ p ∈ outside n, ∀ q ∈ outside n, q ∣ p+1 → 2*q ≤ p+1
  leaf_form : ∀ p ∈ outside n, (∀ q ∈ outside n, ¬ q ∣ p+1) →
      ∃ b c C : ℕ, 1 ≤ b ∧ C ∈ caps ∧ p+1 = 2^b*41^c*C

/-- The canonical balance and supplier exclusivity, specialized to the eleven ordinary primes including 26407. -/
theorem supply {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41) (ha : padicValNat 2 n % 4=2)
    (h13 : 13∣n) (h127 : 127∣n) (h163 : 163∣n) (h1303 : 1303∣n)
    (h3301 : 3301∣n) (h3361 : 3361∣n) (h8191 : 8191∣n) (h26407 : 26407∣n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 18128 → q ≠ 2 → q ≠ 41 →
      q ∈ ([8191,3,5,7,13,127,163,1303,3301,3361] : List ℕ)) : OutsideData n := by
  classical
  obtain ⟨h41n,hsimp⟩ := simple_of_unique_repeated hn.2.ne' hs
  have prime41 : Nat.Prime 41 := by norm_num
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨prime41,h41n,hn.2.ne'⟩)
    (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨ch,seed,uniq,blockedSeed,_,sq,_,_⟩ :=
    facts hP (prime_dvd_prime_pow (e:=n.factorization 41) prime41) E
  have mem {p : ℕ} (hp : p.Prime) (h2 : p≠2) (h41 : p≠41) (hd : p∣n) : p∈P n :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩⟩,
      by simpa only [Finset.mem_singleton] using h41⟩
  have ord (p : ℕ) (hp : p∈P n) : p.Prime ∧ p≠2 ∧ p≠41 ∧ p∣n := by
    obtain ⟨inEra,h41⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2,inN⟩ := Finset.mem_erase.mp inEra
    exact ⟨(Nat.mem_primeFactors.mp inN).1,h2,by simpa only [Finset.mem_singleton] using h41,
      (Nat.mem_primeFactors.mp inN).2.1⟩
  have m5 : 5∈P n := seed 5 (by norm_num) (by decide) (by decide) (five_dvd_two_pow_add_one ha)
  have m3 : 3∈P n := ch 3 (by norm_num) (by decide) (by decide) 5 m5 (by decide)
  have m13 := mem (by norm_num) (by decide) (by decide) h13
  have m7 : 7∈P n := ch 7 (by norm_num) (by decide) (by decide) 13 m13 (by decide)
  have m127 := mem (by norm_num) (by decide) (by decide) h127
  have m163 := mem (by norm_num) (by decide) (by decide) h163
  have m1303 := mem (by norm_num) (by decide) (by decide) h1303
  have m3301 := mem (by norm_num) (by decide) (by decide) h3301
  have m3361 := mem (by norm_num) (by decide) (by decide) h3361
  have m8191 := mem (by norm_num) (by decide) (by decide) h8191
  have m26407 := mem (by norm_num) (by decide) (by decide) h26407
  have hcore : core ⊆ P n := by
    intro q hq
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have child' (q : ℕ) (hp : q.Prime) (h2 : q≠2) (h41 : q≠41) (p : ℕ) (hm : p∈P n)
      (hd : q∣p+1) : q∈P n := ch q hp h2 (by simpa only [Finset.mem_singleton] using h41) p hm hd
  have unique' (q : ℕ) (hq : q∈P n) := uniq q (ord q hq).1 (ord q hq).2.1
    (show q∉({41}:Finset ℕ) by simpa only [Finset.mem_singleton] using (ord q hq).2.2.1)
  have fixed {p q : ℕ} (hp : p∈outside n) (hq : q∈core) (hd : q∣p+1) : q∈terminals := by
    obtain ⟨hpP,hpn⟩ := Finset.mem_sdiff.mp hp
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := unique' 3 m3 p hpP 5 m5 hd (by decide)
      exact (hpn (h.symm ▸ (by decide : 5∈core))).elim
    · exact (blockedSeed 5 (by norm_num) (by decide) (by decide) (five_dvd_two_pow_add_one ha) p hpP hd).elim
    · have h := unique' 7 m7 p hpP 13 m13 hd (by decide)
      exact (hpn (h.symm ▸ (by decide : 13∈core))).elim
    · have h := unique' 13 m13 p hpP 3301 m3301 hd (by decide)
      exact (hpn (h.symm ▸ (by decide : 3301∈core))).elim
    · have h := unique' 127 m127 p hpP 3301 m3301 hd (by decide)
      exact (hpn (h.symm ▸ (by decide : 3301∈core))).elim
    · have h := unique' 163 m163 p hpP 1303 m1303 hd (by decide)
      exact (hpn (h.symm ▸ (by decide : 1303∈core))).elim
    · decide
    · have h := unique' 3301 m3301 p hpP 26407 m26407 hd (by decide)
      exact (hpn (h.symm ▸ (by decide : 26407∈core))).elim
    all_goals decide
  refine ⟨ord,hcore,E,?_,child',unique',?_,?_,?_⟩
  · intro p hp
    obtain ⟨hpP,hpc⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨prime,h2,h41,hd⟩ := ord p hpP
    by_contra hh
    have hm := hsmall p prime hd (by omega) h2 h41
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hpc (by decide)
  · intro p hp z hz hd
    simp only [Alternative41Forest.occupied,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    all_goals first | exact (by decide : 3 ∉ terminals) (fixed hp (by decide) hd)
                    | exact (by decide : 5 ∉ terminals) (fixed hp (by decide) hd)
                    | exact (by decide : 7 ∉ terminals) (fixed hp (by decide) hd)
                    | exact (by decide : 13 ∉ terminals) (fixed hp (by decide) hd)
  · intro p hp q hq hd
    have pq := ord p (Finset.mem_sdiff.mp hp).1
    have qq := ord q (Finset.mem_sdiff.mp hq).1
    exact two_mul_le qq.1 qq.2.1 pq.1 pq.2.1 hd
  · intro p hp leaf
    have hpP := (Finset.mem_sdiff.mp hp).1
    obtain ⟨prime,h2,_,_⟩ := ord p hpP
    refine remove_terminals (prime.eq_two_or_odd.resolve_left h2) ?_ ?_
    · intro q qp q2 q41 hd
      have hqP := child' q qp q2 q41 p hpP hd
      by_cases hc : q∈core
      · exact fixed hp hc hd
      · exact (leaf q (Finset.mem_sdiff.mpr ⟨hqP,hc⟩) hd).elim
    · intro q qp q2 q41
      exact sq q qp q2 (by simpa only [Finset.mem_singleton] using q41) p hpP

end Alternative41RefinementSupply

namespace Alternative41RefinementRegistered

open Alternative41RefinementSupply

private theorem core_numerator :
    (∏ p ∈ Alternative41RefinementSupply.core, p+1) = Force8191Euler.eulerNum Alternative41Refinement.fixed := by
  decide +kernel

private theorem core_denominator :
    (∏ p ∈ Alternative41RefinementSupply.core, p) = Alternative41Refinement.fixed.prod := by
  decide +kernel

private theorem split_product {n : ℕ} (s : Alternative41RefinementSupply.OutsideData n) (f : ℕ → ℕ) :
    (∏ p ∈ Alternative41RefinementSupply.P n, f p) =
      (∏ p ∈ Alternative41RefinementSupply.core, f p) * (((Alternative41RefinementSupply.outside n).toList.map f).prod) := by
  calc
    _ = (∏ p ∈ Alternative41RefinementSupply.outside n, f p) * (∏ p ∈ Alternative41RefinementSupply.core, f p) :=
      (Finset.prod_sdiff s.base).symm
    _ = _ := by rw [Finset.prod_map_toList, Nat.mul_comm]

/-- Split the stock kernel balance into the forced core and the residual forest. -/
private theorem split_balance {n : ℕ} (s : Alternative41RefinementSupply.OutsideData n) :
    let V := (Alternative41RefinementSupply.outside n).toList
    (2^(padicValNat 2 n)+1)*(41^(n.factorization 41)+1)*
      Force8191Euler.eulerNum Alternative41Refinement.fixed*Force8191Euler.eulerNum V =
      2*2^(padicValNat 2 n)*41^(n.factorization 41)*Alternative41Refinement.fixed.prod*V.prod := by
  let V := (Alternative41RefinementSupply.outside n).toList
  have num : (∏ p ∈ Alternative41RefinementSupply.P n, p+1) =
      Force8191Euler.eulerNum Alternative41Refinement.fixed * Force8191Euler.eulerNum V := by
    have h := split_product s (fun p => p+1)
    rw [core_numerator] at h
    exact h
  have den : (∏ p ∈ Alternative41RefinementSupply.P n, p) = Alternative41Refinement.fixed.prod * V.prod := by
    simpa only [core_denominator,List.map_id'] using split_product s (fun p => p)
  have h := s.balance
  rw [num,den,Nat.pow_succ] at h
  simpa only [Nat.add_comm 1 (41^(n.factorization 41)),Nat.mul_assoc,Nat.mul_left_comm,
    Nat.mul_comm] using h

private theorem cap_index {C : ℕ} (hc : C ∈ caps) :
    ∃ j : Fin 16, C = Alternative41RefinedSeeds.anchor j := by
  simp only [caps,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,by decide +kernel⟩
  · exact ⟨1,by decide +kernel⟩
  · exact ⟨2,by decide +kernel⟩
  · exact ⟨3,by decide +kernel⟩
  · exact ⟨4,by decide +kernel⟩
  · exact ⟨5,by decide +kernel⟩
  · exact ⟨6,by decide +kernel⟩
  · exact ⟨7,by decide +kernel⟩
  · exact ⟨8,by decide +kernel⟩
  · exact ⟨9,by decide +kernel⟩
  · exact ⟨10,by decide +kernel⟩
  · exact ⟨11,by decide +kernel⟩
  · exact ⟨12,by decide +kernel⟩
  · exact ⟨13,by decide +kernel⟩
  · exact ⟨14,by decide +kernel⟩
  · exact ⟨15,by decide +kernel⟩

/-- Under the registered repeated-41 H2 hypotheses and 26407 ∣ n, the next
ordinary prime 131071 divides n. -/
theorem forces_131071 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=41) (ha : padicValNat 2 n % 4=2)
    (h64 : 64 ≤ padicValNat 2 n) (he : 1048576 ∣ n.factorization 41)
    (h13 : 13∣n) (h127 : 127∣n) (h163 : 163∣n) (h1303 : 1303∣n)
    (h3301 : 3301∣n) (h3361 : 3361∣n) (h8191 : 8191∣n) (h26407 : 26407∣n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 18128 → q ≠ 2 → q ≠ 41 →
      q ∈ ([8191,3,5,7,13,127,163,1303,3301,3361] : List ℕ)) :
    131071 ∣ n := by
  classical
  let s := supply hn hs ha h13 h127 h163 h1303 h3301 h3361 h8191 h26407 hsmall
  let V := (outside n).toList
  have inOut {p : ℕ} (hp : p ∈ V) : p ∈ outside n := Finset.mem_toList.mp hp
  have inP {p : ℕ} (hp : p ∈ V) : p ∈ P n := (Finset.mem_sdiff.mp (inOut hp)).1
  have nd : V.Nodup := by
    dsimp [V]
    first | exact (outside n).nodup_toList | exact Finset.nodup_toList _ | simp
  have h41n : 41 ∣ n := (by decide : 41 ∣ 41^2).trans (((hs 41).mpr rfl).2.2)
  have prime41 : Nat.Prime 41 := by norm_num
  have epos := prime41.factorization_pos_of_dvd hn.2.ne' h41n
  have elo := Nat.le_of_dvd epos he
  have hu : 2^64 ≤ 2^(padicValNat 2 n) := Nat.pow_le_pow_right (by decide) h64
  have hv : 2^64 ≤ 41^(n.factorization 41) :=
    Nat.le_trans (by decide : 2^64 ≤ 41^64) (Nat.pow_le_pow_right (by decide) (by omega))
  have eqv (p : ℕ) (pr : p.Prime) (h2 : p≠2) (h41 : p≠41) (hc : p∉core) :
      p ∈ V ↔ p ∣ n := by
    constructor
    · exact fun hp => (s.ordinary p (inP hp)).2.2.2
    · intro hd
      apply Finset.mem_toList.mpr
      apply Finset.mem_sdiff.mpr
      refine ⟨?_,hc⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨pr,hd,hn.2.ne'⟩⟩,
        by simpa only [Finset.mem_singleton] using h41⟩
  have outside26407 : 26407 ∉ V := by
    intro h
    exact (Finset.mem_sdiff.mp (inOut h)).2 (by decide)
  have h := Alternative41RefinementSupplier.forces_131071 hu hv V nd outside26407
    (fun p hp => s.large p (inOut hp))
    (fun p hp d dpos dlt hzero => by
      have prime := (s.ordinary p (inP hp)).1
      rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero hzero) with h | h <;> omega)
    (fun p hp => s.banned p (inOut hp))
    (fun q hq p hp r hr => s.unique_supplier q (inP hq) p (inP hp) r (inP hr))
    (fun q hq p hp r hr => by
      have hc : q ∈ core := by
        simp only [Alternative41RefinementSupplier.anchors,List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> decide
      exact s.unique_supplier q (s.base hc) p (inP hp) r (inP hr))
    (fun p hp => by
      have hp' := Force8191ForestSupport.mem_leaves.mp hp
      obtain ⟨b,c,C,hb,hc,hfac⟩ := s.leaf_form p (inOut hp'.1)
        (fun q hq => hp'.2 q (Finset.mem_toList.mpr hq))
      obtain ⟨j,hj⟩ := cap_index hc
      exact ⟨j,b,c,j.isLt,hb,by simpa only [← hj] using hfac⟩)
    (split_balance s)
  exact (eqv 131071 (by norm_num) (by decide) (by decide) (by decide)).mp h

end Alternative41RefinementRegistered
