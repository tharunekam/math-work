/-! The support witness, erasure identity, and initial coefficient estimate
are from W20's companion proof for the forced prime 383. -/
namespace Force127

open scoped BigOperators
open FleetCertificate

def stateNo107 : State := ⟨[3,3,3,3,31,47],20,191⟩
def stateWith107 : State := ⟨[3,31,47,107],22,281⟩

private def forbidden : Finset ℕ := {5,7,11,19,23,29,41,79}

private theorem forbidden_spec : ∀ q ∈ forbidden, q.Prime ∧ q < 107 ∧ ¬ q ∣ 2 ∧ ¬ q ∣ 1062153 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem range_spec : ∀ r : Fin 191, r.val.Prime → 107 ≤ r.val →
    r.val = 107 ∨ r.val = 127 ∨ ∃ q ∈ forbidden, q ∣ r.val+1 := by
  decide +kernel

private theorem gap (p : ℕ) (R : Finset ℕ) (primes : ∀ r ∈ R, r.Prime ∧ 107 ≤ r)
    (balance : (2^p+1)*(∏ r ∈ R, (r+1)) = 2^(p-20)*1062153*(∏ r ∈ R, r))
    (h107 : 107 ∉ R) (h127 : 127 ∉ R) : ∀ r ∈ R, 191 ≤ r := by
  intro r hr
  by_contra! small
  rcases range_spec ⟨r,small⟩ (primes r hr).1 (primes r hr).2 with eq | eq | ⟨q,hq,hd⟩
  · exact h107 (eq ▸ hr)
  · exact h127 (eq ▸ hr)
  · obtain ⟨qp,ql,q2,qc⟩ := forbidden_spec q hq
    have mem := FleetFiniteExclusions.prime_factor_succ_mem p R
      (fun s hs => (primes s hs).1) balance hr qp q2 qc hd
    exact (Nat.not_le_of_lt ql) (primes q mem).2

theorem solution_of_exclusions
    (left : ¬ Counterexample stateNo107) (right : ¬ Counterexample stateWith107) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro p pp big pm R primes balance
  have large : 20000 < p := (show 20000 < 2 ^ 200 by norm_num).trans_le big
  have regular : ∀ r ∈ R, r.Prime ∧ 2 < r ∧ ¬ r ∣ 1062153 := by
    intro r hr
    have rp := (primes r hr).1
    have lower := (primes r hr).2
    refine ⟨rp, by omega, ?_⟩
    intro divisor
    change r ∣ 3 ^ 6 * 31 * 47 at divisor
    rcases rp.dvd_mul.mp divisor with h | h
    · rcases rp.dvd_mul.mp h with h | h
      · have bound := Nat.le_of_dvd (by decide : 0 < 3) (rp.dvd_of_dvd_pow h)
        omega
      · have bound := Nat.le_of_dvd (by decide : 0 < 31) h
        omega
    · have bound := Nat.le_of_dvd (by decide : 0 < 47) h
      omega
  have unique :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.unique_parent
      regular (by decide : 0 < 1062153) (by positivity : 0 < 2 ^ p + 1) balance
  obtain ⟨⟨z, member, _seed_divisor, order, residue, _class⟩, _second⟩ :=
    ResidualRoots.window_support p R pp large pm (fun r hr => (primes r hr).1) balance
  have order_lower := Nat.le_of_dvd
    (Nat.sub_pos_of_lt (primes z member).1.one_lt) order
  have seed_large : FleetCertificate.huge ≤ z := by
    change 2 ^ 200 ≤ z
    omega
  have odd := pp.odd_of_ne_two (by omega)
  have seed : 3 ∣ 2 ^ p + 1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have reserve : 3 ∣ z + 1 := by omega
  have member127 : 127 ∈ R := by
    by_contra h127
    by_cases h107 : 107 ∈ R
    · have reduced := FleetResidualStep.erase_balance p 20 2 27 39339 107 R
        (by decide) (by omega) h107 (by decide) balance
      change (2^p+1)*(∏ r ∈ R.erase 107, (r+1)) =
        2^(p-22)*4209273*(∏ r ∈ R.erase 107,r) at reduced
      have bound := FleetInitialSupport.member_lower_of_coefficient p 22 4209273 281
        (R.erase 107) (by omega) (fun r hr => (primes r (Finset.mem_of_mem_erase hr)).1.pos)
        reduced (by intro r hr; norm_num; omega)
      have zne : z ≠ 107 := by
        have cut : 107 < FleetCertificate.huge := by norm_num [FleetCertificate.huge]
        omega
      apply right
      refine ⟨{
        p := p, support := R.erase 107, reserved := z, p_prime := pp, p_large := big
        exponent_small := by norm_num [stateWith107, FleetCertificate.huge]
        lower_large := by decide
        token_primes := by norm_num [stateWith107]
        support_primes := fun r hr => ⟨(primes r (Finset.mem_of_mem_erase hr)).1, bound r hr⟩
        reserved_mem := Finset.mem_erase.mpr ⟨zne,member⟩, reserved_large := seed_large
        seed_three := seed, reserve_three := reserve
        unique_parent := fun r hr i hi j hj => unique r (Finset.mem_of_mem_erase hr)
          i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
        balance := reduced }⟩
    · apply left
      exact ⟨{
        p := p, support := R, reserved := z, p_prime := pp, p_large := big
        exponent_small := by norm_num [stateNo107, FleetCertificate.huge]
        lower_large := by decide
        token_primes := by norm_num [stateNo107]
        support_primes := fun r hr => ⟨(primes r hr).1, gap p R primes balance h107 h127 r hr⟩
        reserved_mem := member, reserved_large := seed_large
        seed_three := seed, reserve_three := reserve, unique_parent := unique
        balance := balance }⟩
  have reduced := FleetInitialSupport.balance_after127 p R (by omega) member127 balance
  have bound := FleetInitialSupport.member_lower_of_coefficient p 27 134893431 199
    (R.erase 127) (by omega) (fun r hr => (primes r (Finset.mem_of_mem_erase hr)).1.pos)
    reduced (by intro r hr; norm_num; omega)
  exact ⟨member127, fun r hr hne => bound r (Finset.mem_erase.mpr ⟨hne,hr⟩)⟩

end Force127
