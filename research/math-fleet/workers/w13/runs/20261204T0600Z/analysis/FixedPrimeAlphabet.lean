module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Linarith

/-! All-shift obstruction for the full smooth part over a fixed finite alphabet. -/

@[expose] public section
namespace W13FixedPrimeAlphabet

/-- The product of exactly the prime powers of m belonging to P. -/
noncomputable def smoothPart (P : Finset ℕ) (m : ℕ) : ℕ :=
  (m.factorization.filter (· ∈ P)).prod (· ^ ·)

private theorem restricted_le (P : Finset ℕ) (m : ℕ) :
    m.factorization.filter (· ∈ P) ≤ m.factorization := by
  intro p
  by_cases h : p ∈ P <;> simp [h]

theorem smoothPart_dvd (P : Finset ℕ) (m : ℕ) : smoothPart P m ∣ m :=
  Nat.prod_pow_dvd_of_le_factorization (restricted_le P m)

theorem smoothPart_factorization (P : Finset ℕ) (m : ℕ) :
    (smoothPart P m).factorization = m.factorization.filter (·∈P) :=
  Nat.factorization_prod_pow_eq_self_of_le_factorization (restricted_le P m)

private theorem smooth_support (P : Finset ℕ) (m : ℕ) : (smoothPart P m).primeFactors ⊆ P := by
  intro p hp
  have hv : (smoothPart P m).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  by_contra h
  simp [smoothPart_factorization, h] at hv

/-- Every smooth divisor of m divides its smooth part. -/
theorem dvd_smoothPart {P : Finset ℕ} {d m : ℕ} (hm : m≠0) (hd : d ∣ m)
    (hP : d.primeFactors ⊆ P) : d ∣ smoothPart P m := by
  have hs : smoothPart P m≠0 := by intro h; have := smoothPart_dvd P m; simp [h,hm] at this
  have hd0 : d≠0 := by intro h; simp [h,hm] at hd
  apply (Nat.factorization_le_iff_dvd hd0 hs).mp
  intro p
  rw [smoothPart_factorization, Finsupp.filter_apply]
  split
  · exact ((Nat.factorization_le_iff_dvd hd0 hm).mpr hd) p
  · rename_i h
    have hnot : p ∉ d.factorization.support := fun hp => h (hP hp)
    simp [Finsupp.notMem_support_iff.mp hnot]

/- The two elementary divisor lemmas below are shared with the verified
finite-divisor boundary proof in local-boundary/AdaptiveDivisorBoundary.lean. -/
/-- Every proper divisor is at most half the positive integer. -/
theorem proper_divisor_le_half {d k : ℕ} (hd : d ∣ k) (hlt : d < k) :
    d ≤ k / 2 := by
  obtain ⟨q, rfl⟩ := hd
  have hq : 2 ≤ q := by
    by_contra h
    have hq' : q = 0 ∨ q = 1 := by omega
    rcases hq' with rfl | rfl <;> simp_all
  have hmul := Nat.mul_le_mul_left d hq
  omega

/-- A simple universal bound: twice the number of divisors is at most `k + 2`. -/
theorem twice_card_divisors_le {k : ℕ} (hk : 0 < k) :
    2 * k.divisors.card ≤ k + 2 := by
  have hs : k.properDivisors ⊆ Finset.Icc 1 (k / 2) := by
    intro d hd
    obtain ⟨hdk, hdlt⟩ := Nat.mem_properDivisors.mp hd
    exact Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_properDivisors hd, proper_divisor_le_half hdk hdlt⟩
  have hc := Finset.card_le_card hs
  have he : k.divisors.card = k.properDivisors.card + 1 := by
    rw [← Nat.insert_self_properDivisors (Nat.ne_of_gt hk)]
    simp
  simp only [Nat.card_Icc] at hc
  omega

/-- Below 2^a, every prime power retained in M^a-k is already a divisor of k. -/
theorem small_shift_dvd {P : Finset ℕ} {M a k : ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p∣M) (hk : 0<k) (hkn : k<M^a) (hcut : k<2^a) :
    smoothPart P (M^a-k) ∣ k := by
  have hm : M^a-k≠0 := by omega
  have hs : smoothPart P (M^a-k)≠0 := by
    intro h; have hv := smoothPart_dvd P (M^a-k); simp [h,hm] at hv
  apply (Nat.factorization_le_iff_dvd hs hk.ne').mp
  intro p
  rw [smoothPart_factorization, Finsupp.filter_apply]
  split
  · rename_i hmem
    obtain ⟨hp, hpM⟩ := hP p hmem
    let e := (M^a-k).factorization p
    have he : p^e ∣ M^a-k := (hp.pow_dvd_iff_le_factorization hm).mpr le_rfl
    have hpa : p^a ∣ M^a := pow_dvd_pow_of_dvd hpM a
    have back (j : ℕ) (hn : p^j ∣ M^a) (hd : p^j ∣ M^a-k) : p^j ∣ k := by
      have h := Nat.dvd_sub hn hd
      rwa [show M^a-(M^a-k)=k by omega] at h
    have hea : e < a := by
      by_contra! ha
      have hh := Nat.le_of_dvd hk (back a hpa ((pow_dvd_pow p ha).trans he))
      have htwo := Nat.pow_le_pow_left hp.two_le a
      omega
    exact (hp.pow_dvd_iff_le_factorization hk.ne').mp (back e ((pow_dvd_pow p hea.le).trans hpa) he)
  · exact Nat.zero_le _

/-- If m is at most 2^B, every retained exponent is at most B. -/
theorem smooth_card_le_power {P : Finset ℕ} {m B : ℕ} (hm : 0<m) (hsize : m≤2^B) :
    (smoothPart P m).divisors.card ≤ (B+1)^P.card := by
  let d := smoothPart P m
  have hd : 0<d := Nat.pos_of_dvd_of_pos (smoothPart_dvd P m) hm
  have hdle : d≤m := Nat.le_of_dvd hm (smoothPart_dvd P m)
  rw [Nat.card_divisors hd.ne']
  calc
    (∏ p ∈ d.primeFactors, (d.factorization p+1)) ≤ ∏ _p ∈ d.primeFactors, (B+1) := by
      apply Finset.prod_le_prod'
      intro p hp
      have htwo := (Nat.prime_of_mem_primeFactors hp).two_le
      have hpow := hsize.trans (Nat.pow_le_pow_left htwo B)
      exact Nat.add_le_add_right (Nat.factorization_le_of_le_pow (hdle.trans hpow)) 1
    _ = (B+1)^d.primeFactors.card := by simp
    _ ≤ (B+1)^P.card := Nat.pow_le_pow_right (by omega) (Finset.card_le_card (smooth_support P m))

/-- Finite, explicit interface for every positive shift at the same endpoint. -/
theorem all_shifts_of_cutoff {P : Finset ℕ} {M a L : ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p∣M) (hM : M≤2^L)
    (hcut : 2*(L*a+1)^P.card≤2^a) {k : ℕ} (hk : 0<k) (hkn : k<M^a) :
    2*(smoothPart P (M^a-k)).divisors.card≤k+2 := by
  by_cases hsmall : k<2^a
  · have hd := small_shift_dvd hP hk hkn hsmall
    have hcard := Finset.card_le_card (Nat.divisors_subset_of_dvd hk.ne' hd)
    have h := twice_card_divisors_le hk
    omega
  · have hb : M^a-k ≤ 2^(L*a) := by
      rw [pow_mul]
      exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hM a)
    have hc := smooth_card_le_power (P:=P) (show 0<M^a-k by omega) hb
    omega

/-- An explicit even exponent beats any fixed power and any prescribed height. -/
private theorem choose_exponent (s L H : ℕ) :
    ∃ a u : ℕ, H<a ∧ a=u+u ∧ 0<u ∧ 2*(L*a+1)^s ≤ 2^a := by
  let c := 4*s+L+H+4
  let b := 2*c+1
  let a := 2^b
  have hcs : 4*s≤c := by dsimp [c]; omega
  have hbc : c<b := by dsimp [b]; omega
  have hba : b<a := Nat.lt_two_pow_self
  have hL : L+1≤a := by dsimp [c,b] at hbc hba ⊢; omega
  have hhigh : H<a := by dsimp [c,b] at hbc hba ⊢; omega
  have hprod := Nat.mul_le_mul_left a hL
  have ha : 0<a := by dsimp [a]; positivity
  have hlin : L*a+1≤a*a := by
    rw [Nat.mul_add, Nat.mul_one] at hprod
    rw [Nat.mul_comm L a]
    omega
  have hsquare : (c+1)*(c+1)≤a := by
    have hc : c+1≤2^c := Nat.lt_two_pow_self
    have hh := Nat.mul_le_mul hc hc
    have hpow : 2^c*2^c≤a := by
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (show c+c≤b by dsimp [b]; omega)
    exact hh.trans hpow
  have hexp : (b+b)*s+1≤a := by
    have hmul := Nat.mul_le_mul_left c hcs
    have hsc : s≤c := by omega
    apply le_trans _ hsquare
    dsimp [b]
    nlinarith
  let u := 2^(2*c)
  have hau : a=u+u := by dsimp [a,b,u]; rw [pow_succ]; omega
  refine ⟨a,u,hhigh,hau,by dsimp [u]; positivity,?_⟩
  calc
    2*(L*a+1)^s ≤ 2*(a*a)^s := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hlin s)
    _ = 2^((b+b)*s+1) := by dsimp [a]; rw [←pow_add,←pow_mul,pow_succ'];
    _ ≤ 2^a := Nat.pow_le_pow_right (by decide) hexp

private theorem square_fails_at_one {x : ℕ} (hx : 3≤x) : 3 < (x*x-1).divisors.card := by
  let m := x*x-1
  have hprod : (x-1)*(x+1)=m := by
    have h1 : x-1+1=x := by omega
    have hpos : 0<x*x := Nat.mul_pos (by omega) (by omega)
    have hpred : x*x-1+1=x*x := by omega
    have hmul := congrArg (fun t : ℕ => t*(x+1)) h1
    dsimp [m]
    nlinarith only [h1,hpred,hmul]
  have hbig : x+1<m := by
    have hh := Nat.mul_le_mul_right (x+1) (show 2≤x-1 by omega)
    omega
  have hm : m≠0 := by omega
  have ha : x-1 ∣ m := hprod ▸ dvd_mul_right _ _
  have hb : x+1 ∣ m := hprod ▸ dvd_mul_left _ _
  have hsub : ({1,x-1,x+1,m} : Finset ℕ) ⊆ m.divisors := by
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl <;> apply Nat.mem_divisors.mpr
    · exact ⟨one_dvd _,hm⟩
    · exact ⟨ha,hm⟩
    · exact ⟨hb,hm⟩
    · exact ⟨dvd_refl _,hm⟩
  have hc := Finset.card_le_card hsub
  have hcard : ({1,x-1,x+1,m}:Finset ℕ).card=4 := by
    have h1 : (1:ℕ)∉({x-1,x+1,m}:Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    have h2 : x-1∉({x+1,m}:Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]; omega
    have h3 : x+1∉({m}:Finset ℕ) := by
      simp only [Finset.mem_singleton]; omega
    rw [Finset.card_insert_of_notMem h1,Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3,Finset.card_singleton]
  change 3<m.divisors.card
  omega

/-- Every predetermined finite prime alphabet, with all of its prime powers,
passes the doubled smooth-divisor budgets at every shift of arbitrarily large
square wheel endpoints whose actual first shift fails. -/
theorem fixed_alphabet_obstruction (P : Finset ℕ) (hprime : ∀ p∈P, p.Prime) (H : ℕ) :
    ∃ n : ℕ, H<n ∧ 360360 ∣ n ∧ IsSquare n ∧ 3<(n-1).divisors.card ∧
      ∀ k : ℕ, 0<k → k<n → 2*(smoothPart P (n-k)).divisors.card≤k+2 := by
  let M := 360360*(∏ p∈P,p)
  have hprod : 0<∏ p∈P,p := Finset.prod_pos (fun p hp => (hprime p hp).pos)
  have hM : 3≤M := by dsimp [M]; omega
  have hw : 360360 ∣ M := dvd_mul_right _ _
  have hP : ∀ p∈P, p.Prime ∧ p∣M := by
    intro p hp
    exact ⟨hprime p hp,(Finset.dvd_prod_of_mem (fun x : ℕ => x) hp).trans (dvd_mul_left _ _)⟩
  obtain ⟨a,u,hh,ha,hu,hcut⟩ := choose_exponent P.card M H
  have hbase : M≤2^M := Nat.le_of_lt Nat.lt_two_pow_self
  have hpos : 0<a := by omega
  have hbig : H<M^a := by have h := Nat.lt_pow_self (show 1<M by omega) (n:=a); omega
  have huM : 3≤M^u := by
    have h := Nat.pow_le_pow_right (show 0<M by omega) (show 1≤u by omega)
    simpa using hM.trans (show M≤M^u by simpa using h)
  have heq : M^a=M^u*M^u := by rw [ha,pow_add]
  refine ⟨M^a,hbig,hw.trans (dvd_pow_self M hpos.ne'),⟨M^u,heq⟩,?_,?_⟩
  · rw [heq]; exact square_fails_at_one huM
  · intro k hk hkn
    exact all_shifts_of_cutoff hP hbase hcut hk hkn

#print axioms smoothPart_factorization
#print axioms dvd_smoothPart
#print axioms small_shift_dvd
#print axioms smooth_card_le_power
#print axioms all_shifts_of_cutoff
#print axioms fixed_alphabet_obstruction

end W13FixedPrimeAlphabet
