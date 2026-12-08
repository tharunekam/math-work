module
prelude
public import SuccessorExclusions
import all SuccessorExclusions
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Coprime

public section
namespace EndpointFactored
open DirectReturnEndpointSieve

/-- A prime-power factorization of n. The exponent outside the support is irrelevant. -/
structure PrimePowerFactorization (n : Nat) where
  primes : List Nat
  exponent : Nat → Nat
  distinct : primes.Nodup
  all_prime : ∀ p ∈ primes, PrimeDivisors p
  positive : ∀ p ∈ primes, 0 < exponent p
  product_eq : (primes.map (fun p => p ^ exponent p)).prod = n

/-- The unitary divisor sum of a number with prime-power components p^e is ∏(p^e+1). -/
@[expose] def PrimePowerFactorization.UnitaryPerfect {n : Nat} (F : PrimePowerFactorization n) : Prop :=
  (F.primes.map (fun p => p ^ F.exponent p + 1)).prod = 2 * n

/-- Exactly 53 is an odd prime whose square divides n. -/
@[expose] def OnlyRepeated53 (n : Nat) : Prop :=
  ∀ p, (PrimeDivisors p ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ↔ p = 53

private theorem divides_one_impossible {p : Nat} (hp : PrimeDivisors p) (hd : p ∣ 1) : False :=
  (Nat.ne_of_gt hp.1) (Nat.eq_one_of_dvd_one hd)

private theorem divides_mul {p a b : Nat} (hp : PrimeDivisors p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases left : p ∣ a
  · exact Or.inl left
  · have cop : Nat.Coprime p a := by
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with one | self
      · exact one
      · exact (left (self ▸ Nat.gcd_dvd_right p a)).elim
    exact Or.inr (cop.dvd_of_dvd_mul_left hd)

private theorem divides_power {p a : Nat} (hp : PrimeDivisors p) (e : Nat) (hd : p ∣ a ^ e) :
    p ∣ a := by
  induction e with
  | zero => exact (divides_one_impossible hp (by simpa only [Nat.pow_zero] using hd)).elim
  | succ e ih =>
    rw [Nat.pow_succ] at hd
    exact (divides_mul hp hd).elim ih id

private theorem support_aux {p : Nat} (hp : PrimeDivisors p) (e : Nat → Nat) (ps : List Nat)
    (primes : ∀ d ∈ ps, PrimeDivisors d) (hd : p ∣ (ps.map (fun d => d ^ e d)).prod) :
    p ∈ ps := by
  induction ps with
  | nil => exact (divides_one_impossible hp hd).elim
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons] at hd
    rcases divides_mul hp hd with head | tail
    · have hbase := divides_power hp _ head
      rcases (primes a List.mem_cons_self).2 p hbase with one | same
      · exact ((Nat.ne_of_gt hp.1) one).elim
      · exact List.mem_cons.mpr (Or.inl same)
    · exact List.mem_cons.mpr (Or.inr
        (ih (fun d member => primes d (List.mem_cons.mpr (Or.inr member))) tail))

/-- Every prime divisor occurs on the supplied factorization list. -/
theorem PrimePowerFactorization.support {n p : Nat} (F : PrimePowerFactorization n)
    (hp : PrimeDivisors p) (hd : p ∣ n) : p ∈ F.primes :=
  support_aux hp F.exponent F.primes F.all_prime (F.product_eq.symm ▸ hd)

private theorem component {p : Nat} (f : Nat → Nat) (ps : List Nat) (h : p ∈ ps) :
    f p ∣ (ps.map f).prod := by
  induction ps with
  | nil => cases h
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp h with same | tail
    · rw [same]; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih tail) (Nat.dvd_mul_left _ _)

private theorem two_components {p q : Nat} (ne : p ≠ q) (f : Nat → Nat) (ps : List Nat)
    (hp : p ∈ ps) (hq : q ∈ ps) : f p * f q ∣ (ps.map f).prod := by
  induction ps with
  | nil => cases hp
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hp with pa | pt
    · subst a
      rcases List.mem_cons.mp hq with qp | qt
      · exact (ne qp.symm).elim
      · exact Nat.mul_dvd_mul_left _ (component f as qt)
    · rcases List.mem_cons.mp hq with qa | qt
      · subst a
        rw [Nat.mul_comm (f p) (f q)]
        exact Nat.mul_dvd_mul_left _ (component f as pt)
      · exact Nat.dvd_trans (ih pt qt) (Nat.dvd_mul_left _ _)

private theorem ordinary_exponent {n p : Nat} (F : PrimePowerFactorization n) (rep : OnlyRepeated53 n)
    (hp : PrimeDivisors p) (odd : p ≠ 2) (ordinary : p ≠ 53) (member : p ∈ F.primes) :
    F.exponent p = 1 := by
  have pos := F.positive p member
  by_cases repeated : 2 ≤ F.exponent p
  · have block := component (fun q => q ^ F.exponent q) F.primes member
    rw [F.product_eq] at block
    exact (ordinary ((rep p).1 ⟨hp, odd, Nat.dvd_trans (Nat.pow_dvd_pow p repeated) block⟩)).elim
  · omega

theorem no_nine {n : Nat} (rep : OnlyRepeated53 n) : ¬9 ∣ n := by
  have three : PrimeDivisors 3 :=
    prime_by_sieve (bound := 1) (by decide) (by decide) (fun _ lo hi => by omega)
  intro nine
  exact (show (3 : Nat) ≠ 53 by decide) ((rep 3).1 ⟨three, by decide, nine⟩)

theorem ordinary_successors {n : Nat} (F : PrimePowerFactorization n) (unitary : F.UnitaryPerfect)
    (rep : OnlyRepeated53 n) : EndpointSuccessors.OrdinarySuccessors n := by
  intro p hp odd outside hd
  have mem := F.support hp hd
  have one := ordinary_exponent F rep hp odd outside mem
  have h := component (fun q => q ^ F.exponent q + 1) F.primes mem
  change p ^ F.exponent p + 1 ∣ _ at h
  rwa [one, Nat.pow_one, unitary] at h

theorem paired_successors {n p q : Nat} (F : PrimePowerFactorization n) (unitary : F.UnitaryPerfect)
    (rep : OnlyRepeated53 n) (hp : PrimeDivisors p) (hq : PrimeDivisors q)
    (po : p ≠ 2) (pp : p ≠ 53) (qo : q ≠ 2) (qp : q ≠ 53)
    (ne : p ≠ q) (pd : p ∣ n) (qd : q ∣ n) : (p+1)*(q+1) ∣ 2*n := by
  have pm := F.support hp pd
  have qm := F.support hq qd
  have ep := ordinary_exponent F rep hp po pp pm
  have eq := ordinary_exponent F rep hq qo qp qm
  have h := two_components ne (fun d => d ^ F.exponent d + 1) F.primes pm qm
  change (p ^ F.exponent p + 1) * (q ^ F.exponent q + 1) ∣ _ at h
  rwa [ep, eq, Nat.pow_one, Nat.pow_one, unitary] at h

private theorem five_eleven {n : Nat} (F : PrimePowerFactorization n) (unitary : F.UnitaryPerfect)
    (rep : OnlyRepeated53 n) : EndpointSuccessors.PairFiveEleven n :=
  EndpointSuccessors.pairFiveEleven_of_paired (fun _ _ => paired_successors F unitary rep)

theorem seed_component {n e : Nat} (F : PrimePowerFactorization n) (unitary : F.UnitaryPerfect)
    (rep : OnlyRepeated53 n) (he : F.exponent 53 = e) : 53 ^ e + 1 ∣ 2*n := by
  obtain ⟨hp, _, hs⟩ := (rep 53).2 rfl
  have hd : 53 ∣ n := Nat.dvd_trans (show 53 ∣ 53^2 by decide) hs
  have h := component (fun q => q ^ F.exponent q + 1) F.primes (F.support hp hd)
  change 53 ^ F.exponent 53 + 1 ∣ _ at h
  rwa [he, unitary] at h

theorem endpoint18_absent {n : Nat} (F : PrimePowerFactorization n)
    (unitary : F.UnitaryPerfect) (rep : OnlyRepeated53 n) : ¬210817253377 ∣ n :=
  EndpointSuccessors.endpoint18_absent (no_nine rep) (ordinary_successors F unitary rep)
    (five_eleven F unitary rep)

theorem endpoint24_absent {n : Nat} (F : PrimePowerFactorization n)
    (unitary : F.UnitaryPerfect) (rep : OnlyRepeated53 n) : ¬3453757685761 ∣ n :=
  EndpointSuccessors.endpoint24_absent (no_nine rep) (ordinary_successors F unitary rep)

theorem residue18_forbidden {n t : Nat} (F : PrimePowerFactorization n)
    (unitary : F.UnitaryPerfect) (rep : OnlyRepeated53 n) (he : F.exponent 53 = 2^18*t) :
    t%402102 ≠ 201051 :=
  EndpointSuccessors.residue18_forbidden (no_nine rep) (ordinary_successors F unitary rep)
    (five_eleven F unitary rep) (seed_component F unitary rep he)

theorem residue24_forbidden {n t : Nat} (F : PrimePowerFactorization n)
    (unitary : F.UnitaryPerfect) (rep : OnlyRepeated53 n) (he : F.exponent 53 = 2^24*t) :
    t%34310 ≠ 17155 :=
  EndpointSuccessors.residue24_forbidden (no_nine rep) (ordinary_successors F unitary rep)
    (seed_component F unitary rep he)

theorem multiplier18_forbidden {n t : Nat} (F : PrimePowerFactorization n)
    (unitary : F.UnitaryPerfect) (rep : OnlyRepeated53 n) (he : F.exponent 53 = 2^18*t)
    (odd : t % 2 = 1) : ¬201051 ∣ t :=
  EndpointSuccessors.multiplier18_forbidden (no_nine rep) (ordinary_successors F unitary rep)
    (five_eleven F unitary rep) (seed_component F unitary rep he) odd

theorem multiplier24_forbidden {n t : Nat} (F : PrimePowerFactorization n)
    (unitary : F.UnitaryPerfect) (rep : OnlyRepeated53 n) (he : F.exponent 53 = 2^24*t)
    (odd : t % 2 = 1) : ¬17155 ∣ t :=
  EndpointSuccessors.multiplier24_forbidden (no_nine rep) (ordinary_successors F unitary rep)
    (seed_component F unitary rep he) odd

end EndpointFactored
