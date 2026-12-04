module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.IntervalCases

/-! Gap-eight prime chain. The two general divisor lemmas below are copied from the checked Mod17BranchPrime.lean (namespace changed). New theorem is a draft; no compiler receipt yet. Not a root proof. -/

@[expose] public section
namespace W13GapEight

abbrev ShiftPass (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2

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

/-- If a large predecessor has a known divisor a, no prime shared by a and its
quotient can survive the indicated repeated-factor margins. After coprimality,
a composite quotient would contribute at least three divisors. -/
theorem prime_cofactor_of_margins {m a budget : ℕ}
    (ha : 0 < a) (had : a ∣ m) (hl : a < m) (hu : m.divisors.card ≤ budget)
    (hm : budget < 3*a.divisors.card)
    (hrepeat : ∀ p ∈ a.primeFactors,
      (a*p)*(a*p) < m ∧ budget < 2*(a*p).divisors.card) :
    a.Coprime (m/a) ∧ (m/a).Prime := by
  let q := m/a
  have heq : a*q=m := Nat.mul_div_cancel' had
  have hq : 2 ≤ q := by
    by_contra! hb
    have hh := Nat.mul_le_mul_left a (show q ≤ 1 by omega)
    simp only [Nat.mul_one] at hh
    omega
  have hc : a.Coprime q := by
    by_contra bad
    obtain ⟨p,hp,hpa,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpa,ha.ne'⟩
    obtain ⟨hsq,hex⟩ := hrepeat p hmem
    have hd : a*p ∣ m := heq ▸ Nat.mul_dvd_mul_left a hpq
    have lower := divisor_pair_lower hd hsq
    omega
  refine ⟨hc, Nat.prime_def_lt'.mpr ⟨hq, ?_⟩⟩
  intro d hd hlt hdiv
  have hq0 : q≠0 := by omega
  have subset : ({1,d,q} : Finset ℕ) ⊆ q.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,hq0⟩
    · exact Nat.mem_divisors.mpr ⟨hdiv,hq0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,hq0⟩
  have hcount := Finset.card_le_card subset
  have hd1 : (1:ℕ)≠d := by omega
  have hq1 : (1:ℕ)≠q := by omega
  have hdq : d≠q := by omega
  have hthree : 3 ≤ q.divisors.card := by simpa [hd1,hq1,hdq] using hcount
  have hbig := Nat.mul_le_mul_left a.divisors.card hthree
  have hmul : m.divisors.card=a.divisors.card*q.divisors.card := heq ▸ hc.card_divisors_mul
  omega


private theorem reject_known_divisor {n j d : ℕ}
    (pass : ShiftPass n) (hj : 0 < j) (hjn : j < n)
    (hd : d ∣ n-j) (hsize : d*d < n-j)
    (hbad : j+2 < 2*d.divisors.card) : False := by
  have hl := divisor_pair_lower hd hsize
  have hu := pass j hj hjn
  omega

theorem gapEight_mod64 {n : ℕ} (hlarge : 82968 < n)
    (hw : 360360 ∣ n) (pass : ShiftPass n) (h16 : n%16=8) :
    n%64=56 := by
  have h32 : n%32=24 := by
    by_contra h
    have he : n%32=8 := by omega
    have hd : 32 ∣ n-8 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact reject_known_divisor pass (by decide : 0<8) (by omega) hd
      (by omega) (by decide)
  by_contra h
  have he : n%64=24 := by omega
  have h64 : 64 ∣ n-24 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have h3n : 3 ∣ n := (by decide : 3 ∣ 360360).trans hw
  have h3 : 3 ∣ n-24 := Nat.dvd_sub h3n (by decide)
  have hd : 192 ∣ n-24 :=
    (by decide : Nat.Coprime 64 3).mul_dvd_of_dvd_of_dvd h64 h3
  exact reject_known_divisor pass (by decide : 0<24) (by omega) hd
    (by omega) (by decide)

theorem gapEight_prime_chain {n : ℕ} (hlarge : 82968 < n)
    (hw : 360360 ∣ n) (pass : ShiftPass n) (h16 : n%16=8) :
    n%64=56 ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Nat.Coprime 16 p ∧
      Nat.Coprime 96 q ∧ n=16*p+8 ∧ n=96*q+24 ∧ p=6*q+1 := by
  have h64 := gapEight_mod64 hlarge hw pass h16
  have hd16 : 16 ∣ n-8 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hd32 : 32 ∣ n-24 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have h3n : 3 ∣ n := (by decide : 3 ∣ 360360).trans hw
  have h3 : 3 ∣ n-24 := Nat.dvd_sub h3n (by decide)
  have hd96 : 96 ∣ n-24 :=
    (by decide : Nat.Coprime 32 3).mul_dvd_of_dvd_of_dvd hd32 h3
  have hp : Nat.Coprime 16 ((n-8)/16) ∧ ((n-8)/16).Prime := by
    apply prime_cofactor_of_margins (by decide : 0<16) hd16
      (by omega) (pass 8 (by decide) (by omega)) (by decide)
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    change p ∣ 2*(2*(2*2)) at hd
    simp only [hpp.dvd_mul, Nat.prime_dvd_prime_iff_eq hpp (by decide : Nat.Prime 2)] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by decide⟩
  have hq : Nat.Coprime 96 ((n-24)/96) ∧ ((n-24)/96).Prime := by
    apply prime_cofactor_of_margins (by decide : 0<96) hd96
      (by omega) (pass 24 (by decide) (by omega)) (by decide)
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    change p ∣ 2*(2*(2*(2*(2*3)))) at hd
    simp only [hpp.dvd_mul, Nat.prime_dvd_prime_iff_eq hpp (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hpp (by decide : Nat.Prime 3)] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by decide⟩
  have ep : 16*((n-8)/16)=n-8 := Nat.mul_div_cancel' hd16
  have eq : 96*((n-24)/96)=n-24 := Nat.mul_div_cancel' hd96
  exact ⟨h64,(n-8)/16,(n-24)/96,hp.2,hq.2,hp.1,hq.1,by omega,by omega,by omega⟩

#print axioms gapEight_mod64
#print axioms gapEight_prime_chain

end W13GapEight
