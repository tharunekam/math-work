import OutsidePrimeBalance
import BinaryComponent53

namespace OutsidePrimeBinary

open OutsidePrimeBalance

/-- Two distinct components cannot supply the same ordinary odd prime. -/
theorem incompatible {n p q r : ℕ} (balance : Balance n) (unique : Unique53 n)
    (hp : p.Prime) (p2 : p ≠ 2) (p53 : p ≠ 53)
    (hq : q ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (ne : q ≠ r)
    (left : p ∣ component n q) (right : p ∣ component n r) : False := by
  have both : p^2 ∣ 2*n := (by simpa only [sq] using Nat.mul_dvd_mul left right :
    p^2 ∣ component n q * component n r).trans (pair_dvd balance hq hr ne)
  have cop := (Nat.coprime_primes hp Nat.prime_two).mpr p2
  have twice := (cop.pow_left 2).dvd_of_dvd_mul_left both
  exact p53 ((unique p).mp ⟨hp,p2,twice⟩)

theorem binary_at_least_three {n : ℕ} (hn : n ≠ 0) (balance : Balance n)
    (unique : Unique53 n) (am : n.factorization 2 % 4 = 2) : 3 ≤ n.factorization 2 := by
  obtain ⟨m3,m5⟩ := small_primes hn balance unique am
  have ms : ({3,5,53} : Finset ℕ) ⊆ oddFactors n := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact Finset.mem_erase.mpr ⟨by decide,m3⟩
    · exact Finset.mem_erase.mpr ⟨by decide,m5⟩
    · exact Finset.mem_erase.mpr ⟨by decide,repeat_mem hn unique⟩
  have h := Finset.card_le_card ms
  have value : ({3,5,53} : Finset ℕ).card = 3 := by decide
  rw [value] at h
  exact h.trans (odd_count_le_binary hn balance unique m3)

/-- A binary component contains an additional prime distinct from 2,3,5,53.
This prime cannot divide the 53 component. -/
theorem extra_binary_prime {n : ℕ} (hn : n ≠ 0) (balance : Balance n) (unique : Unique53 n)
    (am : n.factorization 2 % 4 = 2) :
    ∃ p ∈ n.primeFactors, p ∣ component n 2 ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 53 ∧
      ¬p ∣ component n 53 := by
  have a3 := binary_at_least_three hn balance unique am
  have m2 := binary_mem hn am
  have m5 := (small_primes hn balance unique am).2
  have m53 := repeat_mem hn unique
  have source := single_dvd balance m2
  obtain ⟨u,hu⟩ := five_in_binary am
  change component n 2 = 5*u at hu
  have un : u ≠ 0 := by intro h; simp [h,component] at hu
  have existsP : ∃ p, p.Prime ∧ p ∣ u ∧ p ≠ 53 := by
    by_contra no
    have pure := Nat.eq_prime_pow_of_unique_prime_dvd (p:=53) un (by
      intro p hp dv
      by_contra ne
      exact no ⟨p,hp,dv,ne⟩)
    have eq : 2^(n.factorization 2)+1 = 5 * 53^u.primeFactorsList.length := by
      calc
        _ = 5*u := by simpa only [component,Nat.add_comm 1] using hu
        _ = _ := congrArg (fun z : ℕ => 5*z) pure
    have blocked := ((BinaryComponent53.equation_iff _ _).mp eq).1
    omega
  obtain ⟨p,hp,du,p53⟩ := existsP
  have pb : p ∣ component n 2 := hu ▸ du.trans (Nat.dvd_mul_left u 5)
  have p2 : p ≠ 2 := by
    rintro rfl
    have power := dvd_pow_self 2 (show n.factorization 2 ≠ 0 by omega)
    have one : 2 ∣ 1 := (Nat.dvd_add_iff_left power).mpr pb
    exact (by decide : ¬2 ∣ 1) one
  have mem := Nat.mem_primeFactors.mpr ⟨hp,odd_into_n hp p2 (pb.trans source),hn⟩
  have p3 : p ≠ 3 := by
    rintro rfl
    apply incompatible balance unique (by decide : Nat.Prime 3) (by decide) (by decide)
      m2 m5 (by decide) pb
    rw [ordinary_eq hn unique m5 (by decide) (by decide)]
    decide
  have p5 : p ≠ 5 := by
    rintro rfl
    have sq : 5^2 ∣ component n 2 := hu ▸ Nat.mul_dvd_mul_left 5 du
    have bad : 5^2 ∣ n := (by decide : (5^2).Coprime 2).dvd_of_dvd_mul_left (sq.trans source)
    exact (by decide : (5:ℕ) ≠ 53) ((unique 5).mp ⟨by decide,by decide,bad⟩)
  exact ⟨p,mem,pb,p2,p3,p5,p53,incompatible balance unique hp p2 p53 m2 m53 (by decide) pb⟩

/-- Three forced primes are outside the repeated-prime component. -/
theorem three_outside {n : ℕ} (hn : n ≠ 0) (balance : Balance n) (unique : Unique53 n)
    (am : n.factorization 2 % 4 = 2) :
    ¬3 ∣ component n 53 ∧ ¬5 ∣ component n 53 ∧ ¬53 ∣ component n 53 := by
  have m5 := (small_primes hn balance unique am).2
  have m53 := repeat_mem hn unique
  refine ⟨?_,?_,?_⟩
  · apply incompatible balance unique (by decide : Nat.Prime 3) (by decide) (by decide)
      m5 m53 (by decide)
    rw [ordinary_eq hn unique m5 (by decide) (by decide)]
    decide
  · exact incompatible balance unique (by decide : Nat.Prime 5) (by decide) (by decide)
      (binary_mem hn am) m53 (by decide) (five_in_binary am)
  · have sq := ((unique 53).mpr rfl).2.2
    have pos := ((by decide : Nat.Prime 53).pow_dvd_iff_le_factorization hn).mp sq
    have power := dvd_pow_self 53 (show n.factorization 53 ≠ 0 by omega)
    intro h
    exact (by decide : ¬53 ∣ 1) ((Nat.dvd_add_iff_left power).mpr h)

end OutsidePrimeBinary
