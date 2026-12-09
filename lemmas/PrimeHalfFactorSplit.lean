import PrimeHalfNineteen

/-! The possible ordinary factors of an odd composite divisor when only 53 may repeat. -/
namespace PrimeHalfFactorSplit

open ModThreeElementary (IsPrime)

/-- This is OutsidePrimeBalance.Unique53 expressed with elementary primality. -/
abbrev Unique53 (n : Nat) : Prop :=
  ∀ p, IsPrime p ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53

abbrev Ordinary (p : Nat) : Prop := IsPrime p ∧ p ≠ 2 ∧ p ≠ 53

/-- The two different ordinary primes occur together in one factor of m. -/
def OrdinaryPair (m : Nat) : Prop :=
  ∃ p q, Ordinary p ∧ Ordinary q ∧ p ≠ q ∧ p*q ∣ m

private theorem prime_factor {x : Nat} (large : 1 < x) :
    ∃ p, IsPrime p ∧ p ∣ x := by
  obtain ⟨p, hp, hd, _⟩ := PrimeHalfNineteen.prime_divisor_nonone x x large large (by simp)
  exact ⟨p, hp, hd⟩

private theorem strip (m : Nat) : 0 < m → ∃ e s : Nat, m = 53^e*s ∧ ¬53 ∣ s := by
  refine Nat.strongRecOn m ?_
  intro m ih pos
  by_cases h : 53 ∣ m
  · obtain ⟨u, hu⟩ := h
    have smaller : u < m := by omega
    obtain ⟨e,s,eq,away⟩ := ih u smaller (by omega)
    exact ⟨e+1,s, by rw [hu, eq, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm 53], away⟩
  · exact ⟨0, m, by simp, h⟩

/-- A complete classification by the number of ordinary prime divisors.
The small-support alternatives determine the entire divisor, including the
exponent of 53 and the single occurrence of the ordinary prime. -/
theorem classify {m n : Nat} (unique : Unique53 n) (divides : m ∣ n) (odd : ¬2 ∣ m)
    (large : 1 < m) (composite : ¬IsPrime m) :
    (∃ e : Nat, 2 ≤ e ∧ m = 53^e) ∨
    (∃ e q : Nat, 1 ≤ e ∧ Ordinary q ∧ m = 53^e*q) ∨ OrdinaryPair m := by
  obtain ⟨e,s,shape,away⟩ := strip m (by omega)
  have sm : s ∣ m := shape ▸ Nat.dvd_mul_left s (53^e)
  have asOrd {p : Nat} (prime : IsPrime p) (ps : p ∣ s) : Ordinary p :=
    ⟨prime, fun h => odd (h ▸ Nat.dvd_trans ps sm), fun h => away (h ▸ ps)⟩
  by_cases one : s = 1
  · have eq : m = 53^e := by simpa only [one, Nat.mul_one] using shape
    have ne0 : e ≠ 0 := by intro z; simp [z] at eq; omega
    have ne1 : e ≠ 1 := by
      intro z
      rw [z, Nat.pow_one] at eq
      exact composite (eq ▸ ((unique 53).mpr rfl).1)
    exact Or.inl ⟨e, by omega, eq⟩
  have positive : 0 < s := by
    by_cases zero : s = 0
    · simp [zero] at shape
      omega
    · omega
  by_cases prime : IsPrime s
  · right; left
    have pos : 1 ≤ e := by
      by_cases z : e = 0
      · have eq : m = s := by simpa [z] using shape
        exact False.elim (composite (eq ▸ prime))
      · omega
    exact ⟨e,s,pos,asOrd prime (Nat.dvd_refl s),shape⟩
  right; right
  obtain ⟨p,hp,hps⟩ := prime_factor (x := s) (by omega)
  obtain ⟨v,hv⟩ := hps
  have notOne : v ≠ 1 := by
    intro h
    have eq : s = p := by simpa [h] using hv
    exact prime (eq ▸ hp)
  have notZero : v ≠ 0 := by intro h; simp [h] at hv; omega
  obtain ⟨q,hq,hqv⟩ := prime_factor (x := v) (by omega)
  have ps : p ∣ s := ⟨v,hv⟩
  have qs : q ∣ s := Nat.dvd_trans hqv (hv ▸ Nat.dvd_mul_left v p)
  have pq : p*q ∣ s := hv ▸ Nat.mul_dvd_mul_left p hqv
  have op := asOrd hp ps
  have diff : p ≠ q := by
    rintro rfl
    have twice : p^2 ∣ n := by
      rw [Nat.pow_succ, Nat.pow_one]
      exact Nat.dvd_trans pq (Nat.dvd_trans sm divides)
    exact op.2.2 ((unique p).mp ⟨hp,op.2.1,twice⟩)
  exact ⟨p,q,op,asOrd hq qs,diff,Nat.dvd_trans pq sm⟩

theorem divides53_or_pair {m n : Nat} (unique : Unique53 n) (divides : m ∣ n)
    (odd : ¬2 ∣ m) (large : 1 < m) (composite : ¬IsPrime m) :
    53 ∣ m ∨ OrdinaryPair m := by
  rcases classify unique divides odd large composite with ⟨e,he,eq⟩ | ⟨e,q,he,_,eq⟩ | pair
  · left
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    rw [eq, Nat.pow_succ]
    exact Nat.dvd_mul_left _ _
  · left
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    rw [eq, Nat.pow_succ]
    exact Nat.dvd_trans (Nat.dvd_mul_left 53 _) (Nat.dvd_mul_right _ q)
  · exact Or.inr pair

/-- Excluding 3 and 5 from the half raises the lower bound on both ordinary factors. -/
theorem pair_above_five {m : Nat} (pair : OrdinaryPair m) (three : ¬3 ∣ m)
    (five : ¬5 ∣ m) : ∃ p q, Ordinary p ∧ Ordinary q ∧ 5 < p ∧ 5 < q ∧ p ≠ q ∧ p*q ∣ m := by
  obtain ⟨p,q,op,oq,diff,pq⟩ := pair
  have bound {r : Nat} (ord : Ordinary r) (rm : r ∣ m) : 5 < r := by
    have nr3 : r ≠ 3 := fun h => three (h ▸ rm)
    have nr5 : r ≠ 5 := fun h => five (h ▸ rm)
    have nr4 : r ≠ 4 := by
      intro h
      have nontrivial := ord.1.2 2 2 (by omega)
      omega
    have := ord.1.1
    have := ord.2.1
    omega
  exact ⟨p,q,op,oq,bound op (Nat.dvd_trans (Nat.dvd_mul_right p q) pq),
    bound oq (Nat.dvd_trans (Nat.dvd_mul_left q p) pq),diff,pq⟩

/-- Two ordinary components, each supplying 7, would repeat 7 in the odd part.
The predecessor s contributes its full successor s+1 = 2m. -/
theorem no_seven_thirteen {m n s : Nat} (unique : Unique53 n) (seven : IsPrime 7)
    (half : s+1 = 2*m) (components : 13 ∣ m → (s+1)*(13+1) ∣ 2*n) :
    ¬(7 ∣ m ∧ 13 ∣ m) := by
  rintro ⟨h7,h13⟩
  have first : 7 ∣ s+1 := half ▸ Nat.dvd_trans h7 (Nat.dvd_mul_left m 2)
  have repeated := Nat.dvd_trans (Nat.mul_dvd_mul first (by decide : 7 ∣ 13+1)) (components h13)
  change 49 ∣ 2*n at repeated
  have sq : 7^2 ∣ n := by change 49 ∣ n; omega
  have impossible := (unique 7).mp ⟨seven, by decide, sq⟩
  omega

/-- An odd composite half whose ordinary primes obey the available mod-three
and mod-nineteen restrictions is at least 217. If 7 and 13 both divide the half,
the components of the predecessor and of 13 both supply 7. -/
theorem lower_bound_217 {m n : Nat} (unique : Unique53 n) (divides : m ∣ n)
    (odd : ¬2 ∣ m) (large : 1 < m) (composite : ¬IsPrime m)
    (three : ¬3 ∣ m) (five : ¬5 ∣ m) (nineteen : ¬19 ∣ m)
    (residue : ∀ r : Nat, Ordinary r → r ∣ m → r % 3 = 1)
    (cross : ¬(7 ∣ m ∧ 13 ∣ m)) : 217 ≤ m := by
  rcases divides53_or_pair unique divides odd large composite with div53 | pair
  · obtain ⟨u,eq⟩ := div53
    have ne : u ≠ 1 := by
      intro one
      have eq53 : m = 53 := by simpa [one] using eq
      exact composite (eq53 ▸ ((unique 53).mpr rfl).1)
    omega
  · obtain ⟨p,q,op,oq,lp,lq,diff,pq⟩ := pair_above_five pair three five
    have pm := Nat.dvd_trans (Nat.dvd_mul_right p q) pq
    have qm := Nat.dvd_trans (Nat.dvd_mul_left q p) pq
    have small {r : Nat} (pr : Ordinary r) (hd : r ∣ m) (lo : 5 < r) :
        7 ≤ r ∧ (r = 7 ∨ r = 13 ∨ 31 ≤ r) := by
      have oddR : ¬2 ∣ r := fun even => odd (Nat.dvd_trans even hd)
      have n19 : r ≠ 19 := fun h => nineteen (h ▸ hd)
      have n25 : r ≠ 25 := by
        intro h
        have absurd := pr.1.2 5 5 (by omega)
        omega
      have h := residue r pr hd
      omega
    have ⟨p7,ps⟩ := small op pm lp
    have ⟨q7,qs⟩ := small oq qm lq
    have top := Nat.le_of_dvd (by omega : 0 < m) pq
    by_cases bigP : 31 ≤ p
    · have low := Nat.mul_le_mul bigP q7
      omega
    by_cases bigQ : 31 ≤ q
    · have low := Nat.mul_le_mul p7 bigQ
      omega
    have bad : 7 ∣ m ∧ 13 ∣ m := by
      rcases ps with h | h | h <;> rcases qs with j | j | j
      all_goals first | omega | exact ⟨h ▸ pm, j ▸ qm⟩ | exact ⟨j ▸ qm, h ▸ pm⟩
    exact False.elim (cross bad)

end PrimeHalfFactorSplit
