import CenteredPacket

/-! Centering an ordinary consecutive interval leaves only positive and negative powers
of two without a small odd prime divisor. Individual reserve primes cover those sites. -/

namespace Fleet687.Progression

private theorem odd_divisor_or_power (n : ℕ) (positive : 0<n) :
    (∃ a : ℕ, n=2^a) ∨ ∃ q, q.Prime ∧ q≠2 ∧ q ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases unit : n=1
    · exact Or.inl ⟨0,by simpa using unit⟩
    let q := n.minFac
    have prime : q.Prime := Nat.minFac_prime unit
    have divides : q ∣ n := Nat.minFac_dvd n
    by_cases even : q=2
    · rw [even] at divides
      obtain ⟨m, eq⟩ := divides
      rcases ih m (by omega) (by omega) with ⟨a, power⟩ | ⟨r,rp,ro,rm⟩
      · exact Or.inl ⟨a+1,by rw [eq,power,pow_succ,Nat.mul_comm]⟩
      · exact Or.inr ⟨r,rp,ro,by simpa only [eq] using dvd_mul_of_dvd_right rm 2⟩
    · exact Or.inr ⟨q,prime,even,divides⟩

def halfRadius (k : ℕ) := max 3 (k/2)
def halfSmall (k : ℕ) := (Nat.primesLE (halfRadius k)).erase 2
def powerPrimes {e : ℕ} (k : ℕ) (reserve : Fin e → ℕ) :=
  halfSmall k ∪ Finset.univ.image reserve

def powerSite (k i : ℕ) :=
  if i%2=0 then k/2+2^(i/2) else k/2-2^(i/2)

noncomputable def powerResidue {e : ℕ} (k : ℕ) (reserve : Fin e → ℕ) (q : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, reserve i=q then powerSite k h.choose.val else k/2

private theorem powerResidue_at {k e : ℕ} {reserve : Fin e → ℕ}
    (unique : Function.Injective reserve) (i : Fin e) :
    powerResidue k reserve (reserve i) = powerSite k i.val := by
  classical
  have has : ∃ j, reserve j=reserve i := ⟨i,rfl⟩
  rw [powerResidue, dif_pos has, unique has.choose_spec]

private theorem powerResidue_small {k e q : ℕ} {reserve : Fin e → ℕ}
    (fresh : ∀ i, halfRadius k < reserve i) (small : q ≤ halfRadius k) :
    powerResidue k reserve q=k/2 := by
  classical
  apply dif_neg
  rintro ⟨i,hi⟩
  have := fresh i
  omega

theorem power_packet {k L : ℕ} (logBound : k ≤ 2^L)
    {reserve : Fin (2*(L+1)) → ℕ} (unique : Function.Injective reserve)
    (fresh : ∀ i, halfRadius k < reserve i) (t : ℕ) (short : t<k) :
    ∃ q ∈ powerPrimes k reserve, t ≡ powerResidue k reserve q [MOD q] := by
  let m := k/2
  have anySmall {q : ℕ} (hq : q ∈ halfSmall k) : q ∈ powerPrimes k reserve :=
    Finset.mem_union.mpr (Or.inl hq)
  have anyReserve (i : Fin (2*(L+1))) : reserve i ∈ powerPrimes k reserve :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have large : 3 ≤ halfRadius k := le_max_left _ _
  by_cases same : t=m
  · have inside : 3 ∈ halfSmall k := Finset.mem_erase.mpr
        ⟨by decide,Nat.mem_primesLE.mpr ⟨large,Nat.prime_three⟩⟩
    refine ⟨3,anySmall inside,?_⟩
    rw [powerResidue_small fresh large, same]
    rfl
  let d : ℕ := if t < m then m - t else t - m
  have side : t=m+d ∨ m=t+d := by dsimp [d]; split <;> omega
  have radius : d ≤ k/2 := by dsimp [d,m]; split <;> omega
  have pos : 0<d := by omega
  rcases odd_divisor_or_power d pos with ⟨a, power⟩ | ⟨q,prime,odd,div⟩
  · have exponent : a ≤ L := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by omega)
    rcases side with right | left
    · let i : Fin (2*(L+1)) := ⟨2*a,by omega⟩
      refine ⟨reserve i,anyReserve i,?_⟩
      rw [powerResidue_at unique]
      have value : t=powerSite k i.val := by
        change t=(if (2*a)%2=0 then k/2+2^((2*a)/2) else k/2-2^((2*a)/2))
        rw [if_pos (by omega), show 2*a/2=a by omega]
        simpa only [m,power] using right
      exact congrArg (fun n => n % reserve i) value
    · let i : Fin (2*(L+1)) := ⟨2*a+1,by omega⟩
      refine ⟨reserve i,anyReserve i,?_⟩
      rw [powerResidue_at unique]
      have value : t=powerSite k i.val := by
        change t=(if (2*a+1)%2=0 then k/2+2^((2*a+1)/2) else k/2-2^((2*a+1)/2))
        rw [if_neg (by omega), show (2*a+1)/2=a by omega]
        change t=m-2^a
        omega
      exact congrArg (fun n => n % reserve i) value
  · have bound : q ≤ halfRadius k :=
      (Nat.le_of_dvd pos div).trans (radius.trans (le_max_right _ _))
    have inside : q ∈ halfSmall k := Finset.mem_erase.mpr ⟨odd,Nat.mem_primesLE.mpr ⟨bound,prime⟩⟩
    refine ⟨q,anySmall inside,?_⟩
    rw [powerResidue_small fresh bound]
    change t ≡ m [MOD q]
    have zero := Nat.modEq_zero_iff_dvd.mpr div
    rcases side with right | left
    · rw [right]
      simpa only [Nat.add_zero] using zero.add_left m
    · rw [left]
      simpa only [Nat.add_zero] using (zero.add_left t).symm

#print axioms power_packet

end Fleet687.Progression
