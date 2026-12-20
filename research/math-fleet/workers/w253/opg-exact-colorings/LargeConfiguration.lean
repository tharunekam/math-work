import FourPrimes
import LeastMissing
import ExtractModulus
import SieveParameters

namespace OMA.EricksonBoundary

/-- Divide an arbitrary positive gap by four large prime factors and build
the common modulus for a sieve with exactly five candidates. -/
theorem large_configuration {g p : Nat} (positive : 0 < g)
    (least : LeastMissing g p) (large : 29 ≤ p) :
    ∃ (N : Nat) (_ : SieveParameters p N), 4*p^2*(N+1) ≤ g := by
  obtain ⟨prime,odd,miss,below⟩ := least
  obtain ⟨a,b,c,d,pa,pb,pc,pd,a5,ab,bc,cd,dp,product⟩ := four_small_primes large
  have aG := below a (by omega) pa (by omega)
  have bG := below b (by omega) pb (by omega)
  have cG := below c (by omega) pc (by omega)
  have dG := below d dp pd (by omega)
  obtain ⟨z,split⟩ := product_factor pa pb pc pd ab bc cd aG bG cG dG
  have zpos : 0 < z := by
    by_contra! hz
    have eq : z=0 := by omega
    simp only [eq,Nat.mul_zero] at split
    omega
  have zG : z ∣ g := by rw [split]; exact dvd_mul_left _ _
  have cop : p.Coprime (2*z) := by
    apply prime.coprime_iff_not_dvd.mpr
    intro bad
    rcases prime.dvd_mul.mp bad with two | hz
    · have := Nat.le_of_dvd (by decide : 0 < 2) two
      omega
    · exact miss (hz.trans zG)
  let Q : Fin 4 → Nat := ![a,b,c,d]
  have Qprime : ∀ i, (Q i).Prime := by
    intro i
    fin_cases i <;> simp [Q] <;> assumption
  have Qsize : ∀ i, 5 ≤ Q i := by
    intro i
    fin_cases i <;> simp [Q] <;> omega
  have Qbelow : ∀ i, Q i < p := by
    intro i
    fin_cases i <;> simp [Q] <;> omega
  have Qfresh : ∀ i, ¬Q i ∣ p := by
    intro i h
    have eq := (Nat.prime_dvd_prime_iff_eq (Qprime i) prime).mp h
    exact (Qbelow i).ne eq
  let cfg : SieveParameters p (5*(2*z)) := {
    M := 2*z
    k := 4
    Q := Q
    positive := by omega
    coprime := cop
    budget := le_rfl
    prime := Qprime
    size := Qsize
    fresh := Qfresh
    covers := by
      intro q hq
      by_cases h2 : q.val=2
      · left
        rw [h2]
        exact dvd_mul_right _ _
      have qG := below q.val q.isLt hq h2
      by_cases qa : q.val=a
      · exact Or.inr ⟨0, by simpa [Q] using qa.symm⟩
      by_cases qb : q.val=b
      · exact Or.inr ⟨1, by simpa [Q] using qb.symm⟩
      by_cases qc : q.val=c
      · exact Or.inr ⟨2, by simpa [Q] using qc.symm⟩
      by_cases qd : q.val=d
      · exact Or.inr ⟨3, by simpa [Q] using qd.symm⟩
      exact Or.inl (prime_survives hq split qG
        (fun h => qa ((Nat.prime_dvd_prime_iff_eq hq pa).mp h))
        (fun h => qb ((Nat.prime_dvd_prime_iff_eq hq pb).mp h))
        (fun h => qc ((Nat.prime_dvd_prime_iff_eq hq pc).mp h))
        (fun h => qd ((Nat.prime_dvd_prime_iff_eq hq pd).mp h))) }
  exact ⟨_,cfg,quotient_cut product zpos split⟩

#print axioms large_configuration
end OMA.EricksonBoundary
