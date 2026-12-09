import Support53791CatalogueCore

namespace Erdos1052.Catalogue53791.Factorial

open Erdos1052.Support53791.Catalogue

/-- The product of all positive integers up to the cutoff. -/
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

theorem dvd_fac {d B : Nat} (positive : 0 < d) (small : d ≤ B) : d ∣ fac B := by
  induction B with
  | zero => omega
  | succ n ih =>
    by_cases last : d = n+1
    · subst d
      exact ⟨fac n, rfl⟩
    · have prior := ih (show d ≤ n by omega)
      exact Nat.dvd_trans prior ⟨n+1, Nat.mul_comm _ _⟩

/-- If the product is coprime to the factorial, none of its factors below
the square cutoff can itself have a proper divisor. -/
theorem noProperDivisor_of_factorial_coprime {p N B : Nat}
    (member : p ∣ N) (bound : p < (B+1)*(B+1)) (cop : Nat.gcd N (fac B) = 1) :
    NoProperDivisor p := by
  intro d hd hdp dvd
  obtain ⟨k, hk⟩ := dvd
  have kgt : 1 < k := by
    by_cases z : k=0
    · subst k
      simp at hk
      omega
    by_cases o : k=1
    · subst k
      simp at hk
      omega
    omega
  have exclude (t : Nat) (nt : 1 < t) (short : t ≤ B) (tp : t ∣ p) : False := by
    have h := Nat.dvd_gcd (Nat.dvd_trans tp member) (dvd_fac (by omega : 0 < t) short)
    rw [cop] at h
    have ht := Nat.le_of_dvd (by decide : 0 < 1) h
    omega
  by_cases short : d ≤ B
  · exact exclude d hd short ⟨k,hk⟩
  · have ks : k ≤ B := by
      by_cases ks : k ≤ B
      · exact ks
      · have lower : (B+1)*(B+1) ≤ d*k :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
    exact exclude k kgt ks ⟨d,hk.trans (Nat.mul_comm d k)⟩

theorem noProperDivisor_of_factorial_residue {p N B R : Nat}
    (member : p ∣ N) (bound : p < (B+1)*(B+1))
    (residue : fac B % N = R) (cop : Nat.gcd R N = 1) : NoProperDivisor p := by
  apply noProperDivisor_of_factorial_coprime member bound
  rw [Nat.gcd_rec, residue]
  exact cop

/-- The cutoff-product argument also certifies a whole list at once. -/
theorem list_noProperDivisor_of_factorial_residue {ps : List Nat} {B R : Nat}
    (bound : ∀ p ∈ ps, p < (B+1)*(B+1)) (residue : fac B % ps.prod = R)
    (cop : Nat.gcd R ps.prod = 1) : ∀ p ∈ ps, NoProperDivisor p := by
  intro p hp
  have divides {xs : List Nat} (h : p ∈ xs) : p ∣ xs.prod := by
    induction xs with
    | nil => simp at h
    | cons a as ih =>
      rcases List.mem_cons.mp h with eq | mem
      · subst a
        exact ⟨as.prod, rfl⟩
      · exact Nat.dvd_trans (ih mem) ⟨a, Nat.mul_comm _ _⟩
  exact noProperDivisor_of_factorial_residue (divides hp) (bound p hp) residue cop

#print axioms list_noProperDivisor_of_factorial_residue

end Erdos1052.Catalogue53791.Factorial
