import Mathlib.Data.Nat.Fib.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

namespace SunA154258.PrimorialGaps

private theorem composite_of_factor {q n : ℕ} (lo : 1 < q) (hi : q < n) (factor : q ∣ n) :
    ¬ n.Prime := by
  intro prime
  rcases prime.eq_one_or_self_of_dvd q factor with one | same <;> omega

/-- Every member of one explicitly bounded reduced progression has an entire
prime-free square window. The exceptional lower offset 2 uses the divisor D.
All noncentral upper offsets use primes dividing d+1. -/
theorem gap_progression (B : ℕ) (width : 2 ≤ B) :
    ∃ Q b : ℕ, 0 < b ∧ b < Q ∧ Q ≤ 64^(B+1) ∧ b.Coprime Q ∧
      ∀ m : ℕ, m ≡ b [MOD Q] →
        ∀ d : ℕ, d ≤ B → ¬ (m*m-d).Prime ∧ ¬ (m*m+d).Prime := by
  let P := primorial (B+1)
  let A := P-1
  let D := A*A-2
  let Q := P*D
  let b := Q-A
  have pw : B+1 ≤ P := le_primorial_self
  have three : 3 ≤ B+1 := by omega
  have sp : 6 ≤ P := by
    have mono := primorial_mono three
    have six : primorial 3 = 6 := by decide +kernel
    simpa only [six] using mono
  have ap : A+1=P := by dsimp [A]; omega
  have aa : 3*A ≤ A*A := Nat.mul_le_mul_right A (by omega)
  have da : D+2=A*A := by dsimp [D]; omega
  have dq : 3*D ≤ Q := Nat.mul_le_mul_right D (by omega)
  have ba : b+A=Q := by dsimp [b]; omega
  have br : b < Q := by omega
  have even : 2 ∣ P := Nat.prime_two.dvd_primorial_iff.mpr (by omega)
  have aodd : ¬ 2 ∣ A := by
    intro ha
    have dv := Nat.dvd_sub even ha
    have one : P-A=1 := by omega
    rw [one] at dv
    exact Nat.prime_two.not_dvd_one dv
  have caP : A.Coprime P := by
    apply Nat.gcd_eq_one_iff.mpr
    intro u ua up
    have dv := Nat.dvd_sub up ua
    have one : P-A=1 := by omega
    exact Nat.eq_one_of_dvd_one (one ▸ dv)
  have caD : A.Coprime D := by
    apply Nat.gcd_eq_one_iff.mpr
    intro u ua ud
    have dvs := Nat.dvd_sub (ua.trans (Nat.dvd_mul_right A A)) ud
    have two : A*A-D=2 := by omega
    rw [two] at dvs
    rcases Nat.prime_two.eq_one_or_self_of_dvd u dvs with h | h
    · exact h
    · exact False.elim (aodd (h ▸ ua))
  have cb : b.Coprime Q := by
    apply Nat.gcd_eq_one_iff.mpr
    intro u ub uq
    have dv := Nat.dvd_sub uq ub
    have eq : Q-b=A := by omega
    exact Nat.gcd_eq_one_iff.mp (caP.mul_right caD) u (eq ▸ dv) uq
  have bound : Q ≤ 64^(B+1) := by
    have small : A*A ≤ P*P := Nat.mul_le_mul (by omega) (by omega)
    calc
      Q ≤ P*(P*P) := Nat.mul_le_mul_left P (by omega)
      _ = P^3 := by ring
      _ ≤ (4^(B+1))^3 := Nat.pow_le_pow_left (primorial_le_four_pow (B+1)) 3
      _ = (4^3 : ℕ)^(B+1) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm (B+1) 3]
      _ = 64^(B+1) := rfl
  refine ⟨Q,b,by omega,br,bound,cb,?_⟩
  intro m congr d cutoff
  have res : m%Q=b := congr.trans (Nat.mod_eq_of_lt br)
  let t := m/Q
  have rep : m=b+Q*t := by
    have eq := Nat.mod_add_div m Q
    rw [res] at eq
    exact eq.symm
  have plus : m+A=Q*(t+1) := by
    rw [rep,Nat.mul_add,Nat.mul_one]
    omega
  have pl : P ∣ m+A := by
    rw [plus]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right P D) (t+1)
  have dl : D ∣ m+A := by
    rw [plus]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left D P) (t+1)
  have minus : P ∣ m-1 := by
    have dv := Nat.dvd_sub pl (Nat.dvd_refl P)
    have eq : m+A-P=m-1 := by omega
    exact eq ▸ dv
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 1≤m by omega)
  have base : P ∣ m*m-1 := by
    have he : m-1=v := by omega
    have id : m*m=1+(m-1)*(m+1) := by rw [he,hv]; ring
    have eq : m*m-1=(m-1)*(m+1) := by omega
    rw [eq]
    exact Nat.dvd_mul_right_of_dvd minus _
  have ex : D ∣ m*m-2 := by
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (show A≤m by omega)
    have id : m*m=A*A+(m+A)*w := by rw [hw]; ring
    have eq : m*m-2=D+(m+A)*w := by omega
    rw [eq]
    exact Nat.dvd_add (Nat.dvd_refl _) (Nat.dvd_mul_right_of_dvd dl _)
  have msq : 2*m≤m*m := Nat.mul_le_mul_right m (by omega)
  have center : ¬ (m*m).Prime :=
    composite_of_factor (q:=m) (by omega) (by omega) (Nat.dvd_mul_right _ _)
  by_cases zero : d=0
  · simpa only [zero,Nat.sub_zero,Nat.add_zero] using And.intro center center
  · constructor
    · by_cases one : d=1
      · subst d
        exact composite_of_factor (q:=P) (by omega) (by omega) base
      · by_cases two : d=2
        · subst d
          exact composite_of_factor (q:=D) (by omega) (by omega) ex
        · obtain ⟨q,prime,div⟩ := Nat.exists_prime_and_dvd (n:=d-1) (by omega)
          have qle := Nat.le_of_dvd (show 0<d-1 by omega) div
          have qp : q ∣ P := prime.dvd_primorial_iff.mpr (by omega)
          have dv := Nat.dvd_sub (qp.trans base) div
          have eq : m*m-1-(d-1)=m*m-d := by omega
          exact composite_of_factor prime.one_lt (by omega) (eq ▸ dv)
    · obtain ⟨q,prime,div⟩ := Nat.exists_prime_and_dvd (n:=d+1) (by omega)
      have qle := Nat.le_of_dvd (show 0<d+1 by omega) div
      have qp : q ∣ P := prime.dvd_primorial_iff.mpr (by omega)
      have dv := Nat.dvd_add (qp.trans base) div
      have eq : m*m-1+(d+1)=m*m+d := by omega
      exact composite_of_factor prime.one_lt (by omega) (eq ▸ dv)

/-- The reduced class contains arbitrarily large prime roots. -/
theorem arbitrarily_large_prime_roots (B X : ℕ) (width : 2 ≤ B) :
    ∃ Q b m : ℕ, b < Q ∧ Q ≤ 64^(B+1) ∧ X < m ∧ m.Prime ∧ m ≡ b [MOD Q] ∧
      ∀ d : ℕ, d ≤ B → ¬ (m*m-d).Prime ∧ ¬ (m*m+d).Prime := by
  obtain ⟨Q,b,_,br,bound,unit,all⟩ := gap_progression B width
  obtain ⟨m,top,prime,res⟩ := Nat.forall_exists_prime_gt_and_modEq X (by omega : Q≠0) unit
  exact ⟨Q,b,m,br,bound,top,prime,res,all m res⟩

/-- A quantitative obstruction to covering A154258 with a bounded pair of Fibonacci
indices. One reduced class rules out the entire index box and all h ≤ H. -/
theorem escape_index_box (S T H : ℕ) :
    let B := max 2 (max H (Nat.fib S+(Nat.fib T)^2))
    ∃ Q b : ℕ, 0<b ∧ b<Q ∧ Q≤64^(B+1) ∧ b.Coprime Q ∧
      ∀ m : ℕ, m≡b [MOD Q] → ∀ h≤H, ∀ p i j : ℕ, p.Prime →
        p+Nat.fib i+(Nat.fib j)^2=m*m+h → S<i ∨ T<j := by
  let B := max 2 (max H (Nat.fib S+(Nat.fib T)^2))
  obtain ⟨Q,b,pos,br,bound,unit,all⟩ := gap_progression B (le_max_left _ _)
  refine ⟨Q,b,pos,br,bound,unit,?_⟩
  intro m res h hh p i j prime sum
  by_contra bad
  have si : i≤S := by omega
  have tj : j≤T := by omega
  let f := Nat.fib i+(Nat.fib j)^2
  have fl : f≤B := le_trans
    (Nat.add_le_add (Nat.fib_mono si) (Nat.pow_le_pow_left (Nat.fib_mono tj) 2))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hl : h≤B := le_trans hh (le_trans (le_max_left _ _) (le_max_right _ _))
  have eq : p+f=m*m+h := by dsimp [f]; omega
  by_cases ord : f≤h
  · have ep : p=m*m+(h-f) := by omega
    exact (all m res (h-f) (by omega)).2 (ep ▸ prime)
  · have ep : p=m*m-(f-h) := by omega
    exact (all m res (f-h) (by omega)).1 (ep ▸ prime)

#print axioms escape_index_box
#print axioms gap_progression
#print axioms arbitrarily_large_prime_roots
end SunA154258.PrimorialGaps
