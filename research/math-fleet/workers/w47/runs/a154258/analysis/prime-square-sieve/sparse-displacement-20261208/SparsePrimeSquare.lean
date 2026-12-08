import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

namespace SunA154258.SparseGaps

private theorem composite_of_factor {q n : ℕ} (lo : 1 < q) (hi : q < n) (factor : q ∣ n) :
    ¬ n.Prime := by
  intro prime
  rcases prime.eq_one_or_self_of_dvd q factor with one | same <;> omega

/-- Sparse divisibility covers need not contain every prime up to the radius.
The only exceptional lower offsets are 0, 1 and 2. -/
theorem sparse_gap_progression (B P : ℕ) (width : 2 ≤ B)
    (large : 2*(B+1) ≤ P) (even : 2 ∣ P) :
    ∃ Q b : ℕ, 0 < b ∧ b < Q ∧ Q ≤ P^3 ∧ b.Coprime Q ∧
      ∀ m : ℕ, m ≡ b [MOD Q] →
        (∀ d : ℕ, d ≤ B →
          (d ≤ 2 ∨ ∃ q : ℕ, 1 < q ∧ q ∣ P ∧ q ∣ d-1) →
          ¬ (m*m-d).Prime) ∧
        (∀ d : ℕ, d ≤ B →
          (d = 0 ∨ ∃ q : ℕ, 1 < q ∧ q ∣ P ∧ q ∣ d+1) →
          ¬ (m*m+d).Prime) := by
  let A := P-1
  let D := A*A-2
  let Q := P*D
  let b := Q-A
  have sp : 6 ≤ P := by omega
  have ap : A+1=P := by dsimp [A]; omega
  have aa : 3*A ≤ A*A := Nat.mul_le_mul_right A (by omega)
  have da : D+2=A*A := by dsimp [D]; omega
  have dq : 3*D ≤ Q := Nat.mul_le_mul_right D (by omega)
  have ba : b+A=Q := by dsimp [b]; omega
  have br : b < Q := by omega
  have big : B+D < b := by omega
  have pd : P ≤ D := by omega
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
  have bound : Q ≤ P^3 := by
    have small : A*A ≤ P*P := Nat.mul_le_mul (by omega) (by omega)
    calc
      Q ≤ P*(P*P) := Nat.mul_le_mul_left P (by omega)
      _ = P^3 := by ring
  refine ⟨Q,b,by omega,br,bound,cb,?_⟩
  intro m congr
  have res : m%Q=b := congr.trans (Nat.mod_eq_of_lt br)
  let t := m/Q
  have rep : m=b+Q*t := by
    have eq := Nat.mod_add_div m Q
    rw [res] at eq
    exact eq.symm
  have mb : b ≤ m := by omega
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
  constructor
  · intro d cutoff cover
    by_cases zero : d=0
    · simpa only [zero,Nat.sub_zero] using center
    by_cases one : d=1
    · subst d
      exact composite_of_factor (q:=P) (by omega) (by omega) base
    by_cases two : d=2
    · subst d
      exact composite_of_factor (q:=D) (by omega) (by omega) ex
    rcases cover with small | ⟨q,hq,qp,div⟩
    · omega
    have qle : q≤P := Nat.le_of_dvd (by omega) qp
    have dv := Nat.dvd_sub (qp.trans base) div
    have eq : m*m-1-(d-1)=m*m-d := by omega
    exact composite_of_factor hq (by omega) (eq ▸ dv)
  · intro d cutoff cover
    rcases cover with zero | ⟨q,hq,qp,div⟩
    · simpa only [zero,Nat.add_zero] using center
    have qle : q≤P := Nat.le_of_dvd (by omega) qp
    have dv := Nat.dvd_add (qp.trans base) div
    have eq : m*m-1+(d+1)=m*m+d := by omega
    exact composite_of_factor hq (by omega) (eq ▸ dv)

/-- The same sparse progression contains arbitrarily large prime roots. -/
theorem sparse_prime_roots (B P X : ℕ) (width : 2 ≤ B)
    (large : 2*(B+1) ≤ P) (even : 2 ∣ P) :
    ∃ Q b m : ℕ, b < Q ∧ Q ≤ P^3 ∧ X < m ∧ m.Prime ∧ m ≡ b [MOD Q] ∧
        (∀ d : ℕ, d ≤ B →
          (d ≤ 2 ∨ ∃ q : ℕ, 1 < q ∧ q ∣ P ∧ q ∣ d-1) →
          ¬ (m*m-d).Prime) ∧
        (∀ d : ℕ, d ≤ B →
          (d = 0 ∨ ∃ q : ℕ, 1 < q ∧ q ∣ P ∧ q ∣ d+1) →
          ¬ (m*m+d).Prime) := by
  obtain ⟨Q,b,_,br,bound,unit,all⟩ := sparse_gap_progression B P width large even
  obtain ⟨m,top,prime,res⟩ := Nat.forall_exists_prime_gt_and_modEq X (by omega : Q≠0) unit
  exact ⟨Q,b,m,br,bound,top,prime,res,all m res⟩

#print axioms sparse_gap_progression
#print axioms sparse_prime_roots
end SunA154258.SparseGaps
