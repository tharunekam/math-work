import Init

namespace EricksonInterior

/-- This is definitionally the arithmetic target `OMA.EricksonBoundary.TriangleGoal`. -/
def TriangleWitness (c m : Nat) : Prop :=
  ∃ p L e d : Nat, 0 < p ∧ L%2=1 ∧ d ≤ L ∧ c=p*(3*L+e)+d+1 ∧
    3*L+e+d+1 < m ∧ p*(L+e)+d+1 < m ∧ ∀ i, 2 ≤ i → i ≤ p → ¬ i ∣ m-1-d

def intervalFactorial : Nat → Nat
  | 0 => 1
  | a+1 => (a+1) * intervalFactorial a

private theorem divides_intervalFactorial {i a : Nat} (pos : 0 < i) (le : i ≤ a) :
    i ∣ intervalFactorial a := by
  induction a with
  | zero => omega
  | succ a ih =>
    unfold intervalFactorial
    by_cases eq : i = a+1
    · subst i
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

private theorem reject_divisors {v a : Nat} (cop : Nat.gcd v (intervalFactorial a) = 1)
    {i : Nat} (lower : 2 ≤ i) (upper : i ≤ a) : ¬ i ∣ v := by
  intro hi
  have h := Nat.dvd_gcd hi (divides_intervalFactorial (by omega) upper)
  rw [cop] at h
  have := Nat.le_of_dvd (by decide : 0 < 1) h
  omega

/-- These constant arithmetic checks apply to every color count in `[lo,hi]`. -/
def intervalValid (g lo hi a b : Nat) : Bool :=
  let L := 2*((b/3-1)/2)+1
  let e := b-3*L
  decide (2 ≤ a ∧ L%2=1 ∧ b=3*L+e ∧ a*b+1 ≤ lo ∧ hi ≤ a*b+1+L ∧
    g < (a-1)*b ∧ g < 2*a*L ∧ (a*b-g).gcd (intervalFactorial a)=1)

theorem interval_triangle {g lo hi a b c m : Nat}
    (valid : intervalValid g lo hi a b = true) (lower : lo ≤ c) (upper : c ≤ hi)
    (gap : c = m+g) : TriangleWitness c m := by
  let L := 2*((b/3-1)/2)+1
  let e := b-3*L
  have h : 2 ≤ a ∧ L%2=1 ∧ b=3*L+e ∧ a*b+1 ≤ lo ∧ hi ≤ a*b+1+L ∧
      g < (a-1)*b ∧ g < 2*a*L ∧ (a*b-g).gcd (intervalFactorial a)=1 :=
    of_decide_eq_true valid
  obtain ⟨ha,odd,split,start,stop,left,right,coprime⟩ := h
  let d := c-(a*b+1)
  have palette : c = a*b+d+1 := by dsimp [d]; omega
  have algLeft : (a-1)*b+b = a*b := by
    cases a with
    | zero => omega
    | succ a => simp [Nat.succ_mul]
  have algRight : a*b = 2*(a*L)+a*(L+e) := calc
    a*b = a*(2*L+(L+e)) := by congr 1; omega
    _ = a*(2*L) + a*(L+e) := Nat.mul_add _ _ _
    _ = 2*(a*L)+a*(L+e) := by rw [Nat.mul_left_comm a 2 L]
  rw [Nat.mul_assoc] at right
  refine ⟨a,L,e,d,by omega,odd,by omega,?_,by omega,by omega,?_⟩
  · simpa only [← split] using palette
  · intro i hmin hmax
    have target : m-1-d = a*b-g := by omega
    rw [target]
    exact reject_divisors coprime hmin hmax

end EricksonInterior
