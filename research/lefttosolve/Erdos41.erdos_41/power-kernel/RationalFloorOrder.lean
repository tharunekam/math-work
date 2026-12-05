module
prelude
public import RationalPowerOrder

@[expose] public section
namespace Erdos41.RationalFloorOrder
open RationalPowerOrder

def term (p q n : Nat) := p^n/q^n

private theorem floor_slope (p q a b : Nat) (hp : 0<p) (hq : 0<q) (hb : 0<b) :
    p*(a/b)<q*((p*a)/(q*b))+q ∧ q*((p*a)/(q*b))<p*(a/b)+p := by
  have lower := Nat.mul_le_mul_left p (Nat.div_mul_le_self a b)
  have upper := Nat.div_mul_le_self (p*a) (q*b)
  have u : p*a<((p*a)/(q*b)+1)*(q*b) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos hq hb)).mp (Nat.lt_succ_self _)
  have v : a<(a/b+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  constructor
  · have bound : (p*(a/b))*b < (q*((p*a)/(q*b))+q)*b := by
      calc
        (p*(a/b))*b = p*((a/b)*b) := Nat.mul_assoc ..
        _ ≤ p*a := lower
        _ < ((p*a)/(q*b)+1)*(q*b) := u
        _ = (q*((p*a)/(q*b))+q)*b := by simp only [Nat.add_mul,Nat.one_mul]; ac_rfl
    exact Nat.lt_of_mul_lt_mul_right bound
  · have bound : (q*((p*a)/(q*b)))*b < (p*(a/b)+p)*b := by
      calc
        (q*((p*a)/(q*b)))*b = ((p*a)/(q*b))*(q*b) := by ac_rfl
        _ ≤ p*a := upper
        _ < p*((a/b+1)*b) := Nat.mul_lt_mul_of_pos_left v hp
        _ = (p*(a/b)+p)*b := by simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul]; ac_rfl
    exact Nat.lt_of_mul_lt_mul_right bound

private theorem next_term (p q n : Nat) : term p q (n+1)=(p*p^n)/(q*q^n) := by
  simp [term,Nat.pow_succ,Nat.mul_comm]

theorem recurrence_defect (p q n : Nat) (hq : 0<q) (hp : q<p) :
    p*term p q n≤q*term p q (n+1)+p ∧ q*term p q (n+1)≤p*term p q n+p := by
  have h := floor_slope p q (p^n) (q^n) (by omega) hq (Nat.pow_pos hq)
  rw [next_term]
  change p*(p^n/q^n)≤q*((p*p^n)/(q*q^n))+p ∧ _
  change _ ∧ q*((p*p^n)/(q*q^n))≤p*(p^n/q^n)+p
  omega

private theorem linear_growth (p q : Nat) (hp : q<p) (n : Nat) :
    (q+n)*q^n≤q*p^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : (q+n+1)*q≤(q+n)*(q+1) := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      omega
    calc
      _ = ((q+n+1)*q)*q^n := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((q+n)*(q+1))*q^n := Nat.mul_le_mul_right _ step
      _ = (q+1)*((q+n)*q^n) := by ac_rfl
      _ ≤ (q+1)*(q*p^n) := Nat.mul_le_mul_left _ ih
      _ ≤ p*(q*p^n) := Nat.mul_le_mul_right _ hp
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

private theorem eventually_large (p q n : Nat) (hq : 0<q) (hp : q<p) (hn : q*q≤n) :
    q≤term p q n := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos hq)).mpr
  apply Nat.le_of_mul_le_mul_left (c := q) _ hq
  calc
    q*(q*q^n) = (q*q)*q^n := (Nat.mul_assoc ..).symm
    _ ≤ (q+n)*q^n := Nat.mul_le_mul_right _ (by omega)
    _ ≤ q*p^n := linear_growth p q hp n

private theorem increases (p q n : Nat) (hq : 0<q) (hp : q<p) (hn : q*q≤n) :
    term p q n<term p q (n+1) := by
  have high := eventually_large p q n hq hp hn
  have factor : q*(term p q n+1)≤p*term p q n := by
    calc
      _ = q*term p q n+q := Nat.mul_succ ..
      _ ≤ q*term p q n+term p q n := Nat.add_le_add_left high _
      _ = (q+1)*term p q n := (Nat.succ_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hp
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos hq)).mpr
  calc
    (term p q n+1)*q^(n+1) = (q*(term p q n+1))*q^n := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ (p*term p q n)*q^n := Nat.mul_le_mul_right _ factor
    _ = p*(term p q n*q^n) := Nat.mul_assoc ..
    _ ≤ p*p^n := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
    _ = p^(n+1) := by rw [Nat.pow_succ,Nat.mul_comm]

/-- Every tail of the integer parts of rational powers fails order p+q. -/
theorem no_tail_at_order (p q : Nat) (hq : 0<q) (hp : q<p) (m : Nat) :
    ¬ BH (p+q) (tail (term p q) m) := by
  apply bounded_defect_excludes (term p q) p q p (q*q) (by omega)
  · intro i j hi lt
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : i=j
      · subst j; exact increases p q i hq hp hi
      · exact Nat.lt_trans (ih (by omega)) (increases p q j hq hp (by omega))
  · intro i _; exact recurrence_defect p q i hq hp

end Erdos41.RationalFloorOrder
#print axioms Erdos41.RationalFloorOrder.recurrence_defect
#print axioms Erdos41.RationalFloorOrder.no_tail_at_order
