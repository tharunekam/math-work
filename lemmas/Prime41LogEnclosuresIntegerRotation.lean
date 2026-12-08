import CertifiedLogRotation
import Prime41LogEnclosuresPowers

/-!
# Excluding all earlier binary shifts with integer powers

Raise both sides of the closed Euler window to the power `10^30`. Bernoulli's
inequality puts the powered lower endpoint above one half. The three certified
power cells then place the binary exponent within the lattice strip already
excluded by `CertifiedLogRotation`. The dyadic multiplier is `2^i / 2^j`.
-/

namespace Erdos1052.Prime41LogEnclosures

local notation "S" => (1000000000000000000000000000000 : Nat)
local notation "L" => (357552004618083693165971307522 : Nat)
local notation "H" => (321928094887362347870319429489 : Nat)
local notation "W" => (86559105706133573143891833 : Nat)

private theorem bernoulli (q n : Nat) :
    (q+1)^(n+1) ≤ q^(n+1) + (n+1)*(q+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have le : (q+1)^n*q ≤ (q+1)^n*(q+1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    calc
      (q+1)^(n+1+1) = (q+1)^(n+1)*q + (q+1)^(n+1) := by
        rw [Nat.pow_succ (q+1) (n+1), Nat.mul_add, Nat.mul_one]
      _ ≤ (q^(n+1)+(n+1)*(q+1)^n)*q + (q+1)^(n+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ = q^(n+1+1) + (n+1)*((q+1)^n*q) + (q+1)^(n+1) := by
        rw [Nat.add_mul, Nat.pow_succ q (n+1), Nat.mul_assoc]
      _ ≤ q^(n+1+1) + (n+1)*((q+1)^n*(q+1)) + (q+1)^(n+1) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _) _
      _ = q^(n+1+1)+(n+1+1)*(q+1)^(n+1) := by
        rw [← Nat.pow_succ, Nat.succ_mul (n+1) ((q+1)^(n+1)), Nat.add_assoc]

private theorem lower_half {q s : Nat} (hq : 0 < q) (hs : 0 < s)
    (hsmall : 2*s < q) : q^s < 2*(q-1)^s := by
  cases q with
  | zero => contradiction
  | succ r =>
    cases s with
    | zero => contradiction
    | succ n =>
      have hp : 0 < (r+1)^n := Nat.pow_pos (Nat.zero_lt_succ _)
      have d := Nat.mul_lt_mul_of_pos_right hsmall hp
      have dbl : 2*((n+1)*(r+1)^n) < (r+1)^(n+1) := by
        rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm ((r+1)^n) (r+1)]
        exact d
      have bern := bernoulli r n
      change (r+1)^(n+1) < 2*r^(n+1)
      omega

private theorem bottom_power {q s x y : Nat} (hs : 0 < s) (hq : 0 < q)
    (hsmall : 2*s < q) (hy : 0 < y) (h : (q-1)*y ≤ q*x) : y^s < 2*x^s := by
  have b := lower_half hq hs hsmall
  have c := Nat.pow_le_pow_left h s
  simp only [Nat.mul_pow] at c
  apply Nat.lt_of_mul_lt_mul_left (a := q^s)
  calc
    q^s*y^s < (2*(q-1)^s)*y^s := Nat.mul_lt_mul_of_pos_right b (Nat.pow_pos hy)
    _ = 2*((q-1)^s*y^s) := Nat.mul_assoc _ _ _
    _ ≤ 2*(q^s*x^s) := Nat.mul_le_mul_left _ c
    _ = q^s*(2*x^s) := Nat.mul_left_comm _ _ _

private theorem top_power {s x y w d c : Nat} (hy : 0 < y)
    (bound : c^s < d^s * 2^w) (h : d*x ≤ c*y) : x^s < 2^w*y^s := by
  have cmp := Nat.pow_le_pow_left h s
  simp only [Nat.mul_pow] at cmp
  apply Nat.lt_of_mul_lt_mul_left (a := d^s)
  calc
    d^s*x^s ≤ c^s*y^s := cmp
    _ < (d^s*2^w)*y^s := Nat.mul_lt_mul_of_pos_right bound (Nat.pow_pos hy)
    _ = d^s*(2^w*y^s) := Nat.mul_assoc _ _ _

private theorem dyadic_cell {a b s t u k : Nat}
    (hb : 2^k=b) (hu : u=t+1)
    (h : b^s*2^t < a^s ∧ a^s < b^s*2^u) :
    2^(k*s+t) ≤ a^s ∧ a^s ≤ 2^(k*s+t+1) := by
  have eq (z : Nat) : 2^(k*s+z) = b^s*2^z := by
    rw [Nat.pow_add, Nat.pow_mul, hb]
  constructor
  · rw [eq]
    exact Nat.le_of_lt h.1
  · rw [Nat.add_assoc, eq, ← hu]
    exact Nat.le_of_lt h.2

private theorem numerator_bounds {h a s m b : Nat} (v i : Nat)
    (hh : 2^m ≤ h^s ∧ h^s ≤ 2^(m+1))
    (ha : 2^b ≤ a^s ∧ a^s ≤ 2^(b+1)) :
    2^(m+b*v+i*s) ≤ (h*a^v*2^i)^s ∧
    (h*a^v*2^i)^s ≤ 2^(m+b*v+i*s+v+1) := by
  have power : (a^v)^s = (a^s)^v := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm v s]
  have form : (h*a^v*2^i)^s = h^s*(a^s)^v*(2^i)^s := by
    simp only [Nat.mul_pow, power]
  have lo := Nat.mul_le_mul_right ((2^i)^s)
    (Nat.mul_le_mul hh.1 (Nat.pow_le_pow_left ha.1 v))
  have hi := Nat.mul_le_mul_right ((2^i)^s)
    (Nat.mul_le_mul hh.2 (Nat.pow_le_pow_left ha.2 v))
  rw [form]
  constructor
  · simpa only [Nat.pow_add, Nat.pow_mul] using lo
  · have ex : m+b*v+i*s+v+1 = (m+1)+(b+1)*v+i*s := by
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    rw [ex]
    simpa only [Nat.pow_add, Nat.pow_mul] using hi

/-- The closed rational window after clearing the positive denominators. -/
def ClosedEulerShift (h v i j : Nat) : Prop :=
  (2^761-1)*2^j ≤ 2^761*(h*41^v*2^i) ∧
  100000*(h*41^v*2^i) ≤ 100006*2^j

private theorem exponent_strip {x s j lo hi cap : Nat}
    (bounds : 2^lo ≤ x^s ∧ x^s ≤ 2^hi)
    (hbot : (2^j)^s < 2*x^s) (htop : x^s < 2^cap*(2^j)^s) :
    j*s < hi+1 ∧ lo < cap+j*s := by
  constructor
  · apply (Nat.pow_lt_pow_iff_right (a:=2) (by decide)).mp
    calc
      2^(j*s) = (2^j)^s := Nat.pow_mul _ _ _
      _ < 2*x^s := hbot
      _ ≤ 2*2^hi := Nat.mul_le_mul_left _ bounds.2
      _ = 2^hi*2 := Nat.mul_comm _ _
      _ = 2^(hi+1) := (Nat.pow_succ _ _).symm
  · apply (Nat.pow_lt_pow_iff_right (a:=2) (by decide)).mp
    calc
      2^lo ≤ x^s := bounds.1
      _ < 2^cap*(2^j)^s := htop
      _ = 2^(cap+j*s) := by rw [Nat.pow_add, Nat.pow_mul]

set_option exponentiation.threshold 800 in
private theorem window_strip {h v i j m : Nat}
    (hh : 2^m ≤ h^S ∧ h^S ≤ 2^(m+1)) (hwin : ClosedEulerShift h v i j) :
    j*S < m+(5*S+L)*v+i*S+v+2 ∧ m+(5*S+L)*v+i*S < W+1+j*S := by
  have hy : 0 < (2:Nat)^j := Nat.pow_pos (by decide)
  have n := numerator_bounds (h:=h) (a:=41) (s:=S) (m:=m) (b:=5*S+L) v i hh
    (dyadic_cell (a:=41) (b:=32) (u:=357552004618083693165971307523) (k:=5) (t:=L) (s:=S) (by decide) (by decide) pow_cell_41)
  have hbot := bottom_power (s:=S) (by decide) (by decide) (by decide) hy hwin.1
  have upper_window := top_power (s:=S) (w:=86559105706133573143891834)
    (d:=100000) (c:=100006) (x:=h*41^v*2^i) (y:=2^j) hy pow_cell_cap.2 hwin.2
  rw [show W+1 = 86559105706133573143891834 by decide]
  exact exponent_strip (x:=h*41^v*2^i) (s:=S) (j:=j)
    (lo:=m+(5*S+L)*v+i*S) (hi:=m+(5*S+L)*v+i*S+v+1)
    (cap:=86559105706133573143891834) n hbot upper_window

private theorem one_bound (s : Nat) : 2^0 ≤ 1^s ∧ 1^s ≤ 2^(0+1) := by simp

/-- Every pair of binary shifts misses the closed window before the no-five endpoint. -/
theorem no_earlier_one {v : Nat} (hv : 1 ≤ v) (ht : v < 1047649) (i j : Nat) :
    ¬ ClosedEulerShift 1 v i j := by
  intro win
  have strip := window_strip (h:=1) (v:=v) (i:=i) (j:=j) (m:=0) (one_bound S) win
  clear win
  have avoid := CertifiedLogRotation.unshifted_avoids (v:=(v:Int)) (by omega) (by omega)
  apply avoid ((j:Int) - i - 5*(v:Int))
  dsimp only [CertifiedLogRotation.scale, CertifiedLogRotation.step, CertifiedLogRotation.cap]
  omega

/-- Every pair of binary shifts misses the closed window before the factor-five endpoint. -/
theorem no_earlier_five {v : Nat} (ht : v < 806816) (i j : Nat) :
    ¬ ClosedEulerShift 5 v i j := by
  intro win
  have hf := dyadic_cell (a:=5) (b:=4) (u:=321928094887362347870319429490) (k:=2) (s:=S) (t:=H) (by decide) (by decide) pow_cell_5
  have strip := window_strip (h:=5) (v:=v) (i:=i) (j:=j) (m:=2*S+H) hf win
  clear hf win
  have avoid := CertifiedLogRotation.shifted_avoids (v:=(v:Int)) (by omega) (by omega)
  apply avoid ((j:Int) - i - 5*(v:Int) - 2)
  dsimp only [CertifiedLogRotation.scale, CertifiedLogRotation.shift,
    CertifiedLogRotation.step, CertifiedLogRotation.cap]
  omega

#print axioms no_earlier_one
#print axioms no_earlier_five

end Erdos1052.Prime41LogEnclosures
