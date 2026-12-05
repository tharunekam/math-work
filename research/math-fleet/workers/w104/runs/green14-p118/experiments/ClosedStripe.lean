import RoutedPlanes

namespace Green14Parallel

def factor (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1 + 2^w * factor w n

theorem repeatRows_mul (mask w n : Nat) (bounded : mask < 2^w) :
    repeatRows mask w n = mask * factor w n := by
  induction n with
  | zero => simp [repeatRows,factor]
  | succ n ih =>
    rw [repeatRows, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt bounded,
        Nat.shiftLeft_eq, ih, factor, Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_comm (2^w) (factor w n), ← Nat.mul_assoc]
    omega

theorem factor_telescopes (w n : Nat) :
    factor w n * (2^w-1) + 1 = 2^(w*n) := by
  induction n with
  | zero => simp [factor]
  | succ n ih =>
    let b := 2^w
    have nonzero : 0<b := Nat.two_pow_pos w
    change (1+b*factor w n)*(b-1)+1 = _
    calc
      (1+b*factor w n)*(b-1)+1 = b*(factor w n*(b-1)+1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
        omega
      _ = 2^w * 2^(w*n) := by rw [show factor w n*(b-1)+1=2^(w*n) from ih]
      _ = 2^(w*(n+1)) := by rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]

theorem factor_div (w n : Nat) (nonzero : w≠0) :
    factor w n = (2^(w*n)-1)/(2^w-1) := by
  have pos : 0<2^w-1 := by have := Nat.one_lt_two_pow nonzero; omega
  have eq : 2^(w*n)-1 = factor w n * (2^w-1) := by
    have := factor_telescopes w n
    omega
  rw [eq,Nat.mul_div_cancel _ pos]

theorem closed_stripe_read (mask w l rows q : Nat) (lane : l<w) (bounded : mask<2^w) :
    readLane (mask * ((2^(w*rows)-1)/(2^w-1))) w l q =
      (decide (q<rows) && mask.testBit l) := by
  rw [← factor_div w rows (by omega), ← repeatRows_mul _ _ _ bounded]
  exact repeatRows_read _ _ _ _ _ lane bounded

#print axioms closed_stripe_read
end Green14Parallel
