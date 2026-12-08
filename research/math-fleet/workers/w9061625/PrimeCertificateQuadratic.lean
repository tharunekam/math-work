import PrimeCertificateCore

namespace PartitionPrimeCertificate

abbrev Coords := Nat × Nat

/-- Coefficient multiplication in the basis 1, X with X² = D. -/
def qmul (D : Nat) (x y : Coords) : Coords :=
  (x.1*y.1 + D*x.2*y.2, x.1*y.2 + x.2*y.1)

def qred (m : Nat) (x : Coords) : Coords := (x.1 % m, x.2 % m)

def qpow (D : Nat) (g : Coords) : Nat → Coords
  | 0 => (1,0)
  | e+1 => qmul D (qpow D g e) g

private theorem qmul_one (D : Nat) (x : Coords) : qmul D x (1,0) = x := by
  simp [qmul]

private theorem qmul_assoc (D : Nat) (x y z : Coords) :
    qmul D (qmul D x y) z = qmul D x (qmul D y z) := by
  apply Prod.ext <;> dsimp [qmul] <;> simp only [Nat.add_mul,Nat.mul_add] <;> ac_rfl

theorem qpow_add (D : Nat) (g : Coords) (i j : Nat) :
    qpow D g (i+j) = qmul D (qpow D g i) (qpow D g j) := by
  induction j with
  | zero => simp [qpow,qmul_one]
  | succ j ih => rw [Nat.add_succ,qpow,qpow,ih,qmul_assoc]

private theorem addResidue {m a b c d : Nat} (h : a%m = b%m) (k : c%m = d%m) :
    (a+c)%m = (b+d)%m := by rw [Nat.add_mod a, Nat.add_mod b, h, k]

private theorem mulResidue {m a b c d : Nat} (h : a%m = b%m) (k : c%m = d%m) :
    (a*c)%m = (b*d)%m := by rw [Nat.mul_mod a, Nat.mul_mod b, h, k]

theorem qmul_congr {m D : Nat} {a b c d : Coords}
    (h : qred m a = qred m b) (k : qred m c = qred m d) :
    qred m (qmul D a c) = qred m (qmul D b d) := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have k1 := congrArg Prod.fst k
  have k2 := congrArg Prod.snd k
  apply Prod.ext
  · exact addResidue (mulResidue h1 k1) (mulResidue (mulResidue (a := D) rfl h2) k2)
  · exact addResidue (mulResidue h1 k2) (mulResidue h2 k1)

@[simp] theorem qred_red (m : Nat) (x : Coords) : qred m (qred m x) = qred m x := by
  simp [qred]

def qloop (m D : Nat) (g : Coords) : Nat → Nat → Coords
  | 0, _ => qred m (1,0)
  | fuel+1, e =>
    if e = 0 then qred m (1,0) else
      let half := qloop m D g fuel (e/2)
      let square := qred m (qmul D half half)
      if e%2 = 0 then square else qred m (qmul D square g)

def quadPow (m D : Nat) (g : Coords) (e : Nat) : Coords := qloop m D g (e.log2+1) e

private theorem qloop_correct (m D : Nat) (g : Coords) (fuel e : Nat) (h : e < 2^fuel) :
    qloop m D g fuel e = qred m (qpow D g e) := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this,qloop,qpow]
  | succ f ih =>
    by_cases zero : e = 0
    · simp [zero,qloop,qpow]
    · rw [qloop, if_neg zero, ih (e/2) (by rw [Nat.pow_succ] at h; omega)]
      let v := qpow D g (e/2)
      have sq : qred m (qmul D (qred m v) (qred m v)) =
          qred m (qpow D g (e/2+e/2)) := by
        rw [qpow_add]
        exact qmul_congr (qred_red _ _) (qred_red _ _)
      dsimp only at ⊢
      dsimp [v] at sq
      rw [sq]
      by_cases even : e%2 = 0
      · rw [if_pos even, show e/2+e/2=e by omega]
      · rw [if_neg even]
        have he : (e/2+e/2).succ = e := by omega
        calc
          _ = qred m (qpow D g (e/2+e/2).succ) := qmul_congr (qred_red _ _) rfl
          _ = _ := by rw [he]

theorem quadPow_correct (m D : Nat) (g : Coords) (e : Nat) :
    quadPow m D g e = qred m (qpow D g e) := qloop_correct _ _ _ _ _ Nat.lt_log2_self

def separated (m : Nat) (xy : Coords) : Bool :=
  m.gcd ((xy.1 + m - 1).gcd xy.2) == 1

/-- These are the two numerical conditions tested against an explicit positive
factorization of N+1. -/
def plusValid (n D : Nat) (g : Coords) (factors : List (Nat × Nat)) : Bool :=
  1 < n && factorProduct factors == n+1 &&
    quadPow n D g (n+1) == (1,0) &&
    factors.all fun f => separated n (quadPow n D g ((n+1)/f.1))

end PartitionPrimeCertificate
