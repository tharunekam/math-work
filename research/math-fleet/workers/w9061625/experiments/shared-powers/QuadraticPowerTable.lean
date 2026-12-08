import PrimeCertificateQuadratic

namespace PartitionPrimeCertificate

/-- Consecutive powers with exponents 1, 2, 4, ... in the quadratic algebra. -/
def squareTable (m D : Nat) : Nat → Coords → List Coords
  | 0, _ => []
  | t+1, g => g :: squareTable m D t (qred m (qmul D g g))

/-- Multiply the entries selected by the binary digits of the exponent. -/
def fromTable (m D : Nat) : List Coords → Nat → Coords
  | [], _ => qred m (1,0)
  | b :: bs, e =>
    if e = 0 then qred m (1,0) else
      let tail := fromTable m D bs (e / 2)
      if e % 2 = 0 then tail else qred m (qmul D tail b)

private theorem pow_congr (m D : Nat) {a b : Coords}
    (h : qred m a = qred m b) (e : Nat) :
    qred m (qpow D a e) = qred m (qpow D b e) := by
  induction e with
  | zero => rfl
  | succ e ih => exact qmul_congr ih h

private theorem pow_square (D : Nat) (g : Coords) (e : Nat) :
    qpow D (qmul D g g) e = qpow D g (2*e) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have p2 : qpow D g 2 = qmul D g g := by simp [qpow,qmul]
    calc
      qpow D (qmul D g g) (e+1) = qmul D (qpow D g (2*e)) (qmul D g g) :=
        congrArg (fun z => qmul D z (qmul D g g)) ih
      _ = qmul D (qpow D g (2*e)) (qpow D g 2) := by rw [p2]
      _ = qpow D g (2*e+2) := (qpow_add D g (2*e) 2).symm
      _ = qpow D g (2*(e+1)) := by rw [Nat.mul_succ]

theorem fromTable_correct (m D t : Nat) (g : Coords) (e : Nat) (bound : e < 2^t) :
    fromTable m D (squareTable m D t g) e = qred m (qpow D g e) := by
  induction t generalizing g e with
  | zero =>
    have h : e = 0 := by simpa using bound
    simp [h, squareTable, fromTable, qpow]
  | succ t ih =>
    by_cases hz : e = 0
    · simp [hz,squareTable,fromTable,qpow]
    · have half : e/2 < 2^t := by rw [Nat.pow_succ] at bound; omega
      have ht : fromTable m D (squareTable m D t (qred m (qmul D g g))) (e/2) =
          qred m (qpow D g (2*(e/2))) := by
        rw [ih _ _ half, ← pow_square]
        exact pow_congr _ _ (qred_red _ _) _
      rw [squareTable,fromTable,if_neg hz]
      dsimp only
      rw [ht]
      by_cases even : e%2 = 0
      · rw [if_pos even, show 2*(e/2)=e by omega]
      · rw [if_neg even]
        have hs : (2*(e/2)).succ = e := by omega
        calc
          _ = qred m (qpow D g (2*(e/2)).succ) := qmul_congr (qred_red _ _) rfl
          _ = _ := by rw [hs]

/-- One powers table serves the full-order test and every prime-divisor test. -/
def plusValidTable (n D : Nat) (g : Coords) (fs : List (Nat × Nat)) : Bool :=
  let t := squareTable n D ((n+1).log2+1) g
  1 < n && factorProduct fs == n+1 &&
    fromTable n D t (n+1) == (1,0) &&
    fs.all fun f => separated n (fromTable n D t ((n+1)/f.1))

theorem plusValidTable_eq (n D : Nat) (g : Coords) (fs : List (Nat × Nat)) :
    plusValidTable n D g fs = plusValid n D g fs := by
  have val (e : Nat) (le : e ≤ n+1) :
      fromTable n D (squareTable n D ((n+1).log2+1) g) e = quadPow n D g e := by
    rw [fromTable_correct _ _ _ _ _ (Nat.lt_of_le_of_lt le Nat.lt_log2_self),quadPow_correct]
  simp only [plusValidTable,plusValid,val _ (Nat.le_refl _),val _ (Nat.div_le_self _ _)]

end PartitionPrimeCertificate
