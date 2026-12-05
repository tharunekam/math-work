import VerifiedSegment

namespace W39Segment

/-- A concrete affine segment with checked unit inverses and no unused trailer. -/
def Valid (n a b w : Nat) (Q : Hex.ECPP.Point) (k : Nat)
    (R S : Hex.ECPP.Point) : Prop :=
  ∃ ws : List Nat, Hex.ECPP.replayBits n a b w Q k R ws = some (S, [])

/-- The numerical endpoint of a valid segment represents its exact scalar
    prefix after reduction modulo every prime divisor of the candidate. -/
theorem advance {p n a b w k startScalar endScalar : Nat} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) {Q R S : Hex.ECPP.Point}
    {V : (Hex.ECPP.shortCurve p a b).toAffine.Point}
    (hq : Q.Rep p a b V) (hr : R.Rep p a b (startScalar • V))
    (hv : Valid n a b w Q k R S)
    (he : 2 ^ k * startScalar + w % 2 ^ k = endScalar) :
    S.Rep p a b (endScalar • V) := by
  obtain ⟨ws, hrun⟩ := hv
  have hi := Hex.ECPP.replayBits_rep hp hn Q V hq k (startScalar • V) hr hrun
  rw [← he, add_nsmul, Nat.mul_comm (2 ^ k) startScalar, mul_nsmul]
  exact hi

end W39Segment
