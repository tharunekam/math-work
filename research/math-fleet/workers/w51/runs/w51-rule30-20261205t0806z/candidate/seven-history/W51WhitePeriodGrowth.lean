import W51SparseWhiteArrival

/-! The backward white-phase scan follows the sponsor's
Rule30SparseWhitePeriods. The 169/20 black-wall arrival law gives
an exponential period bound whose base is 209/80. -/
namespace W51.WhitePeriodGrowth
open W51.SevenHistory W51.SparseWhiteExtremal W51.SparseWhiteBounds

theorem affine_step (law : W51.RefinedPairTransfer.FiniteLaw) (i : Nat) :
    80*(129*whiteSpan (i+1)+1004)≤209*(129*whiteSpan i+1004) := by
  have bound := span_step law i (whiteSpan i) (Nat.le_refl _)
  omega

theorem envelope_extremizer (n : Nat) :
    (80*n+4)+(129*((80*n+4)/4+1)+122)/20=209*n+23 := by omega

theorem envelope_offset_minimal (c : Nat)
    (bound : ∀ h : Nat, 80*(h+(129*(h/4+1)+122)/20)≤209*h+c) : 1004≤c := by
  have atFour := bound 4
  omega

theorem iterate (law : W51.RefinedPairTransfer.FiniteLaw) (i k : Nat) :
    80^k*(129*whiteSpan (i+k)+1004)≤209^k*(129*whiteSpan i+1004) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      80^(k+1)*(129*whiteSpan (i+(k+1))+1004)
          = 80^k*(80*(129*whiteSpan (i+k+1)+1004)) := by
            rw [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ 80^k*(209*(129*whiteSpan (i+k)+1004)) :=
            Nat.mul_le_mul_left _ (affine_step law (i+k))
      _ = 209*(80^k*(129*whiteSpan (i+k)+1004)) := by ac_rfl
      _ ≤ 209*(209^k*(129*whiteSpan i+1004)) := Nat.mul_le_mul_left _ ih
      _ = 209^(k+1)*(129*whiteSpan i+1004) := by rw [Nat.pow_succ]; ac_rfl

theorem period (law : W51.RefinedPairTransfer.FiniteLaw)
    (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0)) (update : Evolves s)
    (T P : Nat) (pos : 0<P) (clock : ∀ t, T≤t → s (t+P) 0=s t 0)
    (k : Nat) (white : count (fun t => s t 0) T P=k) :
    80^k*(129*P+1004)≤209^k*1004 := by
  have size := period_le_white_span s start update T P pos clock
  rw [white] at size
  have bound := iterate law 0 k
  simp only [Nat.zero_add] at bound
  change 80^k*(129*whiteSpan k+1004)≤209^k*1004 at bound
  exact (Nat.mul_le_mul_left (80^k) (show 129*P+1004≤129*whiteSpan k+1004 by omega)).trans bound

theorem from_two (law : W51.RefinedPairTransfer.FiniteLaw)
    (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0)) (update : Evolves s)
    (T P : Nat) (pos : 0<P) (clock : ∀ t, T≤t → s (t+P) 0=s t 0)
    (k : Nat) (white : count (fun t => s t 0) T P=2+k) :
    80^k*(129*P+1004)≤209^k*5132 := by
  have size := period_le_white_span s start update T P pos clock
  rw [white] at size
  have bound := iterate law 2 k
  rw [first_two.2] at bound
  exact (Nat.mul_le_mul_left (80^k)
    (show 129*P+1004≤129*whiteSpan (2+k)+1004 by omega)).trans bound

#print axioms affine_step
#print axioms envelope_extremizer
#print axioms envelope_offset_minimal
#print axioms iterate
#print axioms period
#print axioms from_two
end W51.WhitePeriodGrowth
