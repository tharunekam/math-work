prelude
import RingPhysical
import RingAggregate

namespace Rule30RingCount
open Rule30RingOverlap (exceptional)
open Rule30PairSeparation (RuleLaw)

/-- Evolve a complete binary ring, listed westward from its labeled origin. -/
def ringRow (w:List Bool) : Nat→Int→Bool
  | 0,z => letter w ((-z % (w.length:Int)).toNat)
  | t+1,z => ringRow w t (z-1) ^^ (ringRow w t z || ringRow w t (z+1))

private theorem law (w:List Bool) : RuleLaw (ringRow w) := by intro _ _;rfl

def white (k:Nat) (w:List Bool) := ∀t:Nat,t<k→ringRow w t 0=false

private theorem white_label (k:Nat) (q:List Bool) (kp:0<k) : ¬white k (true::q) := by
  intro yes_
  have no:=yes_ 0 kp
  simp [ringRow,letter] at no

private theorem white_letter (m i:Nat) : letter (List.replicate m false) i=false := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem white_vacuum (m k:Nat) : white k (List.replicate m false) := by
  have all_ (t:Nat) (z:Int) : ringRow (List.replicate m false) t z=false := by
    induction t generalizing z with
    | zero => exact white_letter _ _
    | succ t ih => simp [ringRow,ih]
  exact fun t _=>all_ t 0

private theorem append_letter (w q:List Bool) (i:Nat) :
    letter (w++q) i=if i<w.length then letter w i else letter q (i-w.length) := by
  induction w generalizing i with
  | nil => simp
  | cons b w ih =>
    cases i with
    | zero => simp [letter]
    | succ i => simpa [letter] using ih i

private theorem tail_single (m i:Nat) : letter (true::List.replicate m false) i=decide (i=0) := by
  cases i with
  | zero => rfl
  | succ i => simp [letter,white_letter]

private theorem encode_raw (n d:Nat) (w:List Bool) (_dp:0<d) (dn:d<n)
    (len:w.length=n-d-1) (i:Nat) : letter (encode d w) i=raw n d w i := by
  cases i with
  | zero => simp [encode,raw,letter]
  | succ i =>
    change letter (w++true::List.replicate (d-1) false) i=_
    rw [append_letter,tail_single]
    by_cases small:i<w.length
    · simp [raw,small,show i+1<n-d by omega]
    · simp [raw,small,show ¬i+1<n-d by omega]
      congr 1
      omega

theorem white_encode (n k d:Nat) (w:List Bool) (kp:0<k) (kn:k≤n)
    (dp:0<d) (dn:d<n) (width:w.length=n-d-1) :
    white k (encode d w) ↔ accepts n k d w := by
  have len:(encode d w).length=n := by simp [encode,width];omega
  have start (z:Int) : ringRow (encode d w) 0 z=cyclic n d w z := by
    simp only [ringRow,len,cyclic]
    exact encode_raw n d w dp dn width _
  simpa [white] using actual (ringRow (encode d w)) (law _) 0 n k d w kp kn dp dn width start

/-- Exact number of all 2^n labeled length-n initial conditions whose
origin is white at each of times 0,…,k−1 in its genuine cyclic orbit. -/
theorem trajectory_white_count (n k:Nat) (kp:0<k) (kn:k≤n) :
    countWords n (fun w=>indicator (white k w)) =
      2^(n-k)+indicator (exceptional n<k) := by
  exact count_by_fibers n k kp kn (white k) (fun w=>white_label k w kp)
    (fun m=>white_vacuum (m+1) k)
    (fun d w dp dn len=>white_encode n k d w kp kn dp dn len)

end Rule30RingCount
#print axioms Rule30RingCount.white_encode
#print axioms Rule30RingCount.trajectory_white_count
