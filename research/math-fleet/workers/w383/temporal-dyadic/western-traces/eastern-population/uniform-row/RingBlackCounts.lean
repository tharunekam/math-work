prelude
import RingSpectrum
import BlackTemplate

namespace Rule30RingCount

def allBlack (k:Nat) (w:List Bool) := ∀t:Nat,t<k→ringRow w t 0=true

private theorem mp_index (k:Nat) (f:Nat→Bool) (w:List Bool) :
    matchPrefix k f w ↔ ∀i:Nat,i<k→i<w.length→letter w i=f i := by
  induction k generalizing f w with
  | zero => simp [matchPrefix]
  | succ k ih =>
    cases w with
    | nil => simp [matchPrefix]
    | cons b w =>
      rw [matchPrefix,ih]
      constructor
      · rintro ⟨e,rest⟩ i ik iw
        cases i with
        | zero => exact e
        | succ i => exact rest i (by omega) (by simp at iw;omega)
      · intro all_
        refine ⟨all_ 0 (by omega) (by simp),?_⟩
        intro i ik iw
        exact all_ (i+1) (by omega) (by simp;omega)

theorem all_black_fiber (w:List Bool) (k:Nat) (kn:k≤w.length) :
    allBlack k w ↔ matchPrefix k (fun i=>decide (i%2=0)) w := by
  have law:Rule30BlackGap.correct (ringRow w) := fun _ _=>rfl
  have both:=Rule30BlackGap.black_iff_checker (ringRow w) law 0 k
  simp only [Nat.zero_add] at both
  rw [allBlack,both,mp_index]
  have read_ (i:Nat) (hi:i<k) : ringRow w 0 (-(i:Int))=letter w i := by
    simp only [ringRow,Int.neg_neg]
    rw [Int.emod_eq_of_lt (show (0:Int)≤(i:Int) by omega) (show (i:Int)<(w.length:Int) by omega)]
    rfl
  constructor
  · intro pre i hi _
    rw [←read_ i hi];exact pre i hi
  · intro pre i hi
    rw [read_ i hi];exact pre i hi (by omega)

/-- The exact number of full n-bit physical rings with the first k
observations black has no parity correction for k≤n. -/
theorem trajectory_black_count (n k:Nat) (kn:k≤n) :
    countWords n (fun w=>indicator (allBlack k w))=2^(n-k) := by
  have h:=congr_words n (fun w=>indicator (allBlack k w))
    (fun w=>indicator (matchPrefix k (fun i=>decide (i%2=0)) w)) (by
      intro w len
      rw [all_black_fiber w k (by omega)])
  rw [h,free_count]

end Rule30RingCount
#print axioms Rule30RingCount.all_black_fiber
#print axioms Rule30RingCount.trajectory_black_count
