import CommonSites
import PrefixMatrix

namespace Erdos142Interval90.CrossingMatrix
open FourTermInterval FourTermInterval.Extrema FourTermInterval.AvailabilityCatalogue

/-- An actual completion of a node in the descending physical search. -/
def Realized (e : Encoding) (n prior banned demand candidates : Nat) : Prop :=
  ∃ (s : Nat → Bool) (i : Nat), Free s 90 ∧
    (∀ j < 45, (e.column j).testBit i = s (45+j)) ∧
    (∀ j, prior.testBit j = true → s j = true) ∧
    (∀ j, banned.testBit j = true → s j = false) ∧
    demand ≤ count s 0 n ∧ candidates.testBit i = true

theorem no_candidates (e : Encoding) (n p b k : Nat) : ¬ Realized e n p b k 0 := by
  rintro ⟨_, i, _, _, _, _, _, hit⟩
  simp at hit

theorem no_room {e : Encoding} {n p b k c : Nat} (inside : n ≤ 45)
    (score : Nat → Nat → Nat → Nat) (valid : ValidScore 45 score) (small : score 0 n b < k) :
    ¬ Realized e n p b k c := by
  rintro ⟨s, _, free, _, _, off, enough, _⟩
  have front : Free s 45 := fun a d hp hi => free a d hp (by omega)
  have upper := valid s front 0 n b (by omega) off
  omega

theorem no_strength {e : Encoding} {n p b k c b' : Nat}
    (contained : b' &&& strengthen e p b c = b') (closed : ¬ Realized e n p b' k c) :
    ¬ Realized e n p b k c := by
  rintro ⟨s,i,free,cols,on,off,enough,live⟩
  apply closed
  refine ⟨s,i,free,cols,on,?_,enough,live⟩
  intro j hit
  have h := congrArg (fun v : Nat => v.testBit j) contained
  simp only [Nat.testBit_and,hit,Bool.true_and] at h
  exact strengthen_sound free live cols on off j h

theorem no_previous {e : Encoding} {n p b k c : Nat} (inside : n ≤ 45)
    (score : Nat → Nat → Nat → Nat) (valid : ValidScore 45 score)
    (internal : Nat → List (ForwardCapped.Rule 45)) (rows : Nat → List (Cut e))
    (closed : possible score internal e rows n p b k c = false) :
    ¬ Realized e n p b k c := by
  rintro ⟨s,i,free,cols,on,off,enough,live⟩
  have openNode := possible_of_selection free score valid internal e rows i cols n p b k c inside on off enough live
  exact Bool.noConfusion (closed.symm.trans openNode)

theorem no_fork {e : Encoding} (internal : Nat → List (ForwardCapped.Rule 45))
    (rows : Nat → List (Cut e)) {n p b k c : Nat}
    (skipBranch : ¬ Realized e n p b (k+1) c)
    (takeBranch : ¬ Realized e n (p ||| 2^n)
      (ForwardCapped.propagate (p ||| 2^n) (internal n) b) k (cuts (p ||| 2^n) c (rows n))) :
    ¬ Realized e (n+1) p b (k+1) c := by
  rintro ⟨s,i,free,cols,on,off,enough,live⟩
  have size : count s 0 (n+1) = count s 0 n + (if s n then 1 else 0) := by
    simpa [count] using count_append s 0 n 1
  cases actual : s n with
  | false =>
    simp [actual] at size
    exact skipBranch ⟨s,i,free,cols,on,off,by omega,live⟩
  | true =>
    have front : Free s 45 := fun a d hp hi => free a d hp (by omega)
    have picked (j : Nat) (hit : (p ||| 2^n).testBit j = true) : s j = true := by
      rw [Nat.testBit_or,Bool.or_eq_true] at hit
      rcases hit with old | new
      · exact on j old
      · simp only [Nat.testBit_two_pow,decide_eq_true_eq] at new
        simpa only [show j=n by omega] using actual
    simp [actual] at size
    exact takeBranch ⟨s,i,free,cols,picked,ForwardCapped.propagate_sound front picked (internal n) b off,
      by omega,cuts_preserve free cols (fun j _ h => picked j h) (rows n) c live⟩

theorem no_skip {e : Encoding} {n p b k c : Nat} (forced : b.testBit n = true)
    (skipBranch : ¬ Realized e n p b k c) : ¬ Realized e (n+1) p b k c := by
  rintro ⟨s,i,free,cols,on,off,enough,live⟩
  have size : count s 0 (n+1) = count s 0 n + (if s n then 1 else 0) := by
    simpa [count] using count_append s 0 n 1
  simp [off n forced] at size
  exact skipBranch ⟨s,i,free,cols,on,off,by omega,live⟩

theorem false_of_negative_root {e : Encoding} {k : Nat}
    (closed : ¬ Realized e 45 0 0 k e.domain)
    {s : Nat → Bool} (free : Free s 90) (rep : Represents e.domain e.column s) : count s 0 45 < k := by
  apply Nat.lt_of_not_ge
  intro enough
  obtain ⟨i,live,cols⟩ := rep
  exact closed ⟨s,i,free,cols,by simp,by simp,enough,live⟩

end Erdos142Interval90.CrossingMatrix
