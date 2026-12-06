import CrossingEncoding
import AvailabilityCatalogue

namespace Erdos142Interval90.CrossingMatrix
open FourTermInterval FourTermInterval.Extrema FourTermInterval.AvailabilityCatalogue

/-- Once the last three points of an internal progression have been chosen,
its first point is unavailable in the descending physical search. -/
def backwards (width a d : Nat) (positive : 0 < d) (room : a+3*d < width) :
    ForwardCapped.Rule width where
  required := 2^(a+d) ||| 2^(a+2*d) ||| 2^(a+3*d)
  excluded := 2^a
  sound := by
    intro s free selected point hit
    have same : point = a := by
      simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hit
      omega
    subst point
    apply Bool.eq_false_iff.mpr
    intro first
    apply free a d positive room first
    · apply selected (a+d)
      simp [Nat.testBit_or,Nat.testBit_two_pow]
    · apply selected (a+2*d)
      simp [Nat.testBit_or,Nat.testBit_two_pow]
    · apply selected (a+3*d)
      simp [Nat.testBit_or,Nat.testBit_two_pow]

/-- A row with precomputed physical left mask and precomputed right-hand
column intersection. Each concrete row must still certify its implication. -/
structure Cut (e : Encoding) where
  required : Nat
  blocked : Nat
  valid : ∀ (s : Nat → Bool), Free s 90 → ∀ i,
    (∀ j < 45, (e.column j).testBit i = s (45+j)) →
    (∀ j < 45, required.testBit j = true → s j = true) → blocked.testBit i = false

def Row.cut (r : Row) (e : Encoding) (required blocked : Nat)
    (covers : r.points.all (leftAt required) = true) (joined : r.rightBits e.domain e.column = blocked) :
    Cut e where
  required := required
  blocked := blocked
  valid := by
    intro s free i original retained
    apply Bool.eq_false_iff.mpr
    intro hit
    have kept := r.preserves (domain := e.domain) free original retained hit
    simp [Row.reduce, covers, joined] at kept

def Cut.run {e : Encoding} (c : Cut e) (left candidates : Nat) :=
  if left &&& c.required = c.required then candidates ^^^ (candidates &&& c.blocked) else candidates

theorem Cut.preserves {e : Encoding} (c : Cut e) {s : Nat → Bool} (free : Free s 90)
    {i left candidates : Nat} (original : ∀ j < 45, (e.column j).testBit i = s (45+j))
    (retained : ∀ j < 45, left.testBit j = true → s j = true) (live : candidates.testBit i = true) :
    (c.run left candidates).testBit i = true := by
  by_cases sub : left &&& c.required = c.required
  · have hit (j : Nat) (inside : j < 45) (needed : c.required.testBit j = true) : s j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) sub
      simp only [Nat.testBit_and,needed,Bool.and_true] at eq
      exact retained j inside eq
    have clear := c.valid s free i original hit
    simp [Cut.run,sub,Nat.testBit_xor,Nat.testBit_and,live,clear]
  · simpa only [Cut.run,if_neg sub] using live

def cuts {e : Encoding} (left : Nat) : Nat → List (Cut e) → Nat
  | candidates, [] => candidates
  | candidates, c::cs => cuts left (c.run left candidates) cs

theorem cuts_preserve {e : Encoding} {s : Nat → Bool} (free : Free s 90) {i left : Nat}
    (original : ∀ j < 45, (e.column j).testBit i = s (45+j))
    (retained : ∀ j < 45, left.testBit j = true → s j = true)
    (rows : List (Cut e)) (candidates : Nat) (live : candidates.testBit i = true) :
    (cuts left candidates rows).testBit i = true := by
  induction rows generalizing candidates with
  | nil => exact live
  | cons c cs ih => exact ih _ (c.preserves free original retained live)

def availableCount (j n banned : Nat) := count (available 45 banned).testBit j n

theorem availableCount_valid : ValidScore 45 availableCount := by
  intro s _ j n banned room off
  exact MaskCapacity.count_le_on j n (fun i _ hi on => permitted (by omega) off on)

/-- Search the still-unresolved initial segment from right to left. Internal
rows remove impossible physical sites. Crossing rows remove incompatible
indices from the original right-hand population census. -/
def possible {width : Nat} (score : Nat → Nat → Nat → Nat) (internal : Nat → List (ForwardCapped.Rule width))
    (e : Encoding) (rows : Nat → List (Cut e)) : Nat → Nat → Nat → Nat → Nat → Bool
  | _, _, _, 0, candidates => decide (candidates ≠ 0)
  | 0, _, _, _+1, _ => false
  | n+1, prior, banned, need+1, candidates =>
    decide (candidates ≠ 0 ∧ need+1 ≤ score 0 (n+1) banned) &&
      (possible score internal e rows n prior banned (need+1) candidates ||
        (!banned.testBit n &&
          let next := prior ||| 2^n
          possible score internal e rows n next (ForwardCapped.propagate next (internal n) banned) need
            (cuts next candidates (rows n))))

theorem no_split {width : Nat} {score : Nat → Nat → Nat → Nat} {internal : Nat → List (ForwardCapped.Rule width)}
    {e : Encoding} {rows : Nat → List (Cut e)} {n prior banned k candidates : Nat}
    (off : possible score internal e rows n prior banned (k+1) candidates = false)
    (on : possible score internal e rows n (prior ||| 2^n)
      (ForwardCapped.propagate (prior ||| 2^n) (internal n) banned) k
      (cuts (prior ||| 2^n) candidates (rows n)) = false) :
    possible score internal e rows (n+1) prior banned (k+1) candidates = false := by
  simp only [possible,off,on,Bool.and_false,Bool.or_false]

theorem no_blocked {width : Nat} {score : Nat → Nat → Nat → Nat} {internal : Nat → List (ForwardCapped.Rule width)}
    {e : Encoding} {rows : Nat → List (Cut e)} {n prior banned k candidates : Nat}
    (blocked : banned.testBit n = true)
    (off : possible score internal e rows n prior banned (k+1) candidates = false) :
    possible score internal e rows (n+1) prior banned (k+1) candidates = false := by
  simp [possible,off,blocked]

theorem right_population (s : Nat → Bool) : count s 45 45 = count (mask s 45 45).testBit 0 45 := by
  calc
    count s 45 45 = count (fun i => s (45+i)) 0 45 := by simp only [count_translate,Nat.add_zero]
    _ = count (mask s 45 45).testBit 0 45 := by
      apply GroupedMask.count_agree
      intro i _ hi
      exact (mask_testBit s 45 45 i (by omega)).symm

theorem possible_of_selection_in {width : Nat} {s : Nat → Bool} (free : Free s 90)
    (ruleDomain : Free s width)
    (score : Nat → Nat → Nat → Nat) (valid : ValidScore 45 score)
    (internal : Nat → List (ForwardCapped.Rule width)) (e : Encoding) (rows : Nat → List (Cut e))
    (index : Nat) (original : ∀ j < 45, (e.column j).testBit index = s (45+j))
    (n prior banned need candidates : Nat) (inside : n ≤ 45)
    (retained : ∀ i, prior.testBit i = true → s i = true)
    (empty : ∀ i, banned.testBit i = true → s i = false)
    (enough : need ≤ count s 0 n) (live : candidates.testBit index = true) :
    possible score internal e rows n prior banned need candidates = true := by
  have front : Free s 45 := by
    intro a d pos room p0 p1 p2 p3
    exact free a d pos (by omega) p0 p1 p2 p3
  induction n generalizing prior banned need candidates with
  | zero =>
    have eq : need = 0 := Nat.eq_zero_of_le_zero (by simpa only [count] using enough)
    subst need
    apply decide_eq_true
    intro zero
    rw [zero,Nat.zero_testBit] at live
    contradiction
  | succ n ih =>
    have nonempty : candidates ≠ 0 := by
      intro zero
      rw [zero,Nat.zero_testBit] at live
      contradiction
    cases need with
    | zero => exact decide_eq_true nonempty
    | succ k =>
      have room : k+1 ≤ score 0 (n+1) banned :=
        Nat.le_trans enough (valid s front 0 (n+1) banned (by omega) empty)
      simp only [possible,decide_eq_true (And.intro nonempty room),Bool.true_and,Bool.or_eq_true,Bool.and_eq_true]
      have split : count s 0 (n+1) = count s 0 n + (if s n then 1 else 0) := by
        simpa [count] using count_append s 0 n 1
      cases chosen : s n with
      | false =>
        left
        apply ih prior banned (k+1) candidates (by omega) retained empty _ live
        simp [chosen] at split
        omega
      | true =>
        right
        have allowed : banned.testBit n = false := by
          apply Bool.eq_false_iff.mpr
          intro hit
          exact Bool.noConfusion (chosen.symm.trans (empty n hit))
        refine ⟨by simp [allowed], ?_⟩
        have next (i : Nat) (hit : (prior ||| 2^n).testBit i = true) : s i = true := by
          rw [Nat.testBit_or,Bool.or_eq_true] at hit
          rcases hit with old | new
          · exact retained i old
          · simp only [Nat.testBit_two_pow,decide_eq_true_eq] at new
            have same : i = n := by omega
            simpa only [same] using chosen
        apply ih _ _ k _ (by omega) next (ForwardCapped.propagate_sound ruleDomain next (internal n) banned empty) _
          (cuts_preserve free original (fun i _ on => next i on) (rows n) candidates live)
        simp only [chosen,if_true] at split
        omega

theorem possible_of_selection {s : Nat → Bool} (free : Free s 90)
    (score : Nat → Nat → Nat → Nat) (valid : ValidScore 45 score)
    (internal : Nat → List (ForwardCapped.Rule 45)) (e : Encoding) (rows : Nat → List (Cut e))
    (index : Nat) (original : ∀ j < 45, (e.column j).testBit index = s (45+j))
    (n prior banned need candidates : Nat) (inside : n ≤ 45)
    (retained : ∀ i, prior.testBit i = true → s i = true)
    (empty : ∀ i, banned.testBit i = true → s i = false)
    (enough : need ≤ count s 0 n) (live : candidates.testBit index = true) :
    possible score internal e rows n prior banned need candidates = true := by
  have front : Free s 45 := by
    intro a d pos room p0 p1 p2 p3
    exact free a d pos (by omega) p0 p1 p2 p3
  exact possible_of_selection_in free front score valid internal e rows index original
    n prior banned need candidates inside retained empty enough live

/-- One negative ground check is a bound on every left-hand selection paired
with any represented right-hand word. The left half is universally quantified. -/
theorem upper_of_matrix {s : Nat → Bool} (free : Free s 90)
    (score : Nat → Nat → Nat → Nat) (valid : ValidScore 45 score)
    (internal : Nat → List (ForwardCapped.Rule 45)) (e : Encoding) (rows : Nat → List (Cut e))
    (represented : Represents e.domain e.column s) (target : Nat)
    (checked : possible score internal e rows 45 0 0 target e.domain = false) :
    count s 0 45 < target := by
  apply Nat.lt_of_not_ge
  intro enough
  obtain ⟨index,live,cols⟩ := represented
  have found := possible_of_selection free score valid internal e rows index cols 45 0 0 target e.domain
    (by decide) (by simp) (by simp) enough live
  exact Bool.noConfusion (checked.symm.trans found)

end Erdos142Interval90.CrossingMatrix
