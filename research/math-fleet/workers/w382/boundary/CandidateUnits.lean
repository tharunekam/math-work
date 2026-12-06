import RealizedMatrix

namespace Erdos142Interval90.CrossingMatrix
open FourTermInterval FourTermInterval.Extrema

/-- A candidate may fail a different geometric row from its neighbour. If
adjoining one physical site eliminates every live candidate, that site is absent. -/
theorem omitted_by_cuts {e : Encoding} {s : Nat → Bool} (free : Free s 90)
    {i p c j : Nat} (cols : ∀ t < 45, (e.column t).testBit i = s (45+t))
    (picked : ∀ t, p.testBit t = true → s t = true) (live : c.testBit i = true)
    (rows : List (Cut e)) (empty : cuts (p ||| 2^j) c rows = 0) : s j = false := by
  apply Bool.eq_false_iff.mpr
  intro choose
  have included (t : Nat) (_ : t < 45) (hit : (p ||| 2^j).testBit t = true) : s t = true := by
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with old | new
    · exact picked t old
    · simp only [Nat.testBit_two_pow,decide_eq_true_eq] at new
      simpa only [show t=j by omega] using choose
  have survives := cuts_preserve free cols included rows c live
  rw [empty] at survives
  simp at survives

def forbiddenByCuts (e : Encoding) (p c : Nat) (rows : Nat → List (Cut e)) (n : Nat) :=
  mask (fun j => decide (cuts (p ||| 2^j) c (rows j) = 0)) 0 n

theorem forbiddenByCuts_sound {e : Encoding} {s : Nat → Bool} (free : Free s 90)
    {i p c : Nat} (cols : ∀ t < 45, (e.column t).testBit i = s (45+t))
    (picked : ∀ t, p.testBit t = true → s t = true) (live : c.testBit i = true)
    (rows : Nat → List (Cut e)) (n j : Nat) (hit : (forbiddenByCuts e p c rows n).testBit j = true) :
    s j = false := by
  by_cases inside : j < n
  · rw [forbiddenByCuts,mask_testBit _ 0 n j inside,Nat.zero_add] at hit
    exact omitted_by_cuts free cols picked live (rows j) (of_decide_eq_true hit)
  · have high := Nat.ge_two_pow_of_testBit hit
    have grow := Nat.pow_le_pow_right Nat.zero_lt_two (show n ≤ j by omega)
    have limit := mask_bounded (fun a => decide (cuts (p ||| 2^a) c (rows a) = 0)) 0 n
    unfold forbiddenByCuts at high
    omega

end Erdos142Interval90.CrossingMatrix
