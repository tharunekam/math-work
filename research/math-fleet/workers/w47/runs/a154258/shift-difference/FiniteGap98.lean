module

public import NearDifference
public import GapRectangle98

public section
namespace A154258.ShiftDifference

private theorem pair_eq (n : Nat) : GapRectangle98.pair n = (Nat.fib n,Nat.fib (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [GapRectangle98.pair,ih]
    change (Nat.fib (n+1),Nat.fib n+Nat.fib (n+1)) = (Nat.fib (n+1),Nat.fib (n+2))
    rw [Nat.fib_add_two]

private theorem rect_eligible {s t : Nat} (h : Eligible s t) : GapRectangle98.eligible s t := by
  simpa only [GapRectangle98.eligible,pair_eq,Eligible,Nat.odd_iff] using h

private theorem rect_value (s t : Nat) : GapRectangle98.value s t = shift s t := by
  simp only [GapRectangle98.value,pair_eq,shift]

theorem no_gap98_rectangle (s t b u : Nat) (hs : InRect 15 s t)
    (hb : InRect 15 b u) : ¬ Gap 98 (shift s t) (shift b u) := by
  intro h
  rcases h with h|h
  · apply GapRectangle98.separates hs.2.1 hs.2.2 hb.2.1 hb.2.2
      (rect_eligible hs.1) (rect_eligible hb.1)
    simpa only [rect_value] using h
  · apply GapRectangle98.separates hb.2.1 hb.2.2 hs.2.1 hs.2.2
      (rect_eligible hb.1) (rect_eligible hs.1)
    simpa only [rect_value] using h

/-- No fixed summand (in particular, no prime) can occur in eligible
representations of inputs at distance 98, for any input size. -/
theorem no_shared98 (n p s t b u : Nat) (hs : Eligible s t)
    (hb : Eligible b u) (h1 : p+shift s t=n)
    (h2 : p+shift b u=n+98) : False :=
  no_shared_summand 15 98 98 n p s t b u
    (by decide) (by decide) (by decide) (by decide)
    no_gap98_rectangle hs hb h1 h2

end A154258.ShiftDifference
#print axioms A154258.ShiftDifference.no_gap98_rectangle
#print axioms A154258.ShiftDifference.no_shared98
