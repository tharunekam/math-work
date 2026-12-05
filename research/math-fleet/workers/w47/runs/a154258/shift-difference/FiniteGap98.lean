module

public import NearDifference

public section
namespace A154258.ShiftDifference

private def fibPair : Nat → Nat × Nat
  | 0 => (0,1)
  | n+1 => let p := fibPair n; (p.2,p.1+p.2)

private theorem fibPair_eq (n : Nat) : fibPair n = (Nat.fib n, Nat.fib (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fibPair, ih]
    change (Nat.fib (n+1), Nat.fib n + Nat.fib (n+1)) = (Nat.fib (n+1), Nat.fib (n+2))
    rw [Nat.fib_add_two]

private def fastShift (s t : Nat) : Nat := (fibPair s).1 + (fibPair t).1^2

private theorem fastShift_eq (s t : Nat) : fastShift s t = shift s t := by
  simp [fastShift,shift,fibPair_eq]

private def fastEligible (s t : Nat) : Bool :=
  decide (2≤s ∧ 2≤t ∧ ((fibPair s).1%2=1 ∨ (fibPair t).1%2=1))

private def rectList (K : Nat) : List Nat :=
  (List.range (2*K+1)).flatMap fun s =>
    (List.range (K+1)).filterMap fun t =>
      if fastEligible s t then some (fastShift s t) else none

private theorem shift_mem_rectList {K s t : Nat} (h : InRect K s t) :
    shift s t ∈ rectList K := by
  have hp : 2≤s ∧ 2≤t ∧ ((fibPair s).1%2=1 ∨ (fibPair t).1%2=1) := by
    simpa only [Eligible,fibPair_eq,Prod.fst,Nat.odd_iff] using h.1
  have he : fastEligible s t = true := by simp [fastEligible,hp]
  unfold rectList
  apply List.mem_flatMap.mpr
  refine ⟨s,List.mem_range.mpr (by have hh := h.2.1; omega),?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨t,List.mem_range.mpr (by have hh := h.2.2; omega),?_⟩
  simp [he,fastShift_eq]

private def gapScan (d : Nat) : Bool :=
  (rectList 15).any fun x => (rectList 15).any fun y => decide (x+d=y)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gapScan98 : gapScan 98 = false := by decide

private theorem any_true_of_mem {α : Type} {l : List α} {p : α → Bool} {x : α}
    (hm : x ∈ l) (hp : p x = true) : l.any p = true := by
  induction l with
  | nil => simp at hm
  | cons y ys ih =>
    simp only [List.mem_cons] at hm
    rcases hm with h|h
    · subst y
      simp [List.any,hp]
    · simp [List.any,ih h]

private theorem gapScan_of_eq {d x y : Nat} (hx : x ∈ rectList 15)
    (hy : y ∈ rectList 15) (h : x+d=y) : gapScan d = true := by
  unfold gapScan
  apply any_true_of_mem hx
  apply any_true_of_mem hy
  simp [h]

theorem no_gap98_rectangle (s t b u : Nat) (hs : InRect 15 s t)
    (hb : InRect 15 b u) : ¬ Gap 98 (shift s t) (shift b u) := by
  intro h
  have hx := shift_mem_rectList hs
  have hy := shift_mem_rectList hb
  rcases h with h|h
  · have ht := gapScan_of_eq hx hy h
    simp [gapScan98] at ht
  · have ht := gapScan_of_eq hy hx h
    simp [gapScan98] at ht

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
