import Std

namespace FleetHelpers.SixVertex

/-- Enumerate k-element subsets of a list in their inherited order. -/
def subsetsOfSize : List Nat → Nat → List (List Nat)
  | [], 0 => [[]]
  | [], _+1 => []
  | _ :: _, 0 => [[]]
  | x :: xs, k+1 =>
    ((subsetsOfSize xs k).map (x :: ·)) ++ subsetsOfSize xs (k+1)

def triples : List (List Nat) := subsetsOfSize (List.range 6) 3
def quads : List (List Nat) := subsetsOfSize (List.range 6) 4

/-- Bit i is set when this triple is contained in the i-th four-set. -/
def hitMask (e : List Nat) : Nat :=
  quads.zipIdx.foldl (fun mask item =>
    if e.all (fun v => item.1.contains v) then mask ||| (1 <<< item.2) else mask) 0

def masks : List Nat := [7, 25, 42, 52, 193, 322, 388, 584, 656, 800, 3073, 5122, 6148, 9224, 10256, 12320, 17472, 18560, 20736, 25088]

theorem encoding_correct : triples.map hitMask = masks ∧ quads.length = 15 := by decide

/-- Branch on omission of the first triple, then on taking it if budget permits. -/
def canCover (target : Nat) : List Nat → Nat → Nat → Bool
  | [], _, covered => covered == target
  | v :: vs, budget, covered =>
    (covered == target) || canCover target vs budget covered ||
      match budget with
      | 0 => false
      | b+1 => canCover target vs b (covered ||| v)

/-- Every genuine cover within the budget is detected by the Boolean search. -/
theorem canCover_complete {target : Nat} {chosen available : List Nat}
    (h : chosen.Sublist available) (budget covered : Nat)
    (hlen : chosen.length ≤ budget)
    (hcover : chosen.foldl (· ||| ·) covered = target) :
    canCover target available budget covered = true := by
  induction h generalizing budget covered with
  | slnil => simpa [canCover] using hcover
  | cons v h ih =>
    have htail := ih budget covered hlen hcover
    simp [canCover, htail]
  | cons_cons v h ih =>
    cases budget with
    | zero => simp at hlen
    | succ b =>
      have htail := ih b (covered ||| v) (by simpa using hlen) (by simpa using hcover)
      simp [canCover, htail]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_five_cover : canCover 32767 masks 5 0 = false := by decide

/-- At least six distinct triples are needed to meet every four-set on six vertices.
The all-ones mask has exactly the fifteen four-set positions from encoding_correct. -/
theorem minimum_cover_lower {chosen : List (List Nat)} (h : chosen.Sublist triples)
    (hall : (chosen.map hitMask).foldl (· ||| ·) 0 = 32767) :
    6 ≤ chosen.length := by
  by_cases hshort : chosen.length ≤ 5
  · have hlen : (chosen.map hitMask).length ≤ 5 := by simpa using hshort
    have hsub : (chosen.map hitMask).Sublist masks := by
      rw [← encoding_correct.1]
      exact h.map hitMask
    have hyes := canCover_complete hsub 5 0 hlen hall
    simp [no_five_cover] at hyes
  · omega

def sixWitness : List (List Nat) :=
  [[0,1,2], [0,3,4], [0,4,5], [1,2,4], [1,3,5], [2,3,5]]

theorem six_triples_suffice :
    sixWitness.Sublist triples ∧ sixWitness.length = 6 ∧
      (sixWitness.map hitMask).foldl (· ||| ·) 0 = 32767 := by decide

end FleetHelpers.SixVertex
