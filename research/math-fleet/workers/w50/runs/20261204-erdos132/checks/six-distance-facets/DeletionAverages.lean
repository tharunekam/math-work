import Init

/-! Finite arithmetic for orders thirteen and fourteen. Inputs are the sorted
unordered-pair multiplicity spectra of the 12- and 13-point models with
at most six distances, padded with zero for a missing palette entry.

Deleting each vertex once retains every edge in exactly n-2 deletions. Thus a
colour of global size h must have deletions on both sides of the average
(n-2)h/n. This check only needs those two inequalities for each tracked colour. -/

namespace Erdos132.SixColourFacets

def spectra12 : List (List Nat) := [
  [0, 3, 12, 12, 15, 24],
  [1, 3, 12, 12, 15, 23],
  [11, 11, 11, 11, 11, 11],
  [2, 4, 10, 13, 15, 22],
  [2, 5, 12, 12, 13, 22],
  [3, 3, 12, 12, 15, 21],
  [3, 4, 12, 12, 15, 20],
  [3, 6, 10, 12, 16, 19],
  [3, 6, 12, 12, 15, 18],
  [5, 10, 10, 10, 10, 21],
  [6, 12, 12, 12, 12, 12]
]

def spectra13 : List (List Nat) := [
  [13, 13, 13, 13, 13, 13],
  [3, 6, 12, 15, 18, 24],
  [6, 12, 12, 12, 12, 24]
]

/-- Both sides of a prescribed mean must occur among the permissible counts. -/
def brackets (n total : Nat) (candidates : List Nat) : Bool :=
  candidates.any (fun d => decide (n*d ≤ total)) &&
  candidates.any (fun d => decide (total ≤ n*d))

/-- Remove the distinguished rare colour. Leading zeros account for the
globally absent colours; every other global colour contributes at least 14. -/
def candidates13 (q r : Nat) : List Nat :=
  spectra12.flatMap fun row => row.filter fun d =>
    let other := row.erase d
    decide (d ≤ r) && (other.take (6-q)).all (· == 0) &&
    decide (r + ((other.drop (6-q)).map (Nat.max 14)).sum ≤ 78)

/-- The two tracked colours are the unique rare colour and a largest one.
The four remaining global colours have multiplicity between 15 and m. -/
def candidates14 (r m : Nat) : List (Nat × Nat) :=
  spectra13.flatMap fun row => row.flatMap fun d =>
    let withoutRare := row.erase d
    withoutRare.filterMap fun e =>
      let other := withoutRare.erase e
      if d ≤ r ∧ e ≤ m ∧ other.all (fun x => decide (x ≤ m)) ∧
          r + m + (other.map (Nat.max 15)).sum ≤ 91
      then some (d,e) else none

set_option maxRecDepth 16000
set_option maxHeartbeats 0

/-- At thirteen points the lower-model catalogues have at least five labels.
Under the one-rare assumption the pair budget gives at most six labels. -/
theorem no_thirteen_one_rare_average : ∀ (q : Fin 7) (r : Fin 14),
    5 ≤ q.val → 1 ≤ r.val →
      brackets 13 (11*r.val) (candidates13 q.val r.val) = false := by decide

/-- At fourteen points with at most six distances, every thirteen-point
deletion realizes six. A one-rare configuration would have five common
classes, each of size at least fifteen. -/
theorem no_fourteen_one_rare_averages : ∀ (r : Fin 15) (m : Fin 32),
    1 ≤ r.val → 15 ≤ m.val → r.val + m.val + 60 ≤ 91 →
      let p := candidates14 r.val m.val
      (brackets 14 (12*r.val) (p.map Prod.fst) &&
        brackets 14 (12*m.val) (p.map Prod.snd)) = false := by decide

end Erdos132.SixColourFacets

#print axioms Erdos132.SixColourFacets.no_thirteen_one_rare_average
#print axioms Erdos132.SixColourFacets.no_fourteen_one_rare_averages
