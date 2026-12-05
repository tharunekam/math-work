import FleetHelpers.SixVertex
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! W67 disjoint K5^3 continuation. A general bounded transversal search
with a proof of completeness, applied to the affine nine-point parent.
This is one certificate toward registration of the exact ten-point result. -/
namespace FleetHelpers.FiveCoverPivot

/-- Branch on a member of the first unmet constraint and remove every
constraint satisfied by it. Recursion is on the remaining budget. -/
def hitSearch : Nat → List (List Nat) → Bool
  | 0, rs => rs.isEmpty
  | _+1, [] => true
  | b+1, r::rs => r.any fun x =>
      hitSearch b (rs.filter fun q => !q.contains x)

theorem hitSearch_complete (b : Nat) (rows : List (List Nat)) (S : Finset Nat)
    (hc : S.card ≤ b) (hh : ∀ r ∈ rows, ∃ x ∈ S, x ∈ r) :
    hitSearch b rows = true := by
  induction b generalizing rows S with
  | zero =>
    cases rows with
    | nil => rfl
    | cons r rs =>
      obtain ⟨x, hx, _⟩ := hh r (by simp)
      have hp : 0 < S.card := Finset.card_pos.mpr ⟨x,hx⟩
      omega
  | succ b ih =>
    cases rows with
    | nil => rfl
    | cons r rs =>
      obtain ⟨x,hx,hxr⟩ := hh r (by simp)
      have hc' : (S.erase x).card ≤ b := by
        rw [Finset.card_erase_of_mem hx]
        omega
      change (r.any fun x => hitSearch b (rs.filter fun q => !q.contains x)) = true
      apply List.any_eq_true.mpr
      refine ⟨x,hxr,ih _ _ hc' ?_⟩
      intro q hq
      obtain ⟨hqrs,hnot⟩ := List.mem_filter.mp hq
      obtain ⟨y,hy,hyq⟩ := hh q (by simp [hqrs])
      have hne : y ≠ x := by
        intro h
        subst y
        simp [hyq] at hnot
      exact ⟨y,Finset.mem_erase.mpr ⟨hne,hy⟩,hyq⟩

open FleetHelpers.SixVertex (subsetsOfSize)

def affineTriples : List (List Nat) :=
  [[0,1,2],[0,3,6],[0,4,8],[0,5,7],[1,3,8],[1,4,7],
   [1,5,6],[2,3,7],[2,4,6],[2,5,8],[3,4,5],[6,7,8]]

def affineCaps : List (List Nat) :=
  (subsetsOfSize (List.range 9) 4).filter fun q =>
    !(affineTriples.any fun e => e.all fun v => q.contains v)

def pairCode (e : List Nat) : Nat :=
  e.foldl (fun m x => m ||| (1 <<< x)) 0

def affineRows : List (List Nat) :=
  affineCaps.map fun q => (subsetsOfSize q 2).map pairCode

theorem affine_cap_count : affineRows.length = 54 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem affine_no_seven : hitSearch 7 affineRows = false := by decide +kernel

/-- At least eight distinct pair codes are needed to hit every affine cap.
No claim that every possible nine-point parent has this labelling is made
in this file; the full classification and registration are separate. -/
theorem affine_link_needs_eight (L : Finset Nat)
    (h : ∀ row ∈ affineRows, ∃ x ∈ L, x ∈ row) : 8 ≤ L.card := by
  by_contra hn
  have h7 : L.card ≤ 7 := by omega
  have htrue := hitSearch_complete 7 affineRows L h7 h
  rw [affine_no_seven] at htrue
  contradiction

end FleetHelpers.FiveCoverPivot
