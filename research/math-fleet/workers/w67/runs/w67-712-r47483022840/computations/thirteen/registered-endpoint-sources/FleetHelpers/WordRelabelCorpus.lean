import FleetHelpers.WordRelabel

namespace FleetHelpers.WordRelabelCorpus
open FleetHelpers.WordRelabel FleetHelpers.CoreDegreeFrontier

/-- The parent/child identifiers are the original native file indices. -/
structure Entry where
  parentId : Nat
  childId : Nat
  base : Nat
  link : Nat
  target : Nat
  word : Nat

def accepts (n : Nat) (r : Entry) : Bool := check n r.base r.link r.target r.word
def Verified (n : Nat) (rs : List Entry) : Prop := ∀ r ∈ rs, accepts n r = true

theorem verified_of_all {n : Nat} {rs : List Entry} (h : rs.all (accepts n) = true) :
    Verified n rs := List.all_eq_true.mp h

theorem join {n : Nat} {xs ys : List Entry} (hx : Verified n xs) (hy : Verified n ys) :
    Verified n (xs ++ ys) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hx r) (hy r)

theorem relabels {n : Nat} {rs : List Entry} (h : Verified n rs) {r : Entry} (hr : r ∈ rs) :
    (permutation (n+1) r.word).Perm (List.range (n+1)) ∧
    ∀ edge : Nat → Prop,
      (∃ e ∈ extendRows n (active (triples n) r.base) (active (pairs n) r.link),
        ∀ v, edge v ↔ ∃ u ∈ e, digit r.word u = v) ↔
      Realizes (active (triples (n+1)) r.target) edge := reflects _ _ _ _ _ (h r hr)

end FleetHelpers.WordRelabelCorpus
