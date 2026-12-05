import FleetHelpers.FiveCoverPivot
import FleetHelpers.FiveCoverSearchPrune

/-! W67 disjoint five-clique continuation: terminal one-spoke obstructions
above four explicitly listed eleven-point parents. The first-stage catalogue
and transport from registered hypergraphs are separate obligations. -/
namespace FleetHelpers.FiveCoverTwoExtension

open FleetHelpers.SixVertex (subsetsOfSize)
open FleetHelpers.FiveCoverPivot (pairCode)
open FleetHelpers.FiveCoverSearchPrune (search search_complete)

def oldTriples : List (List Nat) :=
  [[0,1,9],[0,3,5],[2,3,9],[1,3,4],[6,7,9],[1,5,9],[0,4,6],
   [4,8,9],[0,3,7],[1,2,6],[2,4,7],[4,5,6],[0,5,9],[0,5,7],
   [3,5,7],[0,1,5],[1,7,8],[3,6,8],[2,5,8],[0,2,8]]

def firstLinks : List (List (List Nat)) :=
  [[[0,2],[1,7],[2,5],[3,6],[3,8],[4,8],[4,9],[6,8],[8,9]],
   [[0,8],[1,2],[1,6],[2,4],[2,6],[2,7],[3,9],[4,7],[5,8]],
   [[0,4],[1,2],[1,6],[2,6],[3,6],[3,8],[4,5],[6,8],[7,9]],
   [[0,6],[1,3],[2,4],[2,7],[4,7],[4,8],[4,9],[5,6],[8,9]]]

def parent (i : Fin 4) : List (List Nat) :=
  oldTriples ++ (firstLinks[i.val]?.getD []).map (fun e => e ++ [10])

def capRows (i : Fin 4) : List (List Nat) :=
  ((subsetsOfSize (List.range 11) 4).filter fun q =>
    !( (parent i).any fun e => e.all fun v => q.contains v)).map fun q =>
      (subsetsOfSize q 2).map pairCode

def ordinaryCodes : List Nat :=
  (subsetsOfSize (List.range 10) 2).map pairCode

def spokeCode (v : Fin 10) : Nat := pairCode [v.val,10]

def residualRows (i : Fin 4) (v : Fin 10) : List (List Nat) :=
  ((capRows i).filter fun r => !r.contains (spokeCode v)).map fun r =>
    r.filter fun x => ordinaryCodes.contains x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_terminal_cases :
    ∀ i : Fin 4, ∀ v : Fin 10, search 9 (residualRows i v) = false := by
  decide +kernel

/-- Even without any degree ceiling on the ordinary pairs, the remaining
nine pairs cannot cover every cap after choosing one pair incident to 10. -/
theorem no_one_spoke_completion (i : Fin 4) (v : Fin 10) (L : Finset Nat)
    (hc : L.card ≤ 10) (hs : spokeCode v ∈ L)
    (ordinary : ∀ x ∈ L.erase (spokeCode v), x ∈ ordinaryCodes)
    (hits : ∀ r ∈ capRows i, ∃ x ∈ L, x ∈ r) : False := by
  have hc' : (L.erase (spokeCode v)).card ≤ 9 := by
    rw [Finset.card_erase_of_mem hs]
    omega
  have hh : ∀ q ∈ residualRows i v, ∃ x ∈ L.erase (spokeCode v), x ∈ q := by
    intro q hq
    unfold residualRows at hq
    obtain ⟨r,hr,hrow⟩ := List.mem_map.mp hq
    obtain ⟨hr',hn⟩ := List.mem_filter.mp hr
    obtain ⟨x,hx,hxr⟩ := hits r hr'
    have hne : x ≠ spokeCode v := by
      intro he
      subst x
      simp [hxr] at hn
    have hx' : x ∈ L.erase (spokeCode v) := Finset.mem_erase.mpr ⟨hne,hx⟩
    refine ⟨x,hx',?_⟩
    rw [← hrow]
    exact List.mem_filter.mpr ⟨hxr,by simpa using ordinary x hx'⟩
  have ht := search_complete 9 _ _ hc' hh
  rw [all_terminal_cases i v] at ht
  contradiction

end FleetHelpers.FiveCoverTwoExtension
