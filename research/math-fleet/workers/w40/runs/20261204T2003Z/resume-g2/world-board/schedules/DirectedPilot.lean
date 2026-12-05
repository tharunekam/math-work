import DirectedBlocks
namespace W40DirectedPilot
open W40PackedBoard W40SharedWorlds W40DirectedWorlds W40Coloring W40Reflection W40PairData W40FullPairs W40Joint
def selectPage (wave page : Nat) (selected : List Nat) :=
  (directedBlock wave page).filter fun row => selected.contains row.1
def program : List (Nat×Nat) := [(1336,7),(5138,1),(7654,2),(8774,8),(8775,1),(8776,1),(8777,1),(8778,1),(1022,7),(2512,7),(2516,7),(4893,9),(5138,1),(5282,2),(7608,3),(7654,3),(7676,12),(8754,3),(8767,1),(8774,8),(1021,6),(1071,2),(2522,7),(5096,10),(7608,3),(7676,13),(8754,3),(8767,1),(1071,3),(1825,5),(2352,7),(3656,11),(4262,10),(4482,9),(4815,2),(5096,7),(308,3),(309,2),(1149,3),(2041,3),(2352,3)]
def regions := [0,141,142,191].map W40Joint.regionAt
def start := populate regions 0 ⟨size regions,W40MaskTrie.Trie.empty⟩
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
def initial : {b : Board // start = b} := by
  refine ⟨?value,?eq⟩
  case eq => conv => lhs; reduce
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
def calculated : {b : Board // applyRows W40Joint.read 127 program initial.val = b} := by
  refine ⟨?value,?eq⟩
  case eq => conv => lhs; reduce
def finalBoard := calculated.val
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
def checked : PLift (((conflicts finalBoard 1040) &&& 127) = 127) := ⟨by decide +kernel⟩
theorem impossible {v : Nat → Bool} (modeled : ∀ i,modelsClause v (W40Joint.read i))
    (c : Region) (hc : c ∈ regions) (fit : holds v c) : False := by
  obtain ⟨r,_,hi,legal⟩ := select_world regions hc fit 0
  have clean : Good v r start := populate_good regions v r 0 _ (W40MaskTrie.empty_good v r) legal
  have initialGood : Good v r initial.val := initial.property ▸ clean
  have good : Good v r finalBoard := by
    unfold finalBoard
    rw [←calculated.property]
    exact apply_good W40Joint.read modeled 127 program initial.val initialGood
  have within : (127:Nat).testBit r = true := by
    have n : size regions = 7 := by decide +kernel
    have inside : r < 7 := n ▸ hi
    change ((2^7-1 : Nat)).testBit r = true
    simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using inside
  have atBit := congrArg (fun bits : Nat => bits.testBit r) checked.down
  simp [Nat.testBit_and,conflicts_clear good _,within] at atBit
theorem geometric {i : Nat} (member : i ∈ [0,141,142,191]) (audited : W40Joint.Audited)
    {h : Coloring} (a : Holds h (cube (left (record i)))) (b : Holds (mirror h) (cube (right (record i)))) : Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro no
  apply impossible (tableModels audited pk no (W40Rules.fixedUnits_hold c1 c2 c3 c4)) (W40Joint.regionAt i)
  · exact List.mem_map.mpr ⟨i,member,rfl⟩
  · exact W40SharedGeometry.compatible _ a b
end W40DirectedPilot
#print axioms W40DirectedPilot.geometric
