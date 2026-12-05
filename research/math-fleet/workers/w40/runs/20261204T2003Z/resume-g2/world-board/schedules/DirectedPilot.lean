import DirectedBlocks
namespace W40DirectedPilot
open W40PackedBoard W40SharedWorlds W40DirectedWorlds W40Coloring W40Reflection W40PairData W40FullPairs W40Joint
def selectPage (wave page : Nat) (selected : List Nat) :=
  (directedBlock wave page).filter fun row => selected.contains row.1
def program := selectPage 0 5 [1336] ++ selectPage 0 20 [5138] ++ selectPage 0 29 [7654] ++ selectPage 0 34 [8774,8775,8776,8777,8778] ++ selectPage 1 3 [1022] ++ selectPage 1 9 [2512,2516] ++ selectPage 1 19 [4893] ++ selectPage 1 20 [5138,5282] ++ selectPage 1 29 [7608,7654,7676] ++ selectPage 1 34 [8754,8767,8774] ++ selectPage 2 3 [1021] ++ selectPage 2 4 [1071] ++ selectPage 2 9 [2522] ++ selectPage 2 19 [5096] ++ selectPage 2 29 [7608,7676] ++ selectPage 2 34 [8754,8767] ++ selectPage 3 4 [1071] ++ selectPage 3 7 [1825] ++ selectPage 3 9 [2352] ++ selectPage 3 14 [3656] ++ selectPage 3 16 [4262] ++ selectPage 3 17 [4482] ++ selectPage 3 18 [4815] ++ selectPage 3 19 [5096] ++ selectPage 4 1 [308,309] ++ selectPage 4 4 [1149] ++ selectPage 4 7 [2041] ++ selectPage 4 9 [2352]
def regions := [0,141,142,191].map W40Joint.regionAt
def start := populate regions 0 ⟨size regions,W40MaskTrie.Trie.empty⟩
def finalBoard := applyRows W40Joint.read (2^(size regions)-1) program start
set_option maxRecDepth 131072 in
set_option maxHeartbeats 200000000 in
def checked : PLift (((conflicts finalBoard 1040) &&& 127) = 127) := ⟨by decide +kernel⟩
theorem impossible {v : Nat → Bool} (modeled : ∀ i,modelsClause v (W40Joint.read i))
    (c : Region) (hc : c ∈ regions) (fit : holds v c) : False := by
  obtain ⟨r,_,hi,legal⟩ := select_world regions hc fit 0
  have clean : Good v r start := populate_good regions v r 0 _ (W40MaskTrie.empty_good v r) legal
  have good : Good v r finalBoard := apply_good W40Joint.read modeled _ program start clean
  have within : (127:Nat).testBit r = true := by
    have n : size regions = 7 := by decide +kernel
    simpa [n] using hi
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
