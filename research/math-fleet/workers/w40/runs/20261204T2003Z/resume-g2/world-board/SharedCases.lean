import SharedGeometry
namespace W40ActualShared
open W40SharedGeometry W40SharedWorlds W40Coloring W40Rules W40Reflection W40PairData W40FullPairs
def tree0 : W40PackedBoard.Tree := (.leaf)
abbrev p0 := cube (left (record 0))
abbrev q0 := cube (right (record 0))
def r0 := region p0 q0 tree0
def tree141 : W40PackedBoard.Tree := (.split 525 (.leaf) (.leaf))
abbrev p141 := cube (left (record 141))
abbrev q141 := cube (right (record 141))
def r141 := region p141 q141 tree141
def tree142 : W40PackedBoard.Tree := (.split 525 (.leaf) (.leaf))
abbrev p142 := cube (left (record 142))
abbrev q142 := cube (right (record 142))
def r142 := region p142 q142 tree142
def tree191 : W40PackedBoard.Tree := (.split 525 (.leaf) (.leaf))
abbrev p191 := cube (left (record 191))
abbrev q191 := cube (right (record 191))
def r191 := region p191 q191 tree191
def rs := [r0,r141,r142,r191]
def ids : List Nat := [7525,14003,14308,14593,15946,17481,17976,18516,18872,18876,18882,22493,24275,24815,25607,25762,26316,26472,26935,33751,33799,33824,35682,35695,35702,35744,35745,35746,35747]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
def closed : PLift (W40SharedWorlds.check rs (ids.map rule) 1040 15 = true) := ⟨by decide +kernel⟩
theorem target0 {h : Coloring} (a : Holds h p0) (b : Holds (mirror h) q0) : Target h := W40SharedGeometry.target (t := tree0) rs ids 1040 15 (List.mem_cons_self ..) closed.down a b
theorem target141 {h : Coloring} (a : Holds h p141) (b : Holds (mirror h) q141) : Target h := W40SharedGeometry.target (t := tree141) rs ids 1040 15 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) closed.down a b
theorem target142 {h : Coloring} (a : Holds h p142) (b : Holds (mirror h) q142) : Target h := W40SharedGeometry.target (t := tree142) rs ids 1040 15 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) closed.down a b
theorem target191 {h : Coloring} (a : Holds h p191) (b : Holds (mirror h) q191) : Target h := W40SharedGeometry.target (t := tree191) rs ids 1040 15 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) closed.down a b
end W40ActualShared
#print axioms W40ActualShared.target0
#print axioms W40ActualShared.target141
#print axioms W40ActualShared.target142
#print axioms W40ActualShared.target191
