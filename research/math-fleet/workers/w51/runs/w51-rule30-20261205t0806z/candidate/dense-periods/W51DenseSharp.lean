import W51DenseGame

namespace W51.DenseOnline

open W51.DenseGate W51.Word13

/-- The boundary and the phase choice are made first. After seeing them
the predictor may choose either next mode, using its complete history.
The outstanding cost is reduced by this transition's actual charge. -/
def forces : Nat → Nat → Nat → Bool → Nat → Prop
  | 0, _, _, _, k => k=0
  | h+1, i, x, m, k =>
    ∃ w z : Bool, ∀ y : Bool, forces h (nextPhase i w) (step (centerBit i) z x) y (k-cost i x m y)

private theorem zero (h i x : Nat) (m : Bool) : forces h i x m 0 := by
  induction h generalizing i x m with
  | zero => rfl
  | succ h ih => exact ⟨false,false,fun y => by simpa only [Nat.zero_sub] using ih (nextPhase i false) (step (centerBit i) false x) y⟩

private theorem node0 : forces 12 9 0 false 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem node1 : forces 1 14 58 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem node2 : forces 2 13 38 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node1⟩

private theorem node3 : forces 3 12 44 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node2⟩

private theorem node4 : forces 4 12 24 true 1 :=
  ⟨true,false,fun | false => zero _ _ _ false | true => node3⟩

private theorem node5 : forces 5 12 48 true 1 :=
  ⟨true,false,fun | false => zero _ _ _ false | true => node4⟩

private theorem node6 : forces 6 12 32 true 1 :=
  ⟨true,false,fun | false => zero _ _ _ false | true => node5⟩

private theorem node7 : forces 7 12 0 true 1 :=
  ⟨true,true,fun | false => zero _ _ _ false | true => node6⟩

private theorem node8 : forces 8 12 0 true 1 :=
  ⟨true,false,fun | false => zero _ _ _ false | true => node7⟩

private theorem node9 : forces 9 12 0 true 1 :=
  ⟨true,false,fun | false => zero _ _ _ false | true => node8⟩

private theorem node10 : forces 10 11 0 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node9⟩

private theorem node11 : forces 11 10 0 true 1 :=
  ⟨true,false,fun | false => zero _ _ _ false | true => node10⟩

private theorem node12 : forces 12 9 0 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node11⟩

private theorem node13 : forces 13 8 0 false 2 :=
  ⟨false,false,fun | false => node0 | true => node12⟩

private theorem node14 : forces 13 8 0 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node12⟩

private theorem node15 : forces 14 7 0 false 2 :=
  ⟨false,false,fun | false => node13 | true => node14⟩

private theorem node16 : forces 14 7 0 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node14⟩

private theorem node17 : forces 15 6 63 false 2 :=
  ⟨false,false,fun | false => node15 | true => node16⟩

private theorem node18 : forces 15 6 63 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node16⟩

private theorem node19 : forces 16 5 36 false 2 :=
  ⟨false,false,fun | false => node17 | true => node18⟩

private theorem node20 : forces 16 5 36 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node18⟩

private theorem node21 : forces 17 4 29 false 2 :=
  ⟨false,false,fun | false => node19 | true => node20⟩

private theorem node22 : forces 17 4 29 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node20⟩

private theorem node23 : forces 18 3 8 false 2 :=
  ⟨false,false,fun | false => node21 | true => node22⟩

private theorem node24 : forces 18 3 8 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node22⟩

private theorem node25 : forces 19 2 7 false 2 :=
  ⟨false,false,fun | false => node23 | true => node24⟩

private theorem node26 : forces 19 2 7 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node24⟩

private theorem node27 : forces 20 1 60 false 2 :=
  ⟨false,false,fun | false => node25 | true => node26⟩

private theorem node28 : forces 20 1 60 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node26⟩

private theorem node29 : forces 21 0 19 false 2 :=
  ⟨false,false,fun | false => node27 | true => node28⟩

private theorem node30 : forces 21 0 19 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node28⟩

private theorem node31 : forces 22 14 14 false 2 :=
  ⟨false,false,fun | false => node29 | true => node30⟩

private theorem node32 : forces 22 14 14 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem node33 : forces 23 13 25 false 2 :=
  ⟨false,true,fun | false => node31 | true => node32⟩

private theorem node34 : forces 22 14 46 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem node35 : forces 23 13 25 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node34⟩

private theorem node36 : forces 24 10 11 false 2 :=
  ⟨false,false,fun | false => node33 | true => node35⟩

private theorem node37 : forces 13 8 0 false 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem node38 : forces 14 7 0 false 1 :=
  ⟨false,false,fun | false => node37 | true => zero _ _ _ true⟩

private theorem node39 : forces 15 6 63 false 1 :=
  ⟨false,false,fun | false => node38 | true => zero _ _ _ true⟩

private theorem node40 : forces 16 5 36 false 1 :=
  ⟨false,false,fun | false => node39 | true => zero _ _ _ true⟩

private theorem node41 : forces 17 4 29 false 1 :=
  ⟨false,false,fun | false => node40 | true => zero _ _ _ true⟩

private theorem node42 : forces 18 3 8 false 1 :=
  ⟨false,false,fun | false => node41 | true => zero _ _ _ true⟩

private theorem node43 : forces 19 2 7 false 1 :=
  ⟨false,false,fun | false => node42 | true => zero _ _ _ true⟩

private theorem node44 : forces 20 1 60 false 1 :=
  ⟨false,false,fun | false => node43 | true => zero _ _ _ true⟩

private theorem node45 : forces 21 0 19 false 1 :=
  ⟨false,false,fun | false => node44 | true => zero _ _ _ true⟩

private theorem node46 : forces 22 14 14 false 1 :=
  ⟨false,false,fun | false => node45 | true => zero _ _ _ true⟩

private theorem node47 : forces 23 13 25 false 1 :=
  ⟨false,true,fun | false => node46 | true => zero _ _ _ true⟩

private theorem node48 : forces 24 10 11 true 2 :=
  ⟨false,false,fun | false => node47 | true => node35⟩

private theorem node49 : forces 25 9 6 false 3 :=
  ⟨false,false,fun | false => node36 | true => node48⟩

private theorem node50 : forces 22 14 14 true 2 :=
  ⟨false,false,fun | false => node45 | true => node30⟩

private theorem node51 : forces 23 13 25 true 2 :=
  ⟨false,true,fun | false => node46 | true => node50⟩

private theorem node52 : forces 24 10 11 true 3 :=
  ⟨false,false,fun | false => node33 | true => node51⟩

private theorem node53 : forces 25 9 6 true 3 :=
  ⟨false,false,fun | false => node36 | true => node52⟩

private theorem node54 : forces 26 8 28 false 4 :=
  ⟨false,true,fun | false => node49 | true => node53⟩

private theorem node55 : forces 24 10 11 false 1 :=
  ⟨false,false,fun | false => node47 | true => zero _ _ _ true⟩

private theorem node56 : forces 24 10 11 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem node57 : forces 25 9 6 false 2 :=
  ⟨false,false,fun | false => node55 | true => node56⟩

private theorem node58 : forces 26 8 28 true 3 :=
  ⟨false,true,fun | false => node57 | true => node53⟩

private theorem node59 : forces 27 7 8 false 4 :=
  ⟨false,false,fun | false => node54 | true => node58⟩

private theorem node60 : forces 25 9 38 false 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem node61 : forces 24 10 59 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem node62 : forces 25 9 38 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node61⟩

private theorem node63 : forces 26 8 28 false 2 :=
  ⟨false,false,fun | false => node60 | true => node62⟩

private theorem node64 : forces 27 7 8 true 3 :=
  ⟨false,false,fun | false => node63 | true => node58⟩

private theorem node65 : forces 28 6 7 false 4 :=
  ⟨false,false,fun | false => node59 | true => node64⟩

private theorem node66 : forces 26 8 28 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node62⟩

private theorem node67 : forces 27 7 8 false 2 :=
  ⟨false,false,fun | false => node63 | true => node66⟩

private theorem node68 : forces 28 6 7 true 3 :=
  ⟨false,false,fun | false => node67 | true => node64⟩

private theorem node69 : forces 29 5 60 false 4 :=
  ⟨false,false,fun | false => node65 | true => node68⟩

private theorem node70 : forces 27 7 8 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node66⟩

private theorem node71 : forces 28 6 7 false 2 :=
  ⟨false,false,fun | false => node67 | true => node70⟩

private theorem node72 : forces 29 5 60 true 3 :=
  ⟨false,false,fun | false => node71 | true => node68⟩

private theorem node73 : forces 30 4 19 false 4 :=
  ⟨false,false,fun | false => node69 | true => node72⟩

private theorem node74 : forces 25 9 6 true 2 :=
  ⟨false,false,fun | false => node55 | true => node48⟩

private theorem node75 : forces 26 8 28 false 3 :=
  ⟨false,true,fun | false => node57 | true => node74⟩

private theorem node76 : forces 25 9 6 false 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem node77 : forces 26 8 28 true 2 :=
  ⟨false,true,fun | false => node76 | true => node74⟩

private theorem node78 : forces 27 7 8 false 3 :=
  ⟨false,false,fun | false => node75 | true => node77⟩

private theorem node79 : forces 26 8 28 false 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem node80 : forces 27 7 8 true 2 :=
  ⟨false,false,fun | false => node79 | true => node77⟩

private theorem node81 : forces 28 6 7 false 3 :=
  ⟨false,false,fun | false => node78 | true => node80⟩

private theorem node82 : forces 27 7 8 false 1 :=
  ⟨false,false,fun | false => node79 | true => zero _ _ _ true⟩

private theorem node83 : forces 28 6 7 true 2 :=
  ⟨false,false,fun | false => node82 | true => node80⟩

private theorem node84 : forces 29 5 60 false 3 :=
  ⟨false,false,fun | false => node81 | true => node83⟩

private theorem node85 : forces 11 10 38 false 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem node86 : forces 9 14 8 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem node87 : forces 10 13 59 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node86⟩

private theorem node88 : forces 11 10 38 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node87⟩

private theorem node89 : forces 12 9 44 false 2 :=
  ⟨false,false,fun | false => node85 | true => node88⟩

private theorem node90 : forces 1 7 57 false 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem node91 : forces 2 6 16 false 1 :=
  ⟨false,false,fun | false => node90 | true => zero _ _ _ true⟩

private theorem node92 : forces 3 5 55 false 1 :=
  ⟨false,false,fun | false => node91 | true => zero _ _ _ true⟩

private theorem node93 : forces 4 4 20 false 1 :=
  ⟨false,false,fun | false => node92 | true => zero _ _ _ true⟩

private theorem node94 : forces 5 3 13 false 1 :=
  ⟨false,false,fun | false => node93 | true => zero _ _ _ true⟩

private theorem node95 : forces 6 2 56 false 1 :=
  ⟨false,false,fun | false => node94 | true => zero _ _ _ true⟩

private theorem node96 : forces 7 1 39 false 1 :=
  ⟨false,false,fun | false => node95 | true => zero _ _ _ true⟩

private theorem node97 : forces 8 0 28 false 1 :=
  ⟨false,false,fun | false => node96 | true => zero _ _ _ true⟩

private theorem node98 : forces 9 14 8 false 1 :=
  ⟨false,false,fun | false => node97 | true => zero _ _ _ true⟩

private theorem node99 : forces 10 13 59 false 1 :=
  ⟨false,false,fun | false => node98 | true => zero _ _ _ true⟩

private theorem node100 : forces 1 7 57 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem node101 : forces 2 6 16 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node100⟩

private theorem node102 : forces 3 5 55 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node101⟩

private theorem node103 : forces 4 4 20 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node102⟩

private theorem node104 : forces 5 3 13 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node103⟩

private theorem node105 : forces 6 2 56 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node104⟩

private theorem node106 : forces 7 1 39 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node105⟩

private theorem node107 : forces 8 0 28 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => node106⟩

private theorem node108 : forces 9 14 8 true 2 :=
  ⟨false,false,fun | false => node97 | true => node107⟩

private theorem node109 : forces 10 13 59 true 2 :=
  ⟨false,false,fun | false => node98 | true => node108⟩

private theorem node110 : forces 11 10 38 true 2 :=
  ⟨false,false,fun | false => node99 | true => node109⟩

private theorem node111 : forces 12 9 44 true 2 :=
  ⟨false,false,fun | false => node85 | true => node110⟩

private theorem node112 : forces 13 8 24 false 3 :=
  ⟨false,false,fun | false => node89 | true => node111⟩

private theorem node113 : forces 12 9 44 false 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem node114 : forces 13 8 24 true 2 :=
  ⟨false,false,fun | false => node113 | true => node111⟩

private theorem node115 : forces 14 7 16 false 3 :=
  ⟨false,true,fun | false => node112 | true => node114⟩

private theorem node116 : forces 13 8 24 false 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem node117 : forces 14 7 16 true 2 :=
  ⟨false,true,fun | false => node116 | true => node114⟩

private theorem node118 : forces 15 6 15 false 3 :=
  ⟨false,false,fun | false => node115 | true => node117⟩

private theorem node119 : forces 13 8 56 false 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem node120 : forces 14 7 16 false 1 :=
  ⟨false,false,fun | false => node119 | true => zero _ _ _ true⟩

private theorem node121 : forces 15 6 15 true 2 :=
  ⟨false,false,fun | false => node120 | true => node117⟩

private theorem node122 : forces 16 5 4 false 3 :=
  ⟨false,false,fun | false => node118 | true => node121⟩

private theorem node123 : forces 15 6 15 false 1 :=
  ⟨false,false,fun | false => node120 | true => zero _ _ _ true⟩

private theorem node124 : forces 16 5 4 true 2 :=
  ⟨false,false,fun | false => node123 | true => node121⟩

private theorem node125 : forces 17 4 29 false 3 :=
  ⟨false,true,fun | false => node122 | true => node124⟩

private theorem node126 : forces 16 5 4 false 1 :=
  ⟨false,false,fun | false => node123 | true => zero _ _ _ true⟩

private theorem node127 : forces 17 4 29 true 2 :=
  ⟨false,true,fun | false => node126 | true => node124⟩

private theorem node128 : forces 18 3 8 false 3 :=
  ⟨false,false,fun | false => node125 | true => node127⟩

private theorem node129 : forces 18 3 8 true 2 :=
  ⟨false,false,fun | false => node41 | true => node127⟩

private theorem node130 : forces 19 2 7 false 3 :=
  ⟨false,false,fun | false => node128 | true => node129⟩

private theorem node131 : forces 19 2 7 true 2 :=
  ⟨false,false,fun | false => node42 | true => node129⟩

private theorem node132 : forces 20 1 60 false 3 :=
  ⟨false,false,fun | false => node130 | true => node131⟩

private theorem node133 : forces 20 1 60 true 2 :=
  ⟨false,false,fun | false => node43 | true => node131⟩

private theorem node134 : forces 21 0 19 false 3 :=
  ⟨false,false,fun | false => node132 | true => node133⟩

private theorem node135 : forces 21 0 19 true 2 :=
  ⟨false,false,fun | false => node44 | true => node133⟩

private theorem node136 : forces 22 14 14 false 3 :=
  ⟨false,false,fun | false => node134 | true => node135⟩

private theorem node137 : forces 23 13 25 false 3 :=
  ⟨false,true,fun | false => node136 | true => node50⟩

private theorem node138 : forces 24 10 11 false 3 :=
  ⟨false,false,fun | false => node137 | true => node51⟩

private theorem node139 : forces 22 14 14 true 3 :=
  ⟨false,false,fun | false => node29 | true => node135⟩

private theorem node140 : forces 23 13 25 true 3 :=
  ⟨false,true,fun | false => node31 | true => node139⟩

private theorem node141 : forces 24 10 11 true 4 :=
  ⟨false,false,fun | false => node137 | true => node140⟩

private theorem node142 : forces 25 9 6 true 4 :=
  ⟨false,false,fun | false => node138 | true => node141⟩

private theorem node143 : forces 26 8 28 true 4 :=
  ⟨false,true,fun | false => node49 | true => node142⟩

private theorem node144 : forces 27 7 8 true 4 :=
  ⟨false,false,fun | false => node75 | true => node143⟩

private theorem node145 : forces 28 6 7 true 4 :=
  ⟨false,false,fun | false => node78 | true => node144⟩

private theorem node146 : forces 29 5 60 true 4 :=
  ⟨false,false,fun | false => node81 | true => node145⟩

private theorem node147 : forces 30 4 19 true 4 :=
  ⟨false,false,fun | false => node84 | true => node146⟩

/-- Four exceptions can be forced in the finite strip within thirty
ticks, irrespective of the initial prediction mode. This is sharpness
for the open strip with free eastern inputs. -/
theorem four_necessary (mode : Bool) : forces 30 4 19 mode 4 := by
  cases mode
  · exact node73
  · exact node147

private theorem blockNode0 : forces 12 9 12 false 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem blockNode1 : forces 9 14 28 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem blockNode2 : forces 10 13 51 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => blockNode1⟩

private theorem blockNode3 : forces 11 10 22 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => blockNode2⟩

private theorem blockNode4 : forces 12 9 12 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => blockNode3⟩

private theorem blockNode5 : forces 13 8 56 false 2 :=
  ⟨false,false,fun | false => blockNode0 | true => blockNode4⟩

private theorem blockNode6 : forces 13 8 56 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => blockNode4⟩

private theorem blockNode7 : forces 14 7 16 false 2 :=
  ⟨false,false,fun | false => blockNode5 | true => blockNode6⟩

private theorem blockNode8 : forces 14 7 16 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => blockNode6⟩

private theorem blockNode9 : forces 15 6 55 false 2 :=
  ⟨false,false,fun | false => blockNode7 | true => blockNode8⟩

private theorem blockNode10 : forces 15 6 55 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => blockNode8⟩

private theorem blockNode11 : forces 16 5 20 false 2 :=
  ⟨false,false,fun | false => blockNode9 | true => blockNode10⟩

private theorem blockNode12 : forces 16 5 20 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => blockNode10⟩

private theorem blockNode13 : forces 17 4 13 false 2 :=
  ⟨false,false,fun | false => blockNode11 | true => blockNode12⟩

private theorem blockNode14 : forces 17 4 13 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => blockNode12⟩

private theorem blockNode15 : forces 18 3 56 false 2 :=
  ⟨false,false,fun | false => blockNode13 | true => blockNode14⟩

private theorem blockNode16 : forces 18 3 56 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => blockNode14⟩

private theorem blockNode17 : forces 19 2 39 false 2 :=
  ⟨false,false,fun | false => blockNode15 | true => blockNode16⟩

private theorem blockNode18 : forces 19 2 39 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => blockNode16⟩

private theorem blockNode19 : forces 20 1 44 false 2 :=
  ⟨false,false,fun | false => blockNode17 | true => blockNode18⟩

private theorem blockNode20 : forces 20 1 44 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => blockNode18⟩

private theorem blockNode21 : forces 21 0 5 false 2 :=
  ⟨false,true,fun | false => blockNode19 | true => blockNode20⟩

private theorem blockNode22 : forces 13 8 56 false 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem blockNode23 : forces 14 7 16 false 1 :=
  ⟨false,false,fun | false => blockNode22 | true => zero _ _ _ true⟩

private theorem blockNode24 : forces 15 6 55 false 1 :=
  ⟨false,false,fun | false => blockNode23 | true => zero _ _ _ true⟩

private theorem blockNode25 : forces 16 5 20 false 1 :=
  ⟨false,false,fun | false => blockNode24 | true => zero _ _ _ true⟩

private theorem blockNode26 : forces 17 4 13 false 1 :=
  ⟨false,false,fun | false => blockNode25 | true => zero _ _ _ true⟩

private theorem blockNode27 : forces 18 3 56 false 1 :=
  ⟨false,false,fun | false => blockNode26 | true => zero _ _ _ true⟩

private theorem blockNode28 : forces 19 2 39 false 1 :=
  ⟨false,false,fun | false => blockNode27 | true => zero _ _ _ true⟩

private theorem blockNode29 : forces 20 1 44 false 1 :=
  ⟨false,false,fun | false => blockNode28 | true => zero _ _ _ true⟩

private theorem blockNode30 : forces 13 8 24 false 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem blockNode31 : forces 12 9 44 false 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem blockNode32 : forces 11 10 38 false 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem blockNode33 : forces 1 7 57 false 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem blockNode34 : forces 2 6 16 false 1 :=
  ⟨false,false,fun | false => blockNode33 | true => zero _ _ _ true⟩

private theorem blockNode35 : forces 3 5 55 false 1 :=
  ⟨false,false,fun | false => blockNode34 | true => zero _ _ _ true⟩

private theorem blockNode36 : forces 4 4 20 false 1 :=
  ⟨false,false,fun | false => blockNode35 | true => zero _ _ _ true⟩

private theorem blockNode37 : forces 5 3 13 false 1 :=
  ⟨false,false,fun | false => blockNode36 | true => zero _ _ _ true⟩

private theorem blockNode38 : forces 6 2 56 false 1 :=
  ⟨false,false,fun | false => blockNode37 | true => zero _ _ _ true⟩

private theorem blockNode39 : forces 7 1 39 false 1 :=
  ⟨false,false,fun | false => blockNode38 | true => zero _ _ _ true⟩

private theorem blockNode40 : forces 8 0 28 false 1 :=
  ⟨false,false,fun | false => blockNode39 | true => zero _ _ _ true⟩

private theorem blockNode41 : forces 9 14 8 false 1 :=
  ⟨false,false,fun | false => blockNode40 | true => zero _ _ _ true⟩

private theorem blockNode42 : forces 10 13 59 false 1 :=
  ⟨false,false,fun | false => blockNode41 | true => zero _ _ _ true⟩

private theorem blockNode43 : forces 1 7 57 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => zero _ _ _ true⟩

private theorem blockNode44 : forces 2 6 16 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => blockNode43⟩

private theorem blockNode45 : forces 3 5 55 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => blockNode44⟩

private theorem blockNode46 : forces 4 4 20 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => blockNode45⟩

private theorem blockNode47 : forces 5 3 13 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => blockNode46⟩

private theorem blockNode48 : forces 6 2 56 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => blockNode47⟩

private theorem blockNode49 : forces 7 1 39 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => blockNode48⟩

private theorem blockNode50 : forces 8 0 28 true 1 :=
  ⟨false,false,fun | false => zero _ _ _ false | true => blockNode49⟩

private theorem blockNode51 : forces 9 14 8 true 2 :=
  ⟨false,false,fun | false => blockNode40 | true => blockNode50⟩

private theorem blockNode52 : forces 10 13 59 true 2 :=
  ⟨false,false,fun | false => blockNode41 | true => blockNode51⟩

private theorem blockNode53 : forces 11 10 38 true 2 :=
  ⟨false,false,fun | false => blockNode42 | true => blockNode52⟩

private theorem blockNode54 : forces 12 9 44 true 2 :=
  ⟨false,false,fun | false => blockNode32 | true => blockNode53⟩

private theorem blockNode55 : forces 13 8 24 true 2 :=
  ⟨false,false,fun | false => blockNode31 | true => blockNode54⟩

private theorem blockNode56 : forces 14 7 16 true 2 :=
  ⟨false,true,fun | false => blockNode30 | true => blockNode55⟩

private theorem blockNode57 : forces 15 6 55 true 2 :=
  ⟨false,false,fun | false => blockNode23 | true => blockNode56⟩

private theorem blockNode58 : forces 16 5 20 true 2 :=
  ⟨false,false,fun | false => blockNode24 | true => blockNode57⟩

private theorem blockNode59 : forces 17 4 13 true 2 :=
  ⟨false,false,fun | false => blockNode25 | true => blockNode58⟩

private theorem blockNode60 : forces 18 3 56 true 2 :=
  ⟨false,false,fun | false => blockNode26 | true => blockNode59⟩

private theorem blockNode61 : forces 19 2 39 true 2 :=
  ⟨false,false,fun | false => blockNode27 | true => blockNode60⟩

private theorem blockNode62 : forces 20 1 44 true 2 :=
  ⟨false,false,fun | false => blockNode28 | true => blockNode61⟩

private theorem blockNode63 : forces 21 0 5 true 2 :=
  ⟨false,true,fun | false => blockNode29 | true => blockNode62⟩

/-- Two combined exceptions can be forced within twenty-one ticks when
monitoring starts at the beginning of a block. -/
theorem two_necessary_at_start (mode : Bool) : forces 21 0 5 mode 2 := by
  cases mode
  · exact blockNode21
  · exact blockNode63

#print axioms two_necessary_at_start
#print axioms four_necessary
end W51.DenseOnline
