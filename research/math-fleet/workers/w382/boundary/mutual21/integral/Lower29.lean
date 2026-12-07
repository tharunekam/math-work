import Lower29Leaves00
import Lower29Leaves01
import Lower29Leaves02
import Lower29Leaves03
import Lower29Leaves04
import Lower29Leaves05
import Lower29Leaves06
import Lower29Leaves07
import Lower29Leaves08
import Lower29Leaves09
import Lower29Leaves10
import Lower29Leaves11

namespace Erdos142Interval90.IntegralCover
open Erdos142Interval90.ResidualSteps
set_option maxHeartbeats 0
set_option maxRecDepth 131072

private theorem node4 : Bound [] [441, 28, 188, 473] 29 := branch 93 node5 node6

private theorem node7 : Bound [441] [28, 188, 473] 28 := branch 60 node8 node9

private theorem node3 : Bound [] [28, 188, 473] 29 := branch 441 node4 node7

private theorem node12 : Bound [60, 28] [188, 473] 27 := branch 1188 node13 node14

private theorem node10 : Bound [28] [188, 473] 28 := branch 60 node11 node12

private theorem node2 : Bound [] [188, 473] 29 := branch 28 node3 node10

private theorem node18 : Bound [60, 188] [1377, 473] 27 := branch 1188 node19 node20

private theorem node16 : Bound [188] [1377, 473] 28 := branch 60 node17 node18

private theorem node22 : Bound [1377, 188] [1188, 473] 27 := branch 60 node23 node24

private theorem node25 : Bound [1188, 1377, 188] [473] 26 := branch 60 node26 node27

private theorem node21 : Bound [1377, 188] [473] 27 := branch 1188 node22 node25

private theorem node15 : Bound [188] [473] 28 := branch 1377 node16 node21

private theorem node1 : Bound [] [473] 29 := branch 188 node2 node15

private theorem node32 : Bound [473] [93, 1188, 28, 188] 28 := branch 61 node33 node34

private theorem node35 : Bound [93, 473] [1188, 28, 188] 27 := branch 441 node36 node37

private theorem node31 : Bound [473] [1188, 28, 188] 28 := branch 93 node32 node35

private theorem node41 : Bound [60, 1188, 473] [93, 28, 188] 26 := branch 61 node42 node43

private theorem node39 : Bound [1188, 473] [93, 28, 188] 27 := branch 60 node40 node41

private theorem node46 : Bound [61, 93, 1188, 473] [28, 188] 25 := branch 441 node47 node48

private theorem node44 : Bound [93, 1188, 473] [28, 188] 26 := branch 61 node45 node46

private theorem node38 : Bound [1188, 473] [28, 188] 27 := branch 93 node39 node44

private theorem node30 : Bound [473] [28, 188] 28 := branch 1188 node31 node38

private theorem node53 : Bound [1377, 28, 473] [93, 1188, 188] 26 := branch 60 node54 node55

private theorem node51 : Bound [28, 473] [93, 1188, 188] 27 := branch 1377 node52 node53

private theorem node58 : Bound [60, 93, 28, 473] [1188, 188] 25 := branch 441 node59 node60

private theorem node56 : Bound [93, 28, 473] [1188, 188] 26 := branch 60 node57 node58

private theorem node50 : Bound [28, 473] [1188, 188] 27 := branch 93 node51 node56

private theorem node64 : Bound [60, 1188, 28, 473] [1377, 188] 25 := branch 93 node65 node66

private theorem node62 : Bound [1188, 28, 473] [1377, 188] 26 := branch 60 node63 node64

private theorem node68 : Bound [1377, 1188, 28, 473] [93, 188] 25 := branch 60 node69 node70

private theorem node71 : Bound [93, 1377, 1188, 28, 473] [188] 24 := branch 60 node72 node73

private theorem node67 : Bound [1377, 1188, 28, 473] [188] 25 := branch 93 node68 node71

private theorem node61 : Bound [1188, 28, 473] [188] 26 := branch 1377 node62 node67

private theorem node49 : Bound [28, 473] [188] 27 := branch 1188 node50 node61

private theorem node29 : Bound [473] [188] 28 := branch 28 node30 node49

private theorem node77 : Bound [188, 473] [1377, 60, 1188] 27 := branch 441 node78 node79

private theorem node81 : Bound [1377, 188, 473] [441, 60, 1188] 26 := branch 1189 node82 node83

private theorem node80 : Bound [1377, 188, 473] [60, 1188] 26 := branch 441 node81 node84

private theorem node76 : Bound [188, 473] [60, 1188] 27 := branch 1377 node77 node80

private theorem node88 : Bound [1377, 60, 188, 473] [124, 1188] 25 := branch 28 node89 node90

private theorem node86 : Bound [60, 188, 473] [124, 1188] 26 := branch 1377 node87 node88

private theorem node92 : Bound [124, 60, 188, 473] [1377, 1188] 25 := branch 28 node93 node94

private theorem node96 : Bound [1377, 124, 60, 188, 473] [61, 1188] 24 := branch 535 node97 node98

private theorem node95 : Bound [1377, 124, 60, 188, 473] [1188] 24 := branch 61 node96 node99

private theorem node91 : Bound [124, 60, 188, 473] [1188] 25 := branch 1377 node92 node95

private theorem node85 : Bound [60, 188, 473] [1188] 26 := branch 124 node86 node91

private theorem node75 : Bound [188, 473] [1188] 27 := branch 60 node76 node85

private theorem node102 : Bound [1188, 188, 473] [60, 1377] 26 := branch 61 node103 node104

private theorem node106 : Bound [60, 1188, 188, 473] [61, 1377] 25 := branch 28 node107 node108

private theorem node109 : Bound [61, 60, 1188, 188, 473] [1377] 24 := branch 535 node110 node111

private theorem node105 : Bound [60, 1188, 188, 473] [1377] 25 := branch 61 node106 node109

private theorem node101 : Bound [1188, 188, 473] [1377] 26 := branch 60 node102 node105

private theorem node115 : Bound [1377, 1188, 188, 473] [535, 60, 531] 25 := branch 441 node116 node117

private theorem node118 : Bound [535, 1377, 1188, 188, 473] [60, 531] 24 := branch 61 node119 node120

private theorem node114 : Bound [1377, 1188, 188, 473] [60, 531] 25 := branch 535 node115 node118

private theorem node124 : Bound [61, 60, 1377, 1188, 188, 473] [535, 531] 23 := branch 628 node125 node126

private theorem node122 : Bound [60, 1377, 1188, 188, 473] [535, 531] 24 := branch 61 node123 node124

private theorem node129 : Bound [28, 535, 60, 1377, 1188, 188, 473] [531] 22 := branch 61 node130 node131

private theorem node127 : Bound [535, 60, 1377, 1188, 188, 473] [531] 23 := branch 28 node128 node129

private theorem node121 : Bound [60, 1377, 1188, 188, 473] [531] 24 := branch 535 node122 node127

private theorem node113 : Bound [1377, 1188, 188, 473] [531] 25 := branch 60 node114 node121

private theorem node134 : Bound [531, 1377, 1188, 188, 473] [441, 61] 24 := branch 596 node135 node136

private theorem node133 : Bound [531, 1377, 1188, 188, 473] [61] 24 := branch 441 node134 node137

private theorem node140 : Bound [60, 61, 531, 1377, 1188, 188, 473] [] 22 := branch 535 node141 node142

private theorem node138 : Bound [61, 531, 1377, 1188, 188, 473] [] 23 := branch 60 node139 node140

private theorem node132 : Bound [531, 1377, 1188, 188, 473] [] 24 := branch 61 node133 node138

private theorem node112 : Bound [1377, 1188, 188, 473] [] 25 := branch 531 node113 node132

private theorem node100 : Bound [1188, 188, 473] [] 26 := branch 1377 node101 node112

private theorem node74 : Bound [188, 473] [] 27 := branch 1188 node75 node100

private theorem node28 : Bound [473] [] 28 := branch 188 node29 node74

private theorem node0 : Bound [] [] 29 := branch 473 node1 node28

theorem cover_at_least_29 (D : List Nat)
    (cover : ∀ b ∈ roster, ∃ c ∈ D, physical b c = true) : 29 ≤ D.length :=
  unrestricted node0 D cover

#print axioms cover_at_least_29

end Erdos142Interval90.IntegralCover
