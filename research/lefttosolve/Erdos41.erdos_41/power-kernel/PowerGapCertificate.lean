module
prelude
public import PowerGapDefs

@[expose] public section
namespace Erdos41.PowerGapCertificate
open PowerGapTable

private theorem node0 : table 2 0 2=true := by
  decide +kernel

private theorem node1 : table 1 1 (-1)=true := by
  decide +kernel

private theorem node2 : table 1 1 3=true := by
  decide +kernel

private theorem node3 : table 1 2 (-1)=true := by
  decide +kernel

private theorem node4 : table 1 2 7=true := by
  decide +kernel

private theorem node5 : table 1 3 1=true := by
  decide +kernel

private theorem node6 : table 1 3 17=true := by
  decide +kernel

private theorem node7 : table 1 4 11=true := by
  decide +kernel

private theorem node8 : table 1 4 43=true := by
  decide +kernel

private theorem node9 : table 1 5 49=true := by
  decide +kernel

private theorem node10 : table 1 5 113=true := by
  decide +kernel

private theorem node11 : table 1 6 179=true := by
  decide +kernel

private theorem node12 : table 1 6 307=true := by
  decide +kernel

private theorem node13 : table 2 1 1=true := by
  apply combine 1 1 1 [(1,(-1)),(1,3),(2,(-1)),(2,7),(3,1),(3,17),(4,11),(4,43),(5,49),(5,113),(6,179),(6,307)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node1
  · exact node2
  · exact node3
  · exact node4
  · exact node5
  · exact node6
  · exact node7
  · exact node8
  · exact node9
  · exact node10
  · exact node11
  · exact node12

private theorem node14 : table 2 1 5=true := by
  decide +kernel

private theorem node15 : table 2 2 5=true := by
  decide +kernel

private theorem node16 : table 2 2 13=true := by
  decide +kernel

private theorem node17 : table 2 3 19=true := by
  decide +kernel

private theorem node18 : table 2 3 35=true := by
  decide +kernel

private theorem node19 : table 2 4 65=true := by
  decide +kernel

private theorem node20 : table 2 4 97=true := by
  decide +kernel

private theorem node21 : table 3 0 1=true := by
  apply combine 2 0 1 [(0,2),(1,1),(1,5),(2,5),(2,13),(3,19),(3,35),(4,65),(4,97)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node0
  · exact node13
  · exact node14
  · exact node15
  · exact node16
  · exact node17
  · exact node18
  · exact node19
  · exact node20

private theorem node22 : table 3 0 3=true := by
  decide +kernel

private theorem node23 : table 2 1 2=true := by
  decide +kernel

private theorem node24 : table 2 1 6=true := by
  decide +kernel

private theorem node25 : table 2 2 8=true := by
  decide +kernel

private theorem node26 : table 2 2 16=true := by
  decide +kernel

private theorem node27 : table 2 3 28=true := by
  decide +kernel

private theorem node28 : table 2 3 44=true := by
  decide +kernel

private theorem node29 : table 3 1 4=true := by
  apply combine 2 1 4 [(1,2),(1,6),(2,8),(2,16),(3,28),(3,44)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node23
  · exact node24
  · exact node25
  · exact node26
  · exact node27
  · exact node28

private theorem node30 : table 3 1 8=true := by
  decide +kernel

private theorem node31 : table 3 2 14=true := by
  decide +kernel

private theorem node32 : table 3 2 22=true := by
  decide +kernel

private theorem node33 : table 3 3 46=true := by
  decide +kernel

private theorem node34 : table 3 3 62=true := by
  decide +kernel

private theorem node35 : table 4 0 2=true := by
  apply combine 3 0 2 [(0,1),(0,3),(1,4),(1,8),(2,14),(2,22),(3,46),(3,62)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node21
  · exact node22
  · exact node29
  · exact node30
  · exact node31
  · exact node32
  · exact node33
  · exact node34

private theorem node36 : table 2 1 (-3)=true := by
  decide +kernel

private theorem node37 : table 2 2 (-7)=true := by
  decide +kernel

private theorem node38 : table 1 2 (-3)=true := by
  decide +kernel

private theorem node39 : table 1 2 5=true := by
  decide +kernel

private theorem node40 : table 1 3 (-5)=true := by
  decide +kernel

private theorem node41 : table 1 3 11=true := by
  decide +kernel

private theorem node42 : table 1 4 (-7)=true := by
  decide +kernel

private theorem node43 : table 1 4 25=true := by
  decide +kernel

private theorem node44 : table 1 5 (-5)=true := by
  decide +kernel

private theorem node45 : table 1 5 59=true := by
  decide +kernel

private theorem node46 : table 1 6 17=true := by
  decide +kernel

private theorem node47 : table 1 6 145=true := by
  decide +kernel

private theorem node48 : table 1 7 115=true := by
  decide +kernel

private theorem node49 : table 1 7 371=true := by
  decide +kernel

private theorem node50 : table 1 8 473=true := by
  decide +kernel

private theorem node51 : table 1 8 985=true := by
  decide +kernel

private theorem node52 : table 2 2 1=true := by
  apply combine 1 2 1 [(2,(-3)),(2,5),(3,(-5)),(3,11),(4,(-7)),(4,25),(5,(-5)),(5,59),(6,17),(6,145),(7,115),(7,371),(8,473),(8,985)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node38
  · exact node39
  · exact node40
  · exact node41
  · exact node42
  · exact node43
  · exact node44
  · exact node45
  · exact node46
  · exact node47
  · exact node48
  · exact node49
  · exact node50
  · exact node51

private theorem node53 : table 2 3 (-17)=true := by
  decide +kernel

private theorem node54 : table 1 3 (-9)=true := by
  decide +kernel

private theorem node55 : table 1 3 7=true := by
  decide +kernel

private theorem node56 : table 1 4 (-19)=true := by
  decide +kernel

private theorem node57 : table 1 4 13=true := by
  decide +kernel

private theorem node58 : table 1 5 (-41)=true := by
  decide +kernel

private theorem node59 : table 1 5 23=true := by
  decide +kernel

private theorem node60 : table 1 6 (-91)=true := by
  decide +kernel

private theorem node61 : table 1 6 37=true := by
  decide +kernel

private theorem node62 : table 1 7 (-209)=true := by
  decide +kernel

private theorem node63 : table 1 7 47=true := by
  decide +kernel

private theorem node64 : table 1 8 (-499)=true := by
  decide +kernel

private theorem node65 : table 1 8 13=true := by
  decide +kernel

private theorem node66 : table 1 9 (-1241)=true := by
  decide +kernel

private theorem node67 : table 1 9 (-217)=true := by
  decide +kernel

private theorem node68 : table 1 10 (-3211)=true := by
  decide +kernel

private theorem node69 : table 1 10 (-1163)=true := by
  decide +kernel

private theorem node70 : table 1 11 (-8609)=true := by
  decide +kernel

private theorem node71 : table 1 11 (-4513)=true := by
  decide +kernel

private theorem node72 : table 2 3 (-1)=true := by
  apply combine 1 3 (-1) [(3,(-9)),(3,7),(4,(-19)),(4,13),(5,(-41)),(5,23),(6,(-91)),(6,37),(7,(-209)),(7,47),(8,(-499)),(8,13),(9,(-1241)),(9,(-217)),(10,(-3211)),(10,(-1163)),(11,(-8609)),(11,(-4513))] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node54
  · exact node55
  · exact node56
  · exact node57
  · exact node58
  · exact node59
  · exact node60
  · exact node61
  · exact node62
  · exact node63
  · exact node64
  · exact node65
  · exact node66
  · exact node67
  · exact node68
  · exact node69
  · exact node70
  · exact node71

private theorem node73 : table 2 4 (-43)=true := by
  decide +kernel

private theorem node74 : table 1 4 (-27)=true := by
  decide +kernel

private theorem node75 : table 1 4 5=true := by
  decide +kernel

private theorem node76 : table 1 5 (-65)=true := by
  decide +kernel

private theorem node77 : table 1 5 (-1)=true := by
  decide +kernel

private theorem node78 : table 1 6 (-163)=true := by
  decide +kernel

private theorem node79 : table 1 6 (-35)=true := by
  decide +kernel

private theorem node80 : table 1 7 (-425)=true := by
  decide +kernel

private theorem node81 : table 1 7 (-169)=true := by
  decide +kernel

private theorem node82 : table 1 8 (-1147)=true := by
  decide +kernel

private theorem node83 : table 1 8 (-635)=true := by
  decide +kernel

private theorem node84 : table 2 4 (-11)=true := by
  apply combine 1 4 (-11) [(4,(-27)),(4,5),(5,(-65)),(5,(-1)),(6,(-163)),(6,(-35)),(7,(-425)),(7,(-169)),(8,(-1147)),(8,(-635))] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node74
  · exact node75
  · exact node76
  · exact node77
  · exact node78
  · exact node79
  · exact node80
  · exact node81
  · exact node82
  · exact node83

private theorem node85 : table 2 5 (-113)=true := by
  decide +kernel

private theorem node86 : table 2 5 (-49)=true := by
  decide +kernel

private theorem node87 : table 2 6 (-307)=true := by
  decide +kernel

private theorem node88 : table 2 6 (-179)=true := by
  decide +kernel

private theorem node89 : table 2 7 (-857)=true := by
  decide +kernel

private theorem node90 : table 2 7 (-601)=true := by
  decide +kernel

private theorem node91 : table 3 1 (-1)=true := by
  apply combine 2 1 (-1) [(1,(-3)),(1,1),(2,(-7)),(2,1),(3,(-17)),(3,(-1)),(4,(-43)),(4,(-11)),(5,(-113)),(5,(-49)),(6,(-307)),(6,(-179)),(7,(-857)),(7,(-601))] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node36
  · exact node13
  · exact node37
  · exact node52
  · exact node53
  · exact node72
  · exact node73
  · exact node84
  · exact node85
  · exact node86
  · exact node87
  · exact node88
  · exact node89
  · exact node90

private theorem node92 : table 3 1 3=true := by
  apply combine 2 1 3 [(1,1),(1,5),(2,5),(2,13),(3,19),(3,35),(4,65),(4,97)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node13
  · exact node14
  · exact node15
  · exact node16
  · exact node17
  · exact node18
  · exact node19
  · exact node20

private theorem node93 : table 2 2 (-5)=true := by
  decide +kernel

private theorem node94 : table 2 2 3=true := by
  apply combine 1 2 3 [(2,(-1)),(2,7),(3,1),(3,17),(4,11),(4,43),(5,49),(5,113),(6,179),(6,307)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node3
  · exact node4
  · exact node5
  · exact node6
  · exact node7
  · exact node8
  · exact node9
  · exact node10
  · exact node11
  · exact node12

private theorem node95 : table 2 3 (-11)=true := by
  decide +kernel

private theorem node96 : table 1 3 (-3)=true := by
  decide +kernel

private theorem node97 : table 1 3 13=true := by
  decide +kernel

private theorem node98 : table 1 4 (-1)=true := by
  decide +kernel

private theorem node99 : table 1 4 31=true := by
  decide +kernel

private theorem node100 : table 1 5 13=true := by
  decide +kernel

private theorem node101 : table 1 5 77=true := by
  decide +kernel

private theorem node102 : table 1 6 71=true := by
  decide +kernel

private theorem node103 : table 1 6 199=true := by
  decide +kernel

private theorem node104 : table 1 7 277=true := by
  decide +kernel

private theorem node105 : table 1 7 533=true := by
  decide +kernel

private theorem node106 : table 2 3 5=true := by
  apply combine 1 3 5 [(3,(-3)),(3,13),(4,(-1)),(4,31),(5,13),(5,77),(6,71),(6,199),(7,277),(7,533)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node96
  · exact node97
  · exact node98
  · exact node99
  · exact node100
  · exact node101
  · exact node102
  · exact node103
  · exact node104
  · exact node105

private theorem node107 : table 2 4 (-25)=true := by
  decide +kernel

private theorem node108 : table 1 4 (-9)=true := by
  decide +kernel

private theorem node109 : table 1 4 23=true := by
  decide +kernel

private theorem node110 : table 1 5 (-11)=true := by
  decide +kernel

private theorem node111 : table 1 5 53=true := by
  decide +kernel

private theorem node112 : table 1 6 (-1)=true := by
  decide +kernel

private theorem node113 : table 1 6 127=true := by
  decide +kernel

private theorem node114 : table 1 7 61=true := by
  decide +kernel

private theorem node115 : table 1 7 317=true := by
  decide +kernel

private theorem node116 : table 1 8 311=true := by
  decide +kernel

private theorem node117 : table 1 8 823=true := by
  decide +kernel

private theorem node118 : table 1 9 1189=true := by
  decide +kernel

private theorem node119 : table 1 9 2213=true := by
  decide +kernel

private theorem node120 : table 2 4 7=true := by
  apply combine 1 4 7 [(4,(-9)),(4,23),(5,(-11)),(5,53),(6,(-1)),(6,127),(7,61),(7,317),(8,311),(8,823),(9,1189),(9,2213)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node108
  · exact node109
  · exact node110
  · exact node111
  · exact node112
  · exact node113
  · exact node114
  · exact node115
  · exact node116
  · exact node117
  · exact node118
  · exact node119

private theorem node121 : table 2 5 (-59)=true := by
  decide +kernel

private theorem node122 : table 1 5 (-27)=true := by
  decide +kernel

private theorem node123 : table 1 5 37=true := by
  decide +kernel

private theorem node124 : table 1 6 (-49)=true := by
  decide +kernel

private theorem node125 : table 1 6 79=true := by
  decide +kernel

private theorem node126 : table 1 7 (-83)=true := by
  decide +kernel

private theorem node127 : table 1 7 173=true := by
  decide +kernel

private theorem node128 : table 1 8 (-121)=true := by
  decide +kernel

private theorem node129 : table 1 8 391=true := by
  decide +kernel

private theorem node130 : table 1 9 (-107)=true := by
  decide +kernel

private theorem node131 : table 1 9 917=true := by
  decide +kernel

private theorem node132 : table 1 10 191=true := by
  decide +kernel

private theorem node133 : table 1 10 2239=true := by
  decide +kernel

private theorem node134 : table 1 11 1597=true := by
  decide +kernel

private theorem node135 : table 1 11 5693=true := by
  decide +kernel

private theorem node136 : table 1 12 6839=true := by
  decide +kernel

private theorem node137 : table 1 12 15031=true := by
  decide +kernel

private theorem node138 : table 2 5 5=true := by
  apply combine 1 5 5 [(5,(-27)),(5,37),(6,(-49)),(6,79),(7,(-83)),(7,173),(8,(-121)),(8,391),(9,(-107)),(9,917),(10,191),(10,2239),(11,1597),(11,5693),(12,6839),(12,15031)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node122
  · exact node123
  · exact node124
  · exact node125
  · exact node126
  · exact node127
  · exact node128
  · exact node129
  · exact node130
  · exact node131
  · exact node132
  · exact node133
  · exact node134
  · exact node135
  · exact node136
  · exact node137

private theorem node139 : table 2 6 (-145)=true := by
  decide +kernel

private theorem node140 : table 1 6 (-81)=true := by
  decide +kernel

private theorem node141 : table 1 6 47=true := by
  decide +kernel

private theorem node142 : table 1 7 (-179)=true := by
  decide +kernel

private theorem node143 : table 1 7 77=true := by
  decide +kernel

private theorem node144 : table 1 8 (-409)=true := by
  decide +kernel

private theorem node145 : table 1 8 103=true := by
  decide +kernel

private theorem node146 : table 1 9 (-971)=true := by
  decide +kernel

private theorem node147 : table 1 9 53=true := by
  decide +kernel

private theorem node148 : table 1 10 (-2401)=true := by
  decide +kernel

private theorem node149 : table 1 10 (-353)=true := by
  decide +kernel

private theorem node150 : table 1 11 (-6179)=true := by
  decide +kernel

private theorem node151 : table 1 11 (-2083)=true := by
  decide +kernel

private theorem node152 : table 1 12 (-16489)=true := by
  decide +kernel

private theorem node153 : table 1 12 (-8297)=true := by
  decide +kernel

private theorem node154 : table 2 6 (-17)=true := by
  apply combine 1 6 (-17) [(6,(-81)),(6,47),(7,(-179)),(7,77),(8,(-409)),(8,103),(9,(-971)),(9,53),(10,(-2401)),(10,(-353)),(11,(-6179)),(11,(-2083)),(12,(-16489)),(12,(-8297))] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node140
  · exact node141
  · exact node142
  · exact node143
  · exact node144
  · exact node145
  · exact node146
  · exact node147
  · exact node148
  · exact node149
  · exact node150
  · exact node151
  · exact node152
  · exact node153

private theorem node155 : table 2 7 (-371)=true := by
  decide +kernel

private theorem node156 : table 1 7 (-243)=true := by
  decide +kernel

private theorem node157 : table 1 7 13=true := by
  decide +kernel

private theorem node158 : table 1 8 (-601)=true := by
  decide +kernel

private theorem node159 : table 1 8 (-89)=true := by
  decide +kernel

private theorem node160 : table 1 9 (-1547)=true := by
  decide +kernel

private theorem node161 : table 1 9 (-523)=true := by
  decide +kernel

private theorem node162 : table 1 10 (-4129)=true := by
  decide +kernel

private theorem node163 : table 1 10 (-2081)=true := by
  decide +kernel

private theorem node164 : table 2 7 (-115)=true := by
  apply combine 1 7 (-115) [(7,(-243)),(7,13),(8,(-601)),(8,(-89)),(9,(-1547)),(9,(-523)),(10,(-4129)),(10,(-2081))] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node156
  · exact node157
  · exact node158
  · exact node159
  · exact node160
  · exact node161
  · exact node162
  · exact node163

private theorem node165 : table 2 8 (-985)=true := by
  decide +kernel

private theorem node166 : table 2 8 (-473)=true := by
  decide +kernel

private theorem node167 : table 2 9 (-2699)=true := by
  decide +kernel

private theorem node168 : table 2 9 (-1675)=true := by
  decide +kernel

private theorem node169 : table 3 2 (-1)=true := by
  apply combine 2 2 (-1) [(2,(-5)),(2,3),(3,(-11)),(3,5),(4,(-25)),(4,7),(5,(-59)),(5,5),(6,(-145)),(6,(-17)),(7,(-371)),(7,(-115)),(8,(-985)),(8,(-473)),(9,(-2699)),(9,(-1675))] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node93
  · exact node94
  · exact node95
  · exact node106
  · exact node107
  · exact node120
  · exact node121
  · exact node138
  · exact node139
  · exact node154
  · exact node155
  · exact node164
  · exact node165
  · exact node166
  · exact node167
  · exact node168

private theorem node170 : table 2 2 11=true := by
  decide +kernel

private theorem node171 : table 2 3 13=true := by
  decide +kernel

private theorem node172 : table 2 3 29=true := by
  decide +kernel

private theorem node173 : table 2 4 47=true := by
  decide +kernel

private theorem node174 : table 2 4 79=true := by
  decide +kernel

private theorem node175 : table 2 5 157=true := by
  decide +kernel

private theorem node176 : table 2 5 221=true := by
  decide +kernel

private theorem node177 : table 3 2 7=true := by
  apply combine 2 2 7 [(2,3),(2,11),(3,13),(3,29),(4,47),(4,79),(5,157),(5,221)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node94
  · exact node170
  · exact node171
  · exact node172
  · exact node173
  · exact node174
  · exact node175
  · exact node176

private theorem node178 : table 1 3 (-15)=true := by
  decide +kernel

private theorem node179 : table 1 4 (-37)=true := by
  decide +kernel

private theorem node180 : table 1 4 (-5)=true := by
  decide +kernel

private theorem node181 : table 1 5 (-95)=true := by
  decide +kernel

private theorem node182 : table 1 5 (-31)=true := by
  decide +kernel

private theorem node183 : table 1 6 (-253)=true := by
  decide +kernel

private theorem node184 : table 1 6 (-125)=true := by
  decide +kernel

private theorem node185 : table 2 3 (-7)=true := by
  apply combine 1 3 (-7) [(3,(-15)),(3,1),(4,(-37)),(4,(-5)),(5,(-95)),(5,(-31)),(6,(-253)),(6,(-125))] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node178
  · exact node5
  · exact node179
  · exact node180
  · exact node181
  · exact node182
  · exact node183
  · exact node184

private theorem node186 : table 2 3 9=true := by
  decide +kernel

private theorem node187 : table 1 4 (-29)=true := by
  decide +kernel

private theorem node188 : table 1 4 3=true := by
  decide +kernel

private theorem node189 : table 1 5 (-71)=true := by
  decide +kernel

private theorem node190 : table 1 5 (-7)=true := by
  decide +kernel

private theorem node191 : table 1 6 (-181)=true := by
  decide +kernel

private theorem node192 : table 1 6 (-53)=true := by
  decide +kernel

private theorem node193 : table 1 7 (-479)=true := by
  decide +kernel

private theorem node194 : table 1 7 (-223)=true := by
  decide +kernel

private theorem node195 : table 2 4 (-13)=true := by
  apply combine 1 4 (-13) [(4,(-29)),(4,3),(5,(-71)),(5,(-7)),(6,(-181)),(6,(-53)),(7,(-479)),(7,(-223))] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node187
  · exact node188
  · exact node189
  · exact node190
  · exact node191
  · exact node192
  · exact node193
  · exact node194

private theorem node196 : table 2 4 19=true := by
  decide +kernel

private theorem node197 : table 1 5 (-55)=true := by
  decide +kernel

private theorem node198 : table 1 5 9=true := by
  decide +kernel

private theorem node199 : table 1 6 (-133)=true := by
  decide +kernel

private theorem node200 : table 1 6 (-5)=true := by
  decide +kernel

private theorem node201 : table 1 7 (-335)=true := by
  decide +kernel

private theorem node202 : table 1 7 (-79)=true := by
  decide +kernel

private theorem node203 : table 1 8 (-877)=true := by
  decide +kernel

private theorem node204 : table 1 8 (-365)=true := by
  decide +kernel

private theorem node205 : table 1 9 (-2375)=true := by
  decide +kernel

private theorem node206 : table 1 9 (-1351)=true := by
  decide +kernel

private theorem node207 : table 2 5 (-23)=true := by
  apply combine 1 5 (-23) [(5,(-55)),(5,9),(6,(-133)),(6,(-5)),(7,(-335)),(7,(-79)),(8,(-877)),(8,(-365)),(9,(-2375)),(9,(-1351))] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node197
  · exact node198
  · exact node199
  · exact node200
  · exact node201
  · exact node202
  · exact node203
  · exact node204
  · exact node205
  · exact node206

private theorem node208 : table 2 5 41=true := by
  decide +kernel

private theorem node209 : table 1 6 (-101)=true := by
  decide +kernel

private theorem node210 : table 1 6 27=true := by
  decide +kernel

private theorem node211 : table 1 7 (-239)=true := by
  decide +kernel

private theorem node212 : table 1 7 17=true := by
  decide +kernel

private theorem node213 : table 1 8 (-589)=true := by
  decide +kernel

private theorem node214 : table 1 8 (-77)=true := by
  decide +kernel

private theorem node215 : table 1 9 (-1511)=true := by
  decide +kernel

private theorem node216 : table 1 9 (-487)=true := by
  decide +kernel

private theorem node217 : table 1 10 (-4021)=true := by
  decide +kernel

private theorem node218 : table 1 10 (-1973)=true := by
  decide +kernel

private theorem node219 : table 2 6 (-37)=true := by
  apply combine 1 6 (-37) [(6,(-101)),(6,27),(7,(-239)),(7,17),(8,(-589)),(8,(-77)),(9,(-1511)),(9,(-487)),(10,(-4021)),(10,(-1973))] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node209
  · exact node210
  · exact node211
  · exact node212
  · exact node213
  · exact node214
  · exact node215
  · exact node216
  · exact node217
  · exact node218

private theorem node220 : table 2 6 91=true := by
  decide +kernel

private theorem node221 : table 1 7 (-175)=true := by
  decide +kernel

private theorem node222 : table 1 7 81=true := by
  decide +kernel

private theorem node223 : table 1 8 (-397)=true := by
  decide +kernel

private theorem node224 : table 1 8 115=true := by
  decide +kernel

private theorem node225 : table 1 9 (-935)=true := by
  decide +kernel

private theorem node226 : table 1 9 89=true := by
  decide +kernel

private theorem node227 : table 1 10 (-2293)=true := by
  decide +kernel

private theorem node228 : table 1 10 (-245)=true := by
  decide +kernel

private theorem node229 : table 1 11 (-5855)=true := by
  decide +kernel

private theorem node230 : table 1 11 (-1759)=true := by
  decide +kernel

private theorem node231 : table 1 12 (-15517)=true := by
  decide +kernel

private theorem node232 : table 1 12 (-7325)=true := by
  decide +kernel

private theorem node233 : table 2 7 (-47)=true := by
  apply combine 1 7 (-47) [(7,(-175)),(7,81),(8,(-397)),(8,115),(9,(-935)),(9,89),(10,(-2293)),(10,(-245)),(11,(-5855)),(11,(-1759)),(12,(-15517)),(12,(-7325))] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node221
  · exact node222
  · exact node223
  · exact node224
  · exact node225
  · exact node226
  · exact node227
  · exact node228
  · exact node229
  · exact node230
  · exact node231
  · exact node232

private theorem node234 : table 2 7 209=true := by
  decide +kernel

private theorem node235 : table 1 8 (-269)=true := by
  decide +kernel

private theorem node236 : table 1 8 243=true := by
  decide +kernel

private theorem node237 : table 1 9 (-551)=true := by
  decide +kernel

private theorem node238 : table 1 9 473=true := by
  decide +kernel

private theorem node239 : table 1 10 (-1141)=true := by
  decide +kernel

private theorem node240 : table 1 10 907=true := by
  decide +kernel

private theorem node241 : table 1 11 (-2399)=true := by
  decide +kernel

private theorem node242 : table 1 11 1697=true := by
  decide +kernel

private theorem node243 : table 1 12 (-5149)=true := by
  decide +kernel

private theorem node244 : table 1 12 3043=true := by
  decide +kernel

private theorem node245 : table 1 13 (-11351)=true := by
  decide +kernel

private theorem node246 : table 1 13 5033=true := by
  decide +kernel

private theorem node247 : table 1 14 (-25861)=true := by
  decide +kernel

private theorem node248 : table 1 14 6907=true := by
  decide +kernel

private theorem node249 : table 1 15 (-61199)=true := by
  decide +kernel

private theorem node250 : table 1 15 4337=true := by
  decide +kernel

private theorem node251 : table 1 16 (-150829)=true := by
  decide +kernel

private theorem node252 : table 1 16 (-19757)=true := by
  decide +kernel

private theorem node253 : table 1 17 (-386951)=true := by
  decide +kernel

private theorem node254 : table 1 17 (-124807)=true := by
  decide +kernel

private theorem node255 : table 1 18 (-1029781)=true := by
  decide +kernel

private theorem node256 : table 1 18 (-505493)=true := by
  decide +kernel

private theorem node257 : table 2 8 (-13)=true := by
  apply combine 1 8 (-13) [(8,(-269)),(8,243),(9,(-551)),(9,473),(10,(-1141)),(10,907),(11,(-2399)),(11,1697),(12,(-5149)),(12,3043),(13,(-11351)),(13,5033),(14,(-25861)),(14,6907),(15,(-61199)),(15,4337),(16,(-150829)),(16,(-19757)),(17,(-386951)),(17,(-124807)),(18,(-1029781)),(18,(-505493))] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node235
  · exact node236
  · exact node237
  · exact node238
  · exact node239
  · exact node240
  · exact node241
  · exact node242
  · exact node243
  · exact node244
  · exact node245
  · exact node246
  · exact node247
  · exact node248
  · exact node249
  · exact node250
  · exact node251
  · exact node252
  · exact node253
  · exact node254
  · exact node255
  · exact node256

private theorem node258 : table 2 8 499=true := by
  decide +kernel

private theorem node259 : table 1 9 (-295)=true := by
  decide +kernel

private theorem node260 : table 1 9 729=true := by
  decide +kernel

private theorem node261 : table 1 10 (-373)=true := by
  decide +kernel

private theorem node262 : table 1 10 1675=true := by
  decide +kernel

private theorem node263 : table 1 11 (-95)=true := by
  decide +kernel

private theorem node264 : table 1 11 4001=true := by
  decide +kernel

private theorem node265 : table 1 12 1763=true := by
  decide +kernel

private theorem node266 : table 1 12 9955=true := by
  decide +kernel

private theorem node267 : table 1 13 9385=true := by
  decide +kernel

private theorem node268 : table 1 13 25769=true := by
  decide +kernel

private theorem node269 : table 1 14 36347=true := by
  decide +kernel

private theorem node270 : table 1 14 69115=true := by
  decide +kernel

private theorem node271 : table 2 9 217=true := by
  apply combine 1 9 217 [(9,(-295)),(9,729),(10,(-373)),(10,1675),(11,(-95)),(11,4001),(12,1763),(12,9955),(13,9385),(13,25769),(14,36347),(14,69115)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node259
  · exact node260
  · exact node261
  · exact node262
  · exact node263
  · exact node264
  · exact node265
  · exact node266
  · exact node267
  · exact node268
  · exact node269
  · exact node270

private theorem node272 : table 2 9 1241=true := by
  decide +kernel

private theorem node273 : table 2 10 1163=true := by
  decide +kernel

private theorem node274 : table 2 10 3211=true := by
  decide +kernel

private theorem node275 : table 2 11 4513=true := by
  decide +kernel

private theorem node276 : table 2 11 8609=true := by
  decide +kernel

private theorem node277 : table 2 12 15587=true := by
  decide +kernel

private theorem node278 : table 2 12 23779=true := by
  decide +kernel

private theorem node279 : table 3 3 1=true := by
  apply combine 2 3 1 [(3,(-7)),(3,9),(4,(-13)),(4,19),(5,(-23)),(5,41),(6,(-37)),(6,91),(7,(-47)),(7,209),(8,(-13)),(8,499),(9,217),(9,1241),(10,1163),(10,3211),(11,4513),(11,8609),(12,15587),(12,23779)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node185
  · exact node186
  · exact node195
  · exact node196
  · exact node207
  · exact node208
  · exact node219
  · exact node220
  · exact node233
  · exact node234
  · exact node257
  · exact node258
  · exact node271
  · exact node272
  · exact node273
  · exact node274
  · exact node275
  · exact node276
  · exact node277
  · exact node278

private theorem node280 : table 2 3 25=true := by
  decide +kernel

private theorem node281 : table 2 4 35=true := by
  decide +kernel

private theorem node282 : table 2 4 67=true := by
  decide +kernel

private theorem node283 : table 2 5 121=true := by
  decide +kernel

private theorem node284 : table 2 5 185=true := by
  decide +kernel

private theorem node285 : table 3 3 17=true := by
  apply combine 2 3 17 [(3,9),(3,25),(4,35),(4,67),(5,121),(5,185)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node186
  · exact node280
  · exact node281
  · exact node282
  · exact node283
  · exact node284

private theorem node286 : table 1 4 (-21)=true := by
  decide +kernel

private theorem node287 : table 1 5 (-47)=true := by
  decide +kernel

private theorem node288 : table 1 5 17=true := by
  decide +kernel

private theorem node289 : table 1 6 (-109)=true := by
  decide +kernel

private theorem node290 : table 1 6 19=true := by
  decide +kernel

private theorem node291 : table 1 7 (-263)=true := by
  decide +kernel

private theorem node292 : table 1 7 (-7)=true := by
  decide +kernel

private theorem node293 : table 1 8 (-661)=true := by
  decide +kernel

private theorem node294 : table 1 8 (-149)=true := by
  decide +kernel

private theorem node295 : table 1 9 (-1727)=true := by
  decide +kernel

private theorem node296 : table 1 9 (-703)=true := by
  decide +kernel

private theorem node297 : table 1 10 (-4669)=true := by
  decide +kernel

private theorem node298 : table 1 10 (-2621)=true := by
  decide +kernel

private theorem node299 : table 2 4 (-5)=true := by
  apply combine 1 4 (-5) [(4,(-21)),(4,11),(5,(-47)),(5,17),(6,(-109)),(6,19),(7,(-263)),(7,(-7)),(8,(-661)),(8,(-149)),(9,(-1727)),(9,(-703)),(10,(-4669)),(10,(-2621))] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node286
  · exact node7
  · exact node287
  · exact node288
  · exact node289
  · exact node290
  · exact node291
  · exact node292
  · exact node293
  · exact node294
  · exact node295
  · exact node296
  · exact node297
  · exact node298

private theorem node300 : table 2 4 27=true := by
  decide +kernel

private theorem node301 : table 1 5 33=true := by
  decide +kernel

private theorem node302 : table 1 6 (-61)=true := by
  decide +kernel

private theorem node303 : table 1 6 67=true := by
  decide +kernel

private theorem node304 : table 1 7 (-119)=true := by
  decide +kernel

private theorem node305 : table 1 7 137=true := by
  decide +kernel

private theorem node306 : table 1 8 (-229)=true := by
  decide +kernel

private theorem node307 : table 1 8 283=true := by
  decide +kernel

private theorem node308 : table 1 9 (-431)=true := by
  decide +kernel

private theorem node309 : table 1 9 593=true := by
  decide +kernel

private theorem node310 : table 1 10 (-781)=true := by
  decide +kernel

private theorem node311 : table 1 10 1267=true := by
  decide +kernel

private theorem node312 : table 1 11 (-1319)=true := by
  decide +kernel

private theorem node313 : table 1 11 2777=true := by
  decide +kernel

private theorem node314 : table 1 12 (-1909)=true := by
  decide +kernel

private theorem node315 : table 1 12 6283=true := by
  decide +kernel

private theorem node316 : table 1 13 (-1631)=true := by
  decide +kernel

private theorem node317 : table 1 13 14753=true := by
  decide +kernel

private theorem node318 : table 1 14 3299=true := by
  decide +kernel

private theorem node319 : table 1 14 36067=true := by
  decide +kernel

private theorem node320 : table 1 15 26281=true := by
  decide +kernel

private theorem node321 : table 1 15 91817=true := by
  decide +kernel

private theorem node322 : table 1 16 111611=true := by
  decide +kernel

private theorem node323 : table 1 16 242683=true := by
  decide +kernel

private theorem node324 : table 2 5 1=true := by
  apply combine 1 5 1 [(5,(-31)),(5,33),(6,(-61)),(6,67),(7,(-119)),(7,137),(8,(-229)),(8,283),(9,(-431)),(9,593),(10,(-781)),(10,1267),(11,(-1319)),(11,2777),(12,(-1909)),(12,6283),(13,(-1631)),(13,14753),(14,3299),(14,36067),(15,26281),(15,91817),(16,111611),(16,242683)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node182
  · exact node301
  · exact node302
  · exact node303
  · exact node304
  · exact node305
  · exact node306
  · exact node307
  · exact node308
  · exact node309
  · exact node310
  · exact node311
  · exact node312
  · exact node313
  · exact node314
  · exact node315
  · exact node316
  · exact node317
  · exact node318
  · exact node319
  · exact node320
  · exact node321
  · exact node322
  · exact node323

private theorem node325 : table 2 5 65=true := by
  decide +kernel

private theorem node326 : table 1 6 (-29)=true := by
  decide +kernel

private theorem node327 : table 1 6 99=true := by
  decide +kernel

private theorem node328 : table 1 7 (-23)=true := by
  decide +kernel

private theorem node329 : table 1 7 233=true := by
  decide +kernel

private theorem node330 : table 1 8 59=true := by
  decide +kernel

private theorem node331 : table 1 8 571=true := by
  decide +kernel

private theorem node332 : table 1 9 433=true := by
  decide +kernel

private theorem node333 : table 1 9 1457=true := by
  decide +kernel

private theorem node334 : table 1 10 1811=true := by
  decide +kernel

private theorem node335 : table 1 10 3859=true := by
  decide +kernel

private theorem node336 : table 2 6 35=true := by
  apply combine 1 6 35 [(6,(-29)),(6,99),(7,(-23)),(7,233),(8,59),(8,571),(9,433),(9,1457),(10,1811),(10,3859)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node326
  · exact node327
  · exact node328
  · exact node329
  · exact node330
  · exact node331
  · exact node332
  · exact node333
  · exact node334
  · exact node335

private theorem node337 : table 2 6 163=true := by
  decide +kernel

private theorem node338 : table 2 7 169=true := by
  decide +kernel

private theorem node339 : table 2 7 425=true := by
  decide +kernel

private theorem node340 : table 2 8 635=true := by
  decide +kernel

private theorem node341 : table 2 8 1147=true := by
  decide +kernel

private theorem node342 : table 2 9 2161=true := by
  decide +kernel

private theorem node343 : table 2 9 3185=true := by
  decide +kernel

private theorem node344 : table 3 4 11=true := by
  apply combine 2 4 11 [(4,(-5)),(4,27),(5,1),(5,65),(6,35),(6,163),(7,169),(7,425),(8,635),(8,1147),(9,2161),(9,3185)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node299
  · exact node300
  · exact node324
  · exact node325
  · exact node336
  · exact node337
  · exact node338
  · exact node339
  · exact node340
  · exact node341
  · exact node342
  · exact node343

private theorem node345 : table 3 4 43=true := by
  decide +kernel

private theorem node346 : table 1 5 (-15)=true := by
  decide +kernel

private theorem node347 : table 1 6 (-13)=true := by
  decide +kernel

private theorem node348 : table 1 6 115=true := by
  decide +kernel

private theorem node349 : table 1 7 25=true := by
  decide +kernel

private theorem node350 : table 1 7 281=true := by
  decide +kernel

private theorem node351 : table 1 8 203=true := by
  decide +kernel

private theorem node352 : table 1 8 715=true := by
  decide +kernel

private theorem node353 : table 1 9 865=true := by
  decide +kernel

private theorem node354 : table 1 9 1889=true := by
  decide +kernel

private theorem node355 : table 2 5 17=true := by
  apply combine 1 5 17 [(5,(-15)),(5,49),(6,(-13)),(6,115),(7,25),(7,281),(8,203),(8,715),(9,865),(9,1889)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node346
  · exact node9
  · exact node347
  · exact node348
  · exact node349
  · exact node350
  · exact node351
  · exact node352
  · exact node353
  · exact node354

private theorem node356 : table 2 5 81=true := by
  decide +kernel

private theorem node357 : table 2 6 83=true := by
  decide +kernel

private theorem node358 : table 2 6 211=true := by
  decide +kernel

private theorem node359 : table 2 7 313=true := by
  decide +kernel

private theorem node360 : table 2 7 569=true := by
  decide +kernel

private theorem node361 : table 2 8 1067=true := by
  decide +kernel

private theorem node362 : table 2 8 1579=true := by
  decide +kernel

private theorem node363 : table 3 5 49=true := by
  apply combine 2 5 49 [(5,17),(5,81),(6,83),(6,211),(7,313),(7,569),(8,1067),(8,1579)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node355
  · exact node356
  · exact node357
  · exact node358
  · exact node359
  · exact node360
  · exact node361
  · exact node362

private theorem node364 : table 3 5 113=true := by
  decide +kernel

private theorem node365 : table 3 6 179=true := by
  decide +kernel

private theorem node366 : table 3 6 307=true := by
  decide +kernel

private theorem node367 : table 3 7 601=true := by
  decide +kernel

private theorem node368 : table 3 7 857=true := by
  decide +kernel

private theorem node369 : table 4 1 1=true := by
  apply combine 3 1 1 [(1,(-1)),(1,3),(2,(-1)),(2,7),(3,1),(3,17),(4,11),(4,43),(5,49),(5,113),(6,179),(6,307),(7,601),(7,857)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node91
  · exact node92
  · exact node169
  · exact node177
  · exact node279
  · exact node285
  · exact node344
  · exact node345
  · exact node363
  · exact node364
  · exact node365
  · exact node366
  · exact node367
  · exact node368

private theorem node370 : table 3 1 7=true := by
  decide +kernel

private theorem node371 : table 3 2 11=true := by
  decide +kernel

private theorem node372 : table 3 2 19=true := by
  decide +kernel

private theorem node373 : table 3 3 37=true := by
  decide +kernel

private theorem node374 : table 3 3 53=true := by
  decide +kernel

private theorem node375 : table 4 1 5=true := by
  apply combine 3 1 5 [(1,3),(1,7),(2,11),(2,19),(3,37),(3,53)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node92
  · exact node370
  · exact node371
  · exact node372
  · exact node373
  · exact node374

private theorem node376 : table 1 2 (-7)=true := by
  decide +kernel

private theorem node377 : table 1 2 1=true := by
  decide +kernel

private theorem node378 : table 1 3 (-17)=true := by
  decide +kernel

private theorem node379 : table 1 3 (-1)=true := by
  decide +kernel

private theorem node380 : table 1 4 (-43)=true := by
  decide +kernel

private theorem node381 : table 1 4 (-11)=true := by
  decide +kernel

private theorem node382 : table 1 5 (-113)=true := by
  decide +kernel

private theorem node383 : table 1 5 (-49)=true := by
  decide +kernel

private theorem node384 : table 1 6 (-307)=true := by
  decide +kernel

private theorem node385 : table 1 6 (-179)=true := by
  decide +kernel

private theorem node386 : table 2 2 (-3)=true := by
  apply combine 1 2 (-3) [(2,(-7)),(2,1),(3,(-17)),(3,(-1)),(4,(-43)),(4,(-11)),(5,(-113)),(5,(-49)),(6,(-307)),(6,(-179))] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node376
  · exact node377
  · exact node378
  · exact node379
  · exact node380
  · exact node381
  · exact node382
  · exact node383
  · exact node384
  · exact node385

private theorem node387 : table 1 3 (-13)=true := by
  decide +kernel

private theorem node388 : table 1 3 3=true := by
  decide +kernel

private theorem node389 : table 1 4 (-31)=true := by
  decide +kernel

private theorem node390 : table 1 4 1=true := by
  decide +kernel

private theorem node391 : table 1 5 (-77)=true := by
  decide +kernel

private theorem node392 : table 1 5 (-13)=true := by
  decide +kernel

private theorem node393 : table 1 6 (-199)=true := by
  decide +kernel

private theorem node394 : table 1 6 (-71)=true := by
  decide +kernel

private theorem node395 : table 1 7 (-533)=true := by
  decide +kernel

private theorem node396 : table 1 7 (-277)=true := by
  decide +kernel

private theorem node397 : table 2 3 (-5)=true := by
  apply combine 1 3 (-5) [(3,(-13)),(3,3),(4,(-31)),(4,1),(5,(-77)),(5,(-13)),(6,(-199)),(6,(-71)),(7,(-533)),(7,(-277))] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node387
  · exact node388
  · exact node389
  · exact node390
  · exact node391
  · exact node392
  · exact node393
  · exact node394
  · exact node395
  · exact node396

private theorem node398 : table 2 3 11=true := by
  decide +kernel

private theorem node399 : table 1 4 (-23)=true := by
  decide +kernel

private theorem node400 : table 1 4 9=true := by
  decide +kernel

private theorem node401 : table 1 5 (-53)=true := by
  decide +kernel

private theorem node402 : table 1 5 11=true := by
  decide +kernel

private theorem node403 : table 1 6 (-127)=true := by
  decide +kernel

private theorem node404 : table 1 6 1=true := by
  decide +kernel

private theorem node405 : table 1 7 (-317)=true := by
  decide +kernel

private theorem node406 : table 1 7 (-61)=true := by
  decide +kernel

private theorem node407 : table 1 8 (-823)=true := by
  decide +kernel

private theorem node408 : table 1 8 (-311)=true := by
  decide +kernel

private theorem node409 : table 1 9 (-2213)=true := by
  decide +kernel

private theorem node410 : table 1 9 (-1189)=true := by
  decide +kernel

private theorem node411 : table 2 4 (-7)=true := by
  apply combine 1 4 (-7) [(4,(-23)),(4,9),(5,(-53)),(5,11),(6,(-127)),(6,1),(7,(-317)),(7,(-61)),(8,(-823)),(8,(-311)),(9,(-2213)),(9,(-1189))] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node399
  · exact node400
  · exact node401
  · exact node402
  · exact node403
  · exact node404
  · exact node405
  · exact node406
  · exact node407
  · exact node408
  · exact node409
  · exact node410

private theorem node412 : table 2 4 25=true := by
  decide +kernel

private theorem node413 : table 1 5 (-37)=true := by
  decide +kernel

private theorem node414 : table 1 5 27=true := by
  decide +kernel

private theorem node415 : table 1 6 (-79)=true := by
  decide +kernel

private theorem node416 : table 1 6 49=true := by
  decide +kernel

private theorem node417 : table 1 7 (-173)=true := by
  decide +kernel

private theorem node418 : table 1 7 83=true := by
  decide +kernel

private theorem node419 : table 1 8 (-391)=true := by
  decide +kernel

private theorem node420 : table 1 8 121=true := by
  decide +kernel

private theorem node421 : table 1 9 (-917)=true := by
  decide +kernel

private theorem node422 : table 1 9 107=true := by
  decide +kernel

private theorem node423 : table 1 10 (-2239)=true := by
  decide +kernel

private theorem node424 : table 1 10 (-191)=true := by
  decide +kernel

private theorem node425 : table 1 11 (-5693)=true := by
  decide +kernel

private theorem node426 : table 1 11 (-1597)=true := by
  decide +kernel

private theorem node427 : table 1 12 (-15031)=true := by
  decide +kernel

private theorem node428 : table 1 12 (-6839)=true := by
  decide +kernel

private theorem node429 : table 2 5 (-5)=true := by
  apply combine 1 5 (-5) [(5,(-37)),(5,27),(6,(-79)),(6,49),(7,(-173)),(7,83),(8,(-391)),(8,121),(9,(-917)),(9,107),(10,(-2239)),(10,(-191)),(11,(-5693)),(11,(-1597)),(12,(-15031)),(12,(-6839))] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node413
  · exact node414
  · exact node415
  · exact node416
  · exact node417
  · exact node418
  · exact node419
  · exact node420
  · exact node421
  · exact node422
  · exact node423
  · exact node424
  · exact node425
  · exact node426
  · exact node427
  · exact node428

private theorem node430 : table 2 5 59=true := by
  decide +kernel

private theorem node431 : table 1 6 (-47)=true := by
  decide +kernel

private theorem node432 : table 1 6 81=true := by
  decide +kernel

private theorem node433 : table 1 7 (-77)=true := by
  decide +kernel

private theorem node434 : table 1 7 179=true := by
  decide +kernel

private theorem node435 : table 1 8 (-103)=true := by
  decide +kernel

private theorem node436 : table 1 8 409=true := by
  decide +kernel

private theorem node437 : table 1 9 (-53)=true := by
  decide +kernel

private theorem node438 : table 1 9 971=true := by
  decide +kernel

private theorem node439 : table 1 10 353=true := by
  decide +kernel

private theorem node440 : table 1 10 2401=true := by
  decide +kernel

private theorem node441 : table 1 11 2083=true := by
  decide +kernel

private theorem node442 : table 1 11 6179=true := by
  decide +kernel

private theorem node443 : table 1 12 8297=true := by
  decide +kernel

private theorem node444 : table 1 12 16489=true := by
  decide +kernel

private theorem node445 : table 2 6 17=true := by
  apply combine 1 6 17 [(6,(-47)),(6,81),(7,(-77)),(7,179),(8,(-103)),(8,409),(9,(-53)),(9,971),(10,353),(10,2401),(11,2083),(11,6179),(12,8297),(12,16489)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node431
  · exact node432
  · exact node433
  · exact node434
  · exact node435
  · exact node436
  · exact node437
  · exact node438
  · exact node439
  · exact node440
  · exact node441
  · exact node442
  · exact node443
  · exact node444

private theorem node446 : table 2 6 145=true := by
  decide +kernel

private theorem node447 : table 1 7 (-13)=true := by
  decide +kernel

private theorem node448 : table 1 7 243=true := by
  decide +kernel

private theorem node449 : table 1 8 89=true := by
  decide +kernel

private theorem node450 : table 1 8 601=true := by
  decide +kernel

private theorem node451 : table 1 9 523=true := by
  decide +kernel

private theorem node452 : table 1 9 1547=true := by
  decide +kernel

private theorem node453 : table 1 10 2081=true := by
  decide +kernel

private theorem node454 : table 1 10 4129=true := by
  decide +kernel

private theorem node455 : table 2 7 115=true := by
  apply combine 1 7 115 [(7,(-13)),(7,243),(8,89),(8,601),(9,523),(9,1547),(10,2081),(10,4129)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node447
  · exact node448
  · exact node449
  · exact node450
  · exact node451
  · exact node452
  · exact node453
  · exact node454

private theorem node456 : table 2 7 371=true := by
  decide +kernel

private theorem node457 : table 2 8 473=true := by
  decide +kernel

private theorem node458 : table 2 8 985=true := by
  decide +kernel

private theorem node459 : table 2 9 1675=true := by
  decide +kernel

private theorem node460 : table 2 9 2699=true := by
  decide +kernel

private theorem node461 : table 3 2 1=true := by
  apply combine 2 2 1 [(2,(-3)),(2,5),(3,(-5)),(3,11),(4,(-7)),(4,25),(5,(-5)),(5,59),(6,17),(6,145),(7,115),(7,371),(8,473),(8,985),(9,1675),(9,2699)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node386
  · exact node15
  · exact node397
  · exact node398
  · exact node411
  · exact node412
  · exact node429
  · exact node430
  · exact node445
  · exact node446
  · exact node455
  · exact node456
  · exact node457
  · exact node458
  · exact node459
  · exact node460

private theorem node462 : table 3 2 9=true := by
  apply combine 2 2 9 [(2,5),(2,13),(3,19),(3,35),(4,65),(4,97)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node15
  · exact node16
  · exact node17
  · exact node18
  · exact node19
  · exact node20

private theorem node463 : table 2 3 15=true := by
  decide +kernel

private theorem node464 : table 1 4 21=true := by
  decide +kernel

private theorem node465 : table 1 5 (-17)=true := by
  decide +kernel

private theorem node466 : table 1 5 47=true := by
  decide +kernel

private theorem node467 : table 1 6 (-19)=true := by
  decide +kernel

private theorem node468 : table 1 6 109=true := by
  decide +kernel

private theorem node469 : table 1 7 7=true := by
  decide +kernel

private theorem node470 : table 1 7 263=true := by
  decide +kernel

private theorem node471 : table 1 8 149=true := by
  decide +kernel

private theorem node472 : table 1 8 661=true := by
  decide +kernel

private theorem node473 : table 1 9 703=true := by
  decide +kernel

private theorem node474 : table 1 9 1727=true := by
  decide +kernel

private theorem node475 : table 1 10 2621=true := by
  decide +kernel

private theorem node476 : table 1 10 4669=true := by
  decide +kernel

private theorem node477 : table 2 4 5=true := by
  apply combine 1 4 5 [(4,(-11)),(4,21),(5,(-17)),(5,47),(6,(-19)),(6,109),(7,7),(7,263),(8,149),(8,661),(9,703),(9,1727),(10,2621),(10,4669)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node381
  · exact node464
  · exact node465
  · exact node466
  · exact node467
  · exact node468
  · exact node469
  · exact node470
  · exact node471
  · exact node472
  · exact node473
  · exact node474
  · exact node475
  · exact node476

private theorem node478 : table 2 4 37=true := by
  decide +kernel

private theorem node479 : table 1 5 63=true := by
  decide +kernel

private theorem node480 : table 1 6 29=true := by
  decide +kernel

private theorem node481 : table 1 6 157=true := by
  decide +kernel

private theorem node482 : table 1 7 151=true := by
  decide +kernel

private theorem node483 : table 1 7 407=true := by
  decide +kernel

private theorem node484 : table 1 8 581=true := by
  decide +kernel

private theorem node485 : table 1 8 1093=true := by
  decide +kernel

private theorem node486 : table 2 5 31=true := by
  apply combine 1 5 31 [(5,(-1)),(5,63),(6,29),(6,157),(7,151),(7,407),(8,581),(8,1093)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node77
  · exact node479
  · exact node480
  · exact node481
  · exact node482
  · exact node483
  · exact node484
  · exact node485

private theorem node487 : table 2 5 95=true := by
  decide +kernel

private theorem node488 : table 2 6 125=true := by
  decide +kernel

private theorem node489 : table 2 6 253=true := by
  decide +kernel

private theorem node490 : table 2 7 439=true := by
  decide +kernel

private theorem node491 : table 2 7 695=true := by
  decide +kernel

private theorem node492 : table 3 3 7=true := by
  apply combine 2 3 7 [(3,(-1)),(3,15),(4,5),(4,37),(5,31),(5,95),(6,125),(6,253),(7,439),(7,695)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node72
  · exact node463
  · exact node477
  · exact node478
  · exact node486
  · exact node487
  · exact node488
  · exact node489
  · exact node490
  · exact node491

private theorem node493 : table 3 3 23=true := by
  decide +kernel

private theorem node494 : table 1 4 (-3)=true := by
  decide +kernel

private theorem node495 : table 1 4 29=true := by
  decide +kernel

private theorem node496 : table 1 5 7=true := by
  decide +kernel

private theorem node497 : table 1 5 71=true := by
  decide +kernel

private theorem node498 : table 1 6 53=true := by
  decide +kernel

private theorem node499 : table 1 6 181=true := by
  decide +kernel

private theorem node500 : table 1 7 223=true := by
  decide +kernel

private theorem node501 : table 1 7 479=true := by
  decide +kernel

private theorem node502 : table 2 4 13=true := by
  apply combine 1 4 13 [(4,(-3)),(4,29),(5,7),(5,71),(6,53),(6,181),(7,223),(7,479)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node494
  · exact node495
  · exact node496
  · exact node497
  · exact node498
  · exact node499
  · exact node500
  · exact node501

private theorem node503 : table 2 4 45=true := by
  decide +kernel

private theorem node504 : table 2 5 55=true := by
  decide +kernel

private theorem node505 : table 2 5 119=true := by
  decide +kernel

private theorem node506 : table 2 6 197=true := by
  decide +kernel

private theorem node507 : table 2 6 325=true := by
  decide +kernel

private theorem node508 : table 3 4 29=true := by
  apply combine 2 4 29 [(4,13),(4,45),(5,55),(5,119),(6,197),(6,325)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node502
  · exact node503
  · exact node504
  · exact node505
  · exact node506
  · exact node507

private theorem node509 : table 3 4 61=true := by
  decide +kernel

private theorem node510 : table 3 5 103=true := by
  decide +kernel

private theorem node511 : table 3 5 167=true := by
  decide +kernel

private theorem node512 : table 3 6 341=true := by
  decide +kernel

private theorem node513 : table 3 6 469=true := by
  decide +kernel

private theorem node514 : table 4 2 5=true := by
  apply combine 3 2 5 [(2,1),(2,9),(3,7),(3,23),(4,29),(4,61),(5,103),(5,167),(6,341),(6,469)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node461
  · exact node462
  · exact node492
  · exact node493
  · exact node508
  · exact node509
  · exact node510
  · exact node511
  · exact node512
  · exact node513

private theorem node515 : table 3 2 17=true := by
  decide +kernel

private theorem node516 : table 3 3 31=true := by
  decide +kernel

private theorem node517 : table 3 3 47=true := by
  decide +kernel

private theorem node518 : table 3 4 101=true := by
  decide +kernel

private theorem node519 : table 3 4 133=true := by
  decide +kernel

private theorem node520 : table 4 2 13=true := by
  apply combine 3 2 13 [(2,9),(2,17),(3,31),(3,47),(4,101),(4,133)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node462
  · exact node515
  · exact node516
  · exact node517
  · exact node518
  · exact node519

private theorem node521 : table 2 3 3=true := by
  apply combine 1 3 3 [(3,(-5)),(3,11),(4,(-7)),(4,25),(5,(-5)),(5,59),(6,17),(6,145),(7,115),(7,371),(8,473),(8,985)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node40
  · exact node41
  · exact node42
  · exact node43
  · exact node44
  · exact node45
  · exact node46
  · exact node47
  · exact node48
  · exact node49
  · exact node50
  · exact node51

private theorem node522 : table 2 4 17=true := by
  decide +kernel

private theorem node523 : table 2 4 49=true := by
  decide +kernel

private theorem node524 : table 2 5 67=true := by
  decide +kernel

private theorem node525 : table 2 5 131=true := by
  decide +kernel

private theorem node526 : table 2 6 233=true := by
  decide +kernel

private theorem node527 : table 2 6 361=true := by
  decide +kernel

private theorem node528 : table 3 3 11=true := by
  apply combine 2 3 11 [(3,3),(3,19),(4,17),(4,49),(5,67),(5,131),(6,233),(6,361)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node521
  · exact node17
  · exact node522
  · exact node523
  · exact node524
  · exact node525
  · exact node526
  · exact node527

private theorem node529 : table 3 3 27=true := by
  decide +kernel

private theorem node530 : table 3 4 41=true := by
  decide +kernel

private theorem node531 : table 3 4 73=true := by
  decide +kernel

private theorem node532 : table 3 5 139=true := by
  decide +kernel

private theorem node533 : table 3 5 203=true := by
  decide +kernel

private theorem node534 : table 4 3 19=true := by
  apply combine 3 3 19 [(3,11),(3,27),(4,41),(4,73),(5,139),(5,203)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · exact node528
  · exact node529
  · exact node530
  · exact node531
  · exact node532
  · exact node533

private theorem node535 : table 4 3 35=true := by
  decide +kernel

private theorem node536 : table 4 4 65=true := by
  decide +kernel

private theorem node537 : table 4 4 97=true := by
  decide +kernel

private theorem node538 : table 4 5 211=true := by
  decide +kernel

private theorem node539 : table 4 5 275=true := by
  decide +kernel

private theorem node540 : table 5 0 1=true := by
  apply combine 4 0 1 [(0,2),(1,1),(1,5),(2,5),(2,13),(3,19),(3,35),(4,65),(4,97),(5,211),(5,275)] (by decide +kernel)
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact node35
  · exact node369
  · exact node375
  · exact node514
  · exact node520
  · exact node534
  · exact node535
  · exact node536
  · exact node537
  · exact node538
  · exact node539

theorem root : table 5 0 1=true := node540

end Erdos41.PowerGapCertificate
#print axioms Erdos41.PowerGapCertificate.root
