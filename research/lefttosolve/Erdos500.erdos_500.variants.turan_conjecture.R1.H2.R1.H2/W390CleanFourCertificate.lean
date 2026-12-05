import W390CleanFourCNF

/-! Generated from the checked unit and split certificate on eleven indexed vertices. -/

namespace W390CleanFour

open W390CNF

private def origins : Array Origin := #[
  .trace 0 0,
  .trace 1 0,
  .trace 2 0,
  .trace 3 0,
  .trace 0 1,
  .trace 1 1,
  .trace 2 1,
  .trace 3 1,
  .trace 0 2,
  .trace 1 2,
  .trace 2 2,
  .trace 3 2,
  .trace 0 3,
  .trace 1 3,
  .trace 2 3,
  .trace 3 3,
  .trace 0 4,
  .trace 1 4,
  .trace 2 4,
  .trace 3 4,
  .trace 0 5,
  .trace 1 5,
  .trace 2 5,
  .trace 3 5,
  .quartet 0 1 2 3 0,
  .quartet 0 1 2 3 1,
  .quartet 0 1 2 3 2,
  .quartet 0 1 2 3 3,
  .quartet 0 1 2 3 4,
  .quartet 0 1 2 4 0,
  .quartet 0 1 2 4 1,
  .quartet 0 1 2 4 2,
  .quartet 0 1 2 4 3,
  .quartet 0 1 2 5 0,
  .quartet 0 1 2 6 2,
  .quartet 0 1 2 7 3,
  .quartet 0 1 2 8 2,
  .quartet 0 1 2 9 3,
  .quartet 0 1 2 10 1,
  .quartet 0 1 3 4 0,
  .quartet 0 1 3 4 1,
  .quartet 0 1 3 4 2,
  .quartet 0 1 3 4 3,
  .quartet 0 1 3 5 2,
  .quartet 0 1 3 6 0,
  .quartet 0 1 3 7 3,
  .quartet 0 1 3 8 2,
  .quartet 0 1 3 9 1,
  .quartet 0 1 3 9 4,
  .quartet 0 1 3 10 3,
  .quartet 0 1 4 5 2,
  .quartet 0 1 4 6 2,
  .quartet 0 1 4 7 1,
  .quartet 0 1 4 7 4,
  .quartet 0 1 4 8 0,
  .quartet 0 1 4 9 3,
  .quartet 0 1 4 10 3,
  .quartet 0 1 5 6 0,
  .quartet 0 1 5 7 1,
  .quartet 0 1 5 8 0,
  .quartet 0 1 5 9 1,
  .quartet 0 1 6 7 1,
  .quartet 0 1 6 8 0,
  .quartet 0 1 6 9 1,
  .quartet 0 1 7 8 2,
  .quartet 0 1 7 9 3,
  .quartet 0 1 7 9 4,
  .quartet 0 1 7 10 3,
  .quartet 0 1 7 10 4,
  .quartet 0 1 8 9 1,
  .quartet 0 1 9 10 3,
  .quartet 0 1 9 10 4,
  .quartet 0 2 3 4 0,
  .quartet 0 2 3 4 1,
  .quartet 0 2 3 4 2,
  .quartet 0 2 3 4 3,
  .quartet 0 2 3 5 2,
  .quartet 0 2 3 6 3,
  .quartet 0 2 3 7 0,
  .quartet 0 2 3 8 1,
  .quartet 0 2 3 9 2,
  .quartet 0 2 3 10 3,
  .quartet 0 2 4 5 2,
  .quartet 0 2 4 6 1,
  .quartet 0 2 4 6 4,
  .quartet 0 2 4 7 2,
  .quartet 0 2 4 8 3,
  .quartet 0 2 4 9 0,
  .quartet 0 2 4 10 3,
  .quartet 0 2 5 6 1,
  .quartet 0 2 5 7 0,
  .quartet 0 2 5 8 1,
  .quartet 0 2 5 9 0,
  .quartet 0 2 6 7 2,
  .quartet 0 2 6 8 3,
  .quartet 0 2 6 8 4,
  .quartet 0 2 6 9 2,
  .quartet 0 2 6 10 3,
  .quartet 0 2 6 10 4,
  .quartet 0 2 7 8 1,
  .quartet 0 2 7 9 0,
  .quartet 0 2 7 10 1,
  .quartet 0 2 8 9 2,
  .quartet 0 2 8 10 3,
  .quartet 0 2 8 10 4,
  .quartet 0 2 9 10 1,
  .quartet 0 3 4 5 1,
  .quartet 0 3 4 5 4,
  .quartet 0 3 4 6 2,
  .quartet 0 3 4 7 2,
  .quartet 0 3 4 8 3,
  .quartet 0 3 4 9 3,
  .quartet 0 3 4 10 0,
  .quartet 0 3 5 6 2,
  .quartet 0 3 5 7 2,
  .quartet 0 3 5 8 3,
  .quartet 0 3 5 8 4,
  .quartet 0 3 5 9 3,
  .quartet 0 3 6 7 0,
  .quartet 0 3 6 8 1,
  .quartet 0 3 6 9 1,
  .quartet 0 3 6 10 0,
  .quartet 0 3 7 8 1,
  .quartet 0 3 7 9 1,
  .quartet 0 3 7 10 0,
  .quartet 0 3 8 9 3,
  .quartet 0 3 8 9 4,
  .quartet 0 3 8 10 2,
  .quartet 0 3 9 10 2,
  .quartet 0 4 5 6 3,
  .quartet 0 4 5 6 4,
  .quartet 0 4 5 7 3,
  .quartet 0 4 5 7 4,
  .quartet 0 4 5 8 2,
  .quartet 0 4 5 9 2,
  .quartet 0 4 6 7 3,
  .quartet 0 4 6 7 4,
  .quartet 0 4 6 8 2,
  .quartet 0 4 6 9 2,
  .quartet 0 4 6 10 2,
  .quartet 0 4 7 8 2,
  .quartet 0 4 7 9 2,
  .quartet 0 4 7 10 2,
  .quartet 0 4 8 9 0,
  .quartet 0 4 8 10 0,
  .quartet 0 4 9 10 0,
  .quartet 0 5 6 7 0,
  .quartet 0 5 6 7 1,
  .quartet 0 5 6 7 2,
  .quartet 0 5 6 7 3,
  .quartet 0 5 6 8 0,
  .quartet 0 5 6 8 1,
  .quartet 0 5 6 8 2,
  .quartet 0 5 6 8 3,
  .quartet 0 5 6 9 0,
  .quartet 0 5 7 8 0,
  .quartet 0 5 7 8 3,
  .quartet 0 5 7 9 0,
  .quartet 0 5 7 9 2,
  .quartet 0 5 7 9 3,
  .quartet 0 5 8 9 0,
  .quartet 0 5 8 9 2,
  .quartet 0 5 8 9 3,
  .quartet 0 6 7 8 0,
  .quartet 0 6 7 8 3,
  .quartet 0 6 7 9 2,
  .quartet 0 6 7 9 3,
  .quartet 0 6 8 9 0,
  .quartet 0 6 8 9 2,
  .quartet 0 6 8 9 3,
  .quartet 0 7 8 9 0,
  .quartet 0 7 8 9 1,
  .quartet 1 2 3 4 0,
  .quartet 1 2 3 4 2,
  .quartet 1 2 3 4 3,
  .quartet 1 2 3 5 3,
  .quartet 1 2 3 5 4,
  .quartet 1 2 3 6 2,
  .quartet 1 2 3 6 4,
  .quartet 1 2 3 7 2,
  .quartet 1 2 3 7 3,
  .quartet 1 2 3 8 0,
  .quartet 1 2 3 8 4,
  .quartet 1 2 3 9 0,
  .quartet 1 2 3 9 3,
  .quartet 1 2 3 9 4,
  .quartet 1 2 3 10 0,
  .quartet 1 2 4 5 0,
  .quartet 1 2 4 5 3,
  .quartet 1 2 4 5 4,
  .quartet 1 2 4 6 0,
  .quartet 1 2 4 6 3,
  .quartet 1 2 4 6 4,
  .quartet 1 2 4 7 0,
  .quartet 1 2 4 7 3,
  .quartet 1 2 4 7 4,
  .quartet 1 2 4 8 2,
  .quartet 1 2 4 8 4,
  .quartet 1 2 4 9 2,
  .quartet 1 2 4 9 3,
  .quartet 1 2 4 10 0,
  .quartet 1 2 5 6 0,
  .quartet 1 2 5 6 2,
  .quartet 1 2 5 6 4,
  .quartet 1 2 5 7 0,
  .quartet 1 2 5 7 2,
  .quartet 1 2 5 7 3,
  .quartet 1 2 5 8 0,
  .quartet 1 2 5 8 2,
  .quartet 1 2 5 8 4,
  .quartet 1 2 5 9 0,
  .quartet 1 2 5 9 2,
  .quartet 1 2 5 9 3,
  .quartet 1 2 6 7 0,
  .quartet 1 2 6 7 1,
  .quartet 1 2 6 7 4,
  .quartet 1 2 6 8 3,
  .quartet 1 2 6 8 4,
  .quartet 1 2 6 9 0,
  .quartet 1 2 6 9 4,
  .quartet 1 2 6 10 2,
  .quartet 1 2 7 8 0,
  .quartet 1 2 7 8 3,
  .quartet 1 2 7 9 3,
  .quartet 1 2 7 9 4,
  .quartet 1 2 8 9 0,
  .quartet 1 2 8 10 2,
  .quartet 1 3 4 5 0,
  .quartet 1 3 4 5 3,
  .quartet 1 3 4 5 4,
  .quartet 1 3 4 6 2,
  .quartet 1 3 4 6 3,
  .quartet 1 3 4 6 4,
  .quartet 1 3 4 7 0,
  .quartet 1 3 4 7 3,
  .quartet 1 3 4 7 4,
  .quartet 1 3 4 8 2,
  .quartet 1 3 4 8 4,
  .quartet 1 3 4 9 0,
  .quartet 1 3 4 9 2,
  .quartet 1 3 4 10 2,
  .quartet 1 3 4 10 3,
  .quartet 1 3 5 6 0,
  .quartet 1 3 5 6 1,
  .quartet 1 3 5 6 4,
  .quartet 1 3 5 7 0,
  .quartet 1 3 5 7 2,
  .quartet 1 3 5 7 4,
  .quartet 1 3 5 8 1,
  .quartet 1 3 5 8 3,
  .quartet 1 3 5 8 4,
  .quartet 1 3 5 9 0,
  .quartet 1 3 6 7 0,
  .quartet 1 3 6 7 2,
  .quartet 1 3 6 7 3,
  .quartet 1 3 6 8 0,
  .quartet 1 3 6 8 2,
  .quartet 1 3 6 8 4,
  .quartet 1 3 6 9 2,
  .quartet 1 3 7 8 0,
  .quartet 1 3 7 8 2,
  .quartet 1 3 7 9 0,
  .quartet 1 3 7 10 3,
  .quartet 1 3 8 9 0,
  .quartet 1 3 8 9 2,
  .quartet 1 3 8 10 0,
  .quartet 1 4 5 6 4,
  .quartet 1 4 5 7 0,
  .quartet 1 4 5 8 1,
  .quartet 1 4 5 8 4,
  .quartet 1 4 5 9 0,
  .quartet 1 4 6 7 0,
  .quartet 1 4 6 8 1,
  .quartet 1 4 6 8 4,
  .quartet 1 4 6 9 0,
  .quartet 1 4 6 10 0,
  .quartet 1 4 7 8 1,
  .quartet 1 4 7 9 0,
  .quartet 1 4 8 9 2,
  .quartet 1 4 8 9 3,
  .quartet 1 4 9 10 3,
  .quartet 1 5 6 7 0,
  .quartet 1 5 6 7 2,
  .quartet 1 5 6 7 3,
  .quartet 1 5 6 8 0,
  .quartet 1 5 6 8 1,
  .quartet 1 5 6 8 4,
  .quartet 1 5 6 9 2,
  .quartet 1 5 6 9 3,
  .quartet 1 5 7 8 0,
  .quartet 1 5 7 8 1,
  .quartet 1 5 7 8 3,
  .quartet 1 5 7 8 4,
  .quartet 1 5 7 9 0,
  .quartet 1 5 7 9 2,
  .quartet 1 5 7 9 3,
  .quartet 1 5 8 9 0,
  .quartet 1 5 8 9 2,
  .quartet 1 5 8 9 3,
  .quartet 1 6 7 8 0,
  .quartet 1 6 7 8 1,
  .quartet 1 6 7 8 2,
  .quartet 1 6 7 8 3,
  .quartet 1 6 7 8 4,
  .quartet 1 6 7 9 0,
  .quartet 2 3 4 5 0,
  .quartet 2 3 4 5 4,
  .quartet 2 3 4 6 0,
  .quartet 2 3 4 7 3,
  .quartet 2 3 4 7 4,
  .quartet 2 3 4 8 0,
  .quartet 2 3 4 8 2,
  .quartet 2 3 4 9 2,
  .quartet 2 3 4 9 4,
  .quartet 2 3 4 10 2,
  .quartet 2 3 4 10 3,
  .quartet 2 3 5 6 0,
  .quartet 2 3 5 6 1,
  .quartet 2 3 5 7 1,
  .quartet 2 3 5 7 4,
  .quartet 2 3 5 8 0,
  .quartet 2 3 5 8 2,
  .quartet 2 3 5 9 4,
  .quartet 2 3 6 7 0,
  .quartet 2 3 6 7 1,
  .quartet 2 3 6 7 3,
  .quartet 2 3 6 8 0,
  .quartet 2 3 6 9 0,
  .quartet 2 3 6 10 3,
  .quartet 2 3 7 8 2,
  .quartet 2 3 7 9 0,
  .quartet 2 3 7 9 2,
  .quartet 2 3 7 9 4,
  .quartet 2 3 8 9 0,
  .quartet 2 3 8 9 1,
  .quartet 2 3 9 10 0,
  .quartet 2 4 5 6 0,
  .quartet 2 4 5 7 4,
  .quartet 2 4 5 8 0,
  .quartet 2 4 5 8 2,
  .quartet 2 4 5 9 1,
  .quartet 2 4 5 9 4,
  .quartet 2 4 6 7 0,
  .quartet 2 4 6 8 0,
  .quartet 2 4 7 8 0,
  .quartet 2 4 7 9 4,
  .quartet 2 4 7 10 0,
  .quartet 2 4 8 9 1,
  .quartet 2 4 8 10 3,
  .quartet 2 5 6 7 1,
  .quartet 2 5 6 7 3,
  .quartet 2 5 6 8 0,
  .quartet 2 5 6 8 2,
  .quartet 2 5 6 8 3,
  .quartet 2 5 6 9 1,
  .quartet 2 5 6 9 3,
  .quartet 2 5 7 8 0,
  .quartet 2 5 7 8 2,
  .quartet 2 5 7 8 3,
  .quartet 2 5 7 9 3,
  .quartet 2 5 7 9 4,
  .quartet 2 6 7 8 0,
  .quartet 2 6 7 8 2,
  .quartet 2 6 7 8 4,
  .quartet 2 6 7 9 1,
  .quartet 2 6 8 9 0,
  .quartet 2 6 8 9 1,
  .quartet 2 7 8 9 3,
  .quartet 3 4 5 6 0,
  .quartet 3 4 5 7 0,
  .quartet 3 4 5 8 0,
  .quartet 3 4 5 9 0,
  .quartet 3 4 6 7 4,
  .quartet 3 4 6 8 0,
  .quartet 3 4 6 9 0,
  .quartet 3 4 7 8 0,
  .quartet 3 4 7 9 0,
  .quartet 3 4 8 9 3,
  .quartet 3 4 8 9 4,
  .quartet 3 5 6 7 1,
  .quartet 3 5 6 7 2,
  .quartet 3 5 6 8 0,
  .quartet 3 5 6 8 2,
  .quartet 3 5 7 8 2,
  .quartet 3 5 7 9 0,
  .quartet 3 5 7 9 2,
  .quartet 3 6 7 8 0,
  .quartet 3 6 7 8 2,
  .quartet 3 6 7 8 3,
  .quartet 3 6 8 9 0,
  .quartet 4 5 6 8 0,
  .quartet 4 5 6 8 1,
  .quartet 4 5 6 8 2,
  .quartet 4 5 7 8 1,
  .quartet 4 5 7 8 4,
  .quartet 4 5 7 9 3,
  .quartet 4 5 8 9 1,
  .quartet 4 6 7 8 1,
  .quartet 4 6 7 8 4,
  .quartet 4 6 7 9 4,
  .quartet 4 7 8 9 1,
  .quartet 5 6 7 8 1,
  .quartet 5 6 7 9 1,
  .quartet 5 6 8 9 3,
  .quartet 6 7 8 9 0,
  .quartet 6 7 8 9 2]

private def node0 : Cert :=
  .unit 177 (281, true) (
  .unit 202 (303, true) (
  .unit 336 (291, false) (
  .unit 188 (170, false) (
  .unit 229 (159, true) (
  .unit 243 (424, true) (
  .unit 306 (280, true) (
  .conflict 316)))))))

private def node1 : Cert :=
  .unit 62 (195, false) (
  .unit 94 (316, true) (
  .unit 217 (151, true) (
  .unit 272 (558, true) (
  .unit 343 (294, false) (
  .conflict 196)))))

private def node2 : Cert :=
  .unit 116 (63, true) (
  .unit 250 (184, true) (
  .conflict 59))

private def node3 : Cert :=
  .unit 115 (63, false) (
  .unit 133 (547, true) (
  .unit 321 (305, true) (
  .conflict 338)))

private def node4 : Cert :=
  .unit 119 (437, true) (
  .unit 137 (558, true) (
  .unit 373 (415, false) (
  .unit 236 (162, false) (
  .unit 311 (294, true) (
  .split 426 node2 node3)))))

private def node5 : Cert :=
  .unit 178 (281, false) (
  .unit 192 (171, true) (
  .unit 203 (303, false) (
  .unit 231 (413, true) (
  .unit 368 (424, false) (
  .unit 243 (159, false) (
  .unit 317 (280, false) (
  .unit 306 (291, true) (
  .split 74 node1 node4))))))))

private def node6 : Cert :=
  .unit 57 (182, false) (
  .unit 129 (545, true) (
  .split 149 node0 node5))

private def node7 : Cert :=
  .unit 176 (159, true) (
  .unit 318 (425, true) (
  .unit 369 (414, false) (
  .unit 234 (161, true) (
  .unit 245 (183, false) (
  .unit 180 (150, true) (
  .conflict 205))))))

private def node8 : Cert :=
  .unit 59 (184, false) (
  .unit 115 (426, true) (
  .unit 250 (162, true) (
  .unit 268 (547, true) (
  .unit 370 (415, false) (
  .conflict 236)))))

private def node9 : Cert :=
  .unit 95 (74, true) (
  .unit 153 (679, true) (
  .unit 217 (195, true) (
  .conflict 284)))

private def node10 : Cert :=
  .unit 94 (74, false) (
  .unit 119 (437, true) (
  .unit 137 (558, true) (
  .conflict 373)))

private def node11 : Cert :=
  .unit 91 (305, true) (
  .unit 133 (547, true) (
  .unit 338 (294, false) (
  .unit 196 (151, false) (
  .unit 209 (184, true) (
  .unit 311 (415, true) (
  .split 316 node9 node10))))))

private def node12 : Cert :=
  .unit 118 (436, false) (
  .unit 135 (557, true) (
  .unit 254 (194, false) (
  .unit 342 (315, false) (
  .unit 214 (149, false) (
  .unit 192 (171, true) (
  .unit 231 (413, true) (
  .split 63 node8 node11)))))))

private def node13 : Cert :=
  .unit 59 (184, false) (
  .unit 115 (426, true) (
  .unit 250 (162, true) (
  .unit 256 (437, true) (
  .unit 285 (679, true) (
  .conflict 381)))))

private def node14 : Cert :=
  .unit 91 (305, true) (
  .unit 153 (679, true) (
  .conflict 351))

private def node15 : Cert :=
  .unit 62 (195, false) (
  .unit 94 (316, true) (
  .split 63 node13 node14))

private def node16 : Cert :=
  .unit 115 (426, true) (
  .unit 152 (679, true) (
  .conflict 381))

private def node17 : Cert :=
  .unit 164 (811, true) (
  .unit 299 (206, false) (
  .unit 386 (448, false) (
  .conflict 260)))

private def node18 : Cert :=
  .unit 122 (448, true) (
  .unit 140 (569, true) (
  .conflict 375))

private def node19 : Cert :=
  .unit 91 (305, true) (
  .unit 116 (426, false) (
  .unit 133 (547, true) (
  .unit 338 (294, false) (
  .unit 196 (151, false) (
  .unit 209 (184, true) (
  .unit 249 (162, true) (
  .unit 311 (415, true) (
  .unit 373 (413, false) (
  .unit 231 (171, false) (
  .unit 273 (195, true) (
  .split 85 node17 node18)))))))))))

private def node20 : Cert :=
  .unit 119 (437, true) (
  .unit 137 (558, true) (
  .split 63 node16 node19))

private def node21 : Cert :=
  .unit 61 (194, true) (
  .unit 254 (436, true) (
  .split 74 node15 node20))

private def node22 : Cert :=
  .unit 175 (159, false) (
  .unit 229 (170, true) (
  .unit 244 (182, true) (
  .unit 267 (183, false) (
  .unit 306 (291, true) (
  .unit 319 (425, false) (
  .unit 205 (150, false) (
  .unit 246 (161, false) (
  .unit 194 (293, true) (
  .unit 234 (414, true) (
  .split 73 node12 node21))))))))))

private def node23 : Cert :=
  .unit 90 (304, false) (
  .unit 131 (546, true) (
  .split 280 node7 node22))

private def node24 : Cert :=
  .unit 245 (159, false) (
  .unit 253 (194, true) (
  .unit 281 (182, false) (
  .conflict 244)))

private def node25 : Cert :=
  .unit 62 (195, false) (
  .unit 94 (316, true) (
  .unit 217 (151, true) (
  .unit 272 (558, true) (
  .unit 343 (294, false) (
  .conflict 196)))))

private def node26 : Cert :=
  .unit 119 (437, true) (
  .unit 152 (679, true) (
  .conflict 381))

private def node27 : Cert :=
  .unit 115 (426, true) (
  .split 74 node25 node26)

private def node28 : Cert :=
  .unit 94 (316, true) (
  .unit 153 (679, true) (
  .conflict 351))

private def node29 : Cert :=
  .unit 156 (690, true) (
  .unit 289 (206, false) (
  .unit 301 (811, true) (
  .unit 356 (327, false) (
  .conflict 363))))

private def node30 : Cert :=
  .unit 99 (327, true) (
  .unit 140 (569, true) (
  .conflict 344))

private def node31 : Cert :=
  .unit 95 (316, false) (
  .unit 119 (437, true) (
  .unit 137 (558, true) (
  .unit 373 (415, false) (
  .unit 236 (162, false) (
  .unit 257 (195, true) (
  .unit 311 (294, true) (
  .unit 338 (291, false) (
  .unit 188 (170, false) (
  .unit 229 (159, true) (
  .unit 248 (184, true) (
  .split 85 node29 node30)))))))))))

private def node32 : Cert :=
  .unit 91 (305, true) (
  .unit 116 (426, false) (
  .unit 133 (547, true) (
  .split 74 node28 node31)))

private def node33 : Cert :=
  .unit 179 (150, false) (
  .unit 194 (293, true) (
  .unit 206 (304, true) (
  .unit 254 (194, false) (
  .unit 342 (315, false) (
  .unit 214 (149, false) (
  .unit 192 (171, true) (
  .unit 231 (413, true) (
  .split 63 node27 node32))))))))

private def node34 : Cert :=
  .unit 118 (436, false) (
  .unit 135 (557, true) (
  .unit 149 (678, true) (
  .split 161 node24 node33)))

private def node35 : Cert :=
  .unit 196 (294, true) (
  .unit 208 (305, true) (
  .unit 320 (280, false) (
  .unit 343 (558, false) (
  .unit 351 (679, false) (
  .unit 392 (547, false) (
  .unit 175 (159, false) (
  .unit 229 (170, true) (
  .conflict 268))))))))

private def node36 : Cert :=
  .unit 182 (162, true) (
  .unit 217 (149, true) (
  .unit 256 (437, true) (
  .unit 326 (281, false) (
  .conflict 177))))

private def node37 : Cert :=
  .unit 62 (195, false) (
  .unit 94 (316, true) (
  .split 151 node35 node36))

private def node38 : Cert :=
  .unit 119 (437, true) (
  .unit 152 (679, true) (
  .conflict 381))

private def node39 : Cert :=
  .unit 59 (184, false) (
  .unit 115 (426, true) (
  .split 74 node37 node38))

private def node40 : Cert :=
  .unit 94 (316, true) (
  .unit 153 (679, true) (
  .conflict 351))

private def node41 : Cert :=
  .unit 312 (416, true) (
  .unit 331 (449, true) (
  .unit 333 (339, false) (
  .unit 347 (294, false) (
  .unit 371 (548, false) (
  .unit 384 (691, false) (
  .unit 395 (570, false) (
  .unit 400 (569, false) (
  .unit 196 (151, false) (
  .unit 209 (184, true) (
  .unit 276 (206, true) (
  .conflict 289)))))))))))

private def node42 : Cert :=
  .unit 184 (152, true) (
  .unit 211 (185, true) (
  .unit 251 (159, false) (
  .unit 322 (280, true) (
  .conflict 176))))

private def node43 : Cert :=
  .unit 125 (460, true) (
  .unit 143 (581, false) (
  .unit 170 (944, false) (
  .split 284 node41 node42)))

private def node44 : Cert :=
  .unit 211 (185, true) (
  .unit 225 (151, false) (
  .unit 296 (184, false) (
  .conflict 209)))

private def node45 : Cert :=
  .unit 184 (284, true) (
  .unit 223 (150, true) (
  .unit 331 (449, true) (
  .unit 179 (161, true) (
  .conflict 261))))

private def node46 : Cert :=
  .unit 69 (218, true) (
  .unit 102 (339, true) (
  .unit 161 (702, true) (
  .split 152 node44 node45)))

private def node47 : Cert :=
  .unit 65 (207, true) (
  .unit 100 (328, false) (
  .split 97 node43 node46))

private def node48 : Cert :=
  .unit 123 (449, true) (
  .unit 158 (691, true) (
  .conflict 384))

private def node49 : Cert :=
  .unit 92 (306, false) (
  .unit 117 (427, true) (
  .split 86 node47 node48))

private def node50 : Cert :=
  .unit 65 (207, true) (
  .unit 159 (691, true) (
  .conflict 293))

private def node51 : Cert :=
  .unit 270 (170, false) (
  .unit 278 (218, true) (
  .unit 296 (184, false) (
  .unit 229 (159, true) (
  .unit 248 (162, true) (
  .conflict 263)))))

private def node52 : Cert :=
  .unit 239 (416, true) (
  .unit 313 (284, true) (
  .unit 333 (339, false) (
  .unit 347 (294, false) (
  .unit 376 (414, false) (
  .unit 196 (151, false) (
  .unit 234 (161, true) (
  .unit 311 (415, true) (
  .unit 373 (413, false) (
  .unit 180 (150, true) (
  .unit 213 (149, false) (
  .unit 216 (195, false) (
  .unit 231 (171, false) (
  .conflict 273)))))))))))))

private def node53 : Cert :=
  .unit 125 (460, true) (
  .unit 143 (581, false) (
  .unit 162 (702, true) (
  .split 174 node51 node52)))

private def node54 : Cert :=
  .unit 168 (823, true) (
  .unit 171 (944, true) (
  .conflict 404))

private def node55 : Cert :=
  .unit 165 (812, true) (
  .split 97 node53 node54)

private def node56 : Cert :=
  .unit 125 (460, true) (
  .unit 169 (823, true) (
  .conflict 389))

private def node57 : Cert :=
  .unit 177 (281, true) (
  .unit 213 (150, false) (
  .unit 218 (152, false) (
  .unit 224 (328, false) (
  .unit 327 (284, false) (
  .conflict 332)))))

private def node58 : Cert :=
  .unit 192 (171, true) (
  .unit 231 (413, true) (
  .unit 274 (174, false) (
  .unit 279 (581, true) (
  .unit 373 (415, false) (
  .unit 374 (416, false) (
  .conflict 378))))))

private def node59 : Cert :=
  .unit 69 (218, true) (
  .unit 126 (460, false) (
  .split 149 node57 node58))

private def node60 : Cert :=
  .unit 63 (196, true) (
  .unit 96 (317, true) (
  .unit 120 (438, true) (
  .unit 138 (559, true) (
  .split 97 node56 node59))))

private def node61 : Cert :=
  .unit 66 (207, false) (
  .unit 123 (449, true) (
  .unit 141 (570, true) (
  .split 75 node55 node60)))

private def node62 : Cert :=
  .unit 60 (185, true) (
  .unit 134 (548, true) (
  .split 86 node50 node61))

private def node63 : Cert :=
  .unit 156 (690, true) (
  .unit 164 (811, true) (
  .split 64 node49 node62))

private def node64 : Cert :=
  .unit 179 (161, true) (
  .unit 221 (151, false) (
  .unit 259 (162, false) (
  .conflict 182)))

private def node65 : Cert :=
  .unit 180 (161, false) (
  .unit 194 (293, true) (
  .unit 234 (414, true) (
  .unit 344 (294, false) (
  .unit 375 (415, false) (
  .conflict 311)))))

private def node66 : Cert :=
  .unit 64 (206, true) (
  .unit 99 (327, true) (
  .unit 122 (448, true) (
  .unit 140 (569, true) (
  .split 150 node64 node65))))

private def node67 : Cert :=
  .unit 95 (316, false) (
  .unit 119 (437, true) (
  .unit 137 (558, true) (
  .split 85 node63 node66)))

private def node68 : Cert :=
  .unit 91 (305, true) (
  .unit 116 (426, false) (
  .split 74 node40 node67))

private def node69 : Cert :=
  .unit 61 (194, true) (
  .unit 93 (315, true) (
  .split 63 node39 node68))

private def node70 : Cert :=
  .unit 58 (183, true) (
  .unit 114 (425, true) (
  .unit 132 (546, false) (
  .split 73 node34 node69)))

private def node71 : Cert :=
  .unit 89 (303, true) (
  .unit 113 (424, true) (
  .unit 130 (545, false) (
  .split 62 node23 node70)))

private def node72 : Cert :=
  .unit 39 (158, false) (
  .unit 72 (279, false) (
  .unit 106 (412, true) (
  .split 61 node6 node71)))

private def node73 : Cert :=
  .unit 66 (86, true) (
  .unit 100 (328, false) (
  .conflict 223))

private def node74 : Cert :=
  .unit 65 (86, false) (
  .unit 123 (449, true) (
  .unit 141 (570, true) (
  .conflict 376)))

private def node75 : Cert :=
  .unit 233 (161, false) (
  .unit 238 (174, false) (
  .unit 179 (150, false) (
  .unit 198 (152, false) (
  .split 207 node73 node74))))

private def node76 : Cert :=
  .unit 62 (195, false) (
  .unit 256 (437, true) (
  .unit 272 (558, true) (
  .conflict 373)))

private def node77 : Cert :=
  .unit 119 (437, true) (
  .unit 137 (558, true) (
  .conflict 373))

private def node78 : Cert :=
  .unit 232 (171, true) (
  .unit 237 (162, true) (
  .split 74 node76 node77))

private def node79 : Cert :=
  .unit 108 (413, true) (
  .unit 109 (414, true) (
  .unit 110 (415, true) (
  .unit 111 (416, true) (
  .split 158 node75 node78))))

private def node80 : Cert :=
  .unit 29 (147, false) (
  .unit 83 (292, true) (
  .unit 87 (295, false) (
  .split 37 node72 node79)))

private def node81 : Cert :=
  .unit 68 (87, true) (
  .unit 124 (450, false) (
  .conflict 262))

private def node82 : Cert :=
  .unit 67 (87, false) (
  .unit 101 (329, true) (
  .unit 142 (571, true) (
  .conflict 346)))

private def node83 : Cert :=
  .unit 193 (150, false) (
  .unit 200 (175, false) (
  .unit 240 (164, false) (
  .unit 180 (161, false) (
  .split 208 node81 node82))))

private def node84 : Cert :=
  .unit 59 (184, false) (
  .unit 208 (305, true) (
  .unit 268 (547, true) (
  .conflict 338)))

private def node85 : Cert :=
  .unit 91 (305, true) (
  .unit 133 (547, true) (
  .conflict 338))

private def node86 : Cert :=
  .unit 189 (170, true) (
  .unit 197 (151, true) (
  .split 63 node84 node85))

private def node87 : Cert :=
  .unit 39 (158, false) (
  .unit 112 (417, false) (
  .split 147 node83 node86))

private def node88 : Cert :=
  .unit 73 (279, true) (
  .unit 110 (415, true) (
  .conflict 310))

private def node89 : Cert :=
  .unit 82 (291, true) (
  .unit 85 (293, true) (
  .unit 86 (294, true) (
  .unit 88 (296, true) (
  .split 37 node87 node88))))

private def node90 : Cert :=
  .unit 52 (172, true) (
  .unit 54 (173, false) (
  .split 26 node80 node89))

private def node91 : Cert :=
  .unit 98 (76, true) (
  .unit 121 (439, false) (
  .conflict 328))

private def node92 : Cert :=
  .unit 97 (76, false) (
  .unit 139 (560, true) (
  .unit 220 (197, true) (
  .conflict 275)))

private def node93 : Cert :=
  .unit 190 (149, false) (
  .unit 200 (296, false) (
  .unit 314 (285, false) (
  .unit 178 (281, false) (
  .split 318 node91 node92))))

private def node94 : Cert :=
  .unit 92 (306, false) (
  .unit 211 (185, true) (
  .unit 270 (548, false) (
  .conflict 340)))

private def node95 : Cert :=
  .unit 60 (185, true) (
  .unit 134 (548, true) (
  .conflict 270))

private def node96 : Cert :=
  .unit 188 (291, true) (
  .unit 199 (152, true) (
  .split 64 node94 node95))

private def node97 : Cert :=
  .unit 72 (279, false) (
  .unit 112 (417, false) (
  .split 147 node93 node96))

private def node98 : Cert :=
  .unit 40 (158, true) (
  .unit 111 (416, true) (
  .conflict 238))

private def node99 : Cert :=
  .unit 83 (292, true) (
  .unit 87 (295, false) (
  .split 37 node97 node98))

private def node100 : Cert :=
  .unit 30 (147, true) (
  .unit 88 (296, true) (
  .conflict 200))

private def node101 : Cert :=
  .unit 50 (170, true) (
  .unit 51 (171, true) (
  .unit 55 (174, true) (
  .unit 56 (175, true) (
  .split 26 node99 node100))))

private def node102 : Cert :=
  .unit 24 (146, false) (
  .unit 78 (282, false) (
  .unit 79 (283, true) (
  .split 15 node90 node101)))

private def node103 : Cert :=
  .unit 71 (109, true) (
  .unit 145 (593, false) (
  .conflict 280))

private def node104 : Cert :=
  .unit 70 (109, false) (
  .unit 105 (351, true) (
  .unit 128 (472, true) (
  .conflict 335)))

private def node105 : Cert :=
  .unit 183 (152, false) (
  .unit 186 (164, false) (
  .unit 199 (174, false) (
  .unit 241 (175, false) (
  .split 230 node103 node104))))

private def node106 : Cert :=
  .unit 57 (182, false) (
  .unit 202 (303, true) (
  .unit 243 (424, true) (
  .conflict 316)))

private def node107 : Cert :=
  .unit 89 (303, true) (
  .unit 113 (424, true) (
  .conflict 316))

private def node108 : Cert :=
  .unit 176 (159, true) (
  .unit 178 (149, true) (
  .split 61 node106 node107))

private def node109 : Cert :=
  .unit 39 (158, false) (
  .unit 112 (417, false) (
  .split 146 node105 node108))

private def node110 : Cert :=
  .unit 74 (279, true) (
  .unit 108 (413, true) (
  .conflict 307))

private def node111 : Cert :=
  .unit 29 (147, false) (
  .split 37 node109 node110)

private def node112 : Cert :=
  .unit 190 (147, false) (
  .unit 202 (303, true) (
  .unit 336 (291, false) (
  .conflict 188)))

private def node113 : Cert :=
  .unit 178 (146, true) (
  .unit 183 (152, false) (
  .unit 186 (164, false) (
  .unit 199 (147, true) (
  .unit 200 (296, false) (
  .unit 241 (158, true) (
  .unit 314 (279, true) (
  .conflict 172)))))))

private def node114 : Cert :=
  .unit 57 (182, false) (
  .unit 129 (545, true) (
  .split 149 node112 node113))

private def node115 : Cert :=
  .unit 89 (303, true) (
  .unit 113 (424, true) (
  .conflict 316))

private def node116 : Cert :=
  .unit 112 (417, false) (
  .split 61 node114 node115)

private def node117 : Cert :=
  .unit 40 (158, true) (
  .unit 111 (416, true) (
  .conflict 238))

private def node118 : Cert :=
  .unit 50 (170, true) (
  .unit 51 (171, true) (
  .unit 55 (174, true) (
  .unit 56 (175, true) (
  .split 37 node116 node117))))

private def node119 : Cert :=
  .unit 83 (292, true) (
  .unit 87 (295, false) (
  .split 15 node111 node118))

private def node120 : Cert :=
  .unit 75 (279, true) (
  .unit 106 (412, true) (
  .conflict 305))

private def node121 : Cert :=
  .unit 206 (150, true) (
  .unit 267 (170, false) (
  .unit 189 (147, true) (
  .conflict 193)))

private def node122 : Cert :=
  .unit 291 (206, false) (
  .unit 276 (569, true) (
  .unit 344 (327, false) (
  .unit 362 (315, true) (
  .unit 375 (448, false) (
  .unit 383 (425, true) (
  .unit 350 (303, true) (
  .unit 380 (424, true) (
  .conflict 316))))))))

private def node123 : Cert :=
  .unit 155 (690, false) (
  .unit 163 (811, false) (
  .split 183 node121 node122))

private def node124 : Cert :=
  .unit 99 (327, true) (
  .unit 140 (569, true) (
  .conflict 344))

private def node125 : Cert :=
  .unit 94 (316, true) (
  .split 85 node123 node124)

private def node126 : Cert :=
  .unit 119 (437, true) (
  .unit 137 (558, true) (
  .conflict 373))

private def node127 : Cert :=
  .unit 59 (184, false) (
  .unit 115 (426, true) (
  .split 74 node125 node126))

private def node128 : Cert :=
  .unit 91 (305, true) (
  .unit 133 (547, true) (
  .conflict 338))

private def node129 : Cert :=
  .unit 118 (436, false) (
  .unit 146 (678, false) (
  .split 63 node127 node128))

private def node130 : Cert :=
  .unit 206 (150, true) (
  .unit 267 (170, false) (
  .unit 189 (147, true) (
  .conflict 193)))

private def node131 : Cert :=
  .unit 291 (206, false) (
  .unit 300 (811, true) (
  .unit 361 (327, false) (
  .unit 276 (569, true) (
  .unit 357 (305, false) (
  .unit 375 (448, false) (
  .unit 383 (425, true) (
  .unit 353 (303, true) (
  .unit 316 (424, false) (
  .unit 382 (437, true) (
  .unit 243 (159, false) (
  .unit 247 (161, true) (
  .unit 373 (558, false) (
  .unit 391 (547, true) (
  .unit 233 (158, false) (
  .unit 269 (170, true) (
  .conflict 228))))))))))))))))

private def node132 : Cert :=
  .unit 155 (690, false) (
  .split 183 node130 node131)

private def node133 : Cert :=
  .unit 99 (327, true) (
  .unit 140 (569, true) (
  .conflict 344))

private def node134 : Cert :=
  .unit 59 (184, false) (
  .unit 115 (426, true) (
  .unit 150 (679, false) (
  .split 85 node132 node133)))

private def node135 : Cert :=
  .unit 91 (305, true) (
  .unit 133 (547, true) (
  .conflict 338))

private def node136 : Cert :=
  .unit 62 (195, false) (
  .unit 94 (316, true) (
  .split 63 node134 node135))

private def node137 : Cert :=
  .unit 119 (437, true) (
  .unit 137 (558, true) (
  .conflict 373))

private def node138 : Cert :=
  .unit 61 (194, true) (
  .unit 93 (315, true) (
  .split 74 node136 node137))

private def node139 : Cert :=
  .unit 90 (304, false) (
  .unit 131 (546, true) (
  .split 73 node129 node138))

private def node140 : Cert :=
  .unit 254 (161, true) (
  .unit 271 (171, false) (
  .unit 232 (158, true) (
  .conflict 233)))

private def node141 : Cert :=
  .unit 302 (206, false) (
  .unit 276 (569, true) (
  .unit 344 (327, false) (
  .unit 362 (315, true) (
  .unit 375 (448, false) (
  .unit 387 (437, false) (
  .unit 382 (424, true) (
  .unit 316 (303, false) (
  .unit 353 (305, true) (
  .unit 202 (149, false) (
  .unit 215 (150, true) (
  .unit 338 (547, false) (
  .unit 193 (147, false) (
  .unit 268 (170, false) (
  .conflict 189))))))))))))))

private def node142 : Cert :=
  .unit 163 (811, false) (
  .split 194 node140 node141)

private def node143 : Cert :=
  .unit 99 (327, true) (
  .unit 140 (569, true) (
  .conflict 344))

private def node144 : Cert :=
  .unit 62 (195, false) (
  .unit 94 (316, true) (
  .unit 150 (679, false) (
  .split 85 node142 node143)))

private def node145 : Cert :=
  .unit 119 (437, true) (
  .unit 137 (558, true) (
  .conflict 373))

private def node146 : Cert :=
  .unit 59 (184, false) (
  .unit 115 (426, true) (
  .split 74 node144 node145))

private def node147 : Cert :=
  .unit 91 (305, true) (
  .unit 133 (547, true) (
  .conflict 338))

private def node148 : Cert :=
  .unit 118 (436, false) (
  .unit 135 (557, true) (
  .split 63 node146 node147))

private def node149 : Cert :=
  .unit 287 (196, true) (
  .unit 293 (691, false) (
  .unit 304 (812, false) (
  .conflict 402)))

private def node150 : Cert :=
  .unit 211 (152, false) (
  .unit 223 (150, true) (
  .unit 288 (196, false) (
  .unit 193 (147, false) (
  .unit 213 (149, false) (
  .unit 219 (317, false) (
  .unit 258 (438, true) (
  .unit 364 (812, true) (
  .unit 374 (559, false) (
  .unit 399 (570, true) (
  .unit 191 (171, false) (
  .unit 232 (158, true) (
  .unit 233 (161, false) (
  .unit 254 (436, true) (
  .unit 323 (282, false) (
  .unit 331 (449, true) (
  .conflict 376))))))))))))))))

private def node151 : Cert :=
  .unit 154 (680, false) (
  .split 185 node149 node150)

private def node152 : Cert :=
  .unit 63 (196, true) (
  .unit 166 (812, true) (
  .conflict 304))

private def node153 : Cert :=
  .unit 92 (306, false) (
  .split 75 node151 node152)

private def node154 : Cert :=
  .unit 60 (185, true) (
  .unit 159 (691, true) (
  .conflict 293))

private def node155 : Cert :=
  .unit 65 (207, true) (
  .unit 100 (328, false) (
  .split 64 node153 node154))

private def node156 : Cert :=
  .unit 123 (449, true) (
  .unit 141 (570, true) (
  .conflict 376))

private def node157 : Cert :=
  .unit 61 (194, true) (
  .unit 93 (315, true) (
  .unit 136 (557, false) (
  .unit 147 (678, true) (
  .split 86 node155 node156))))

private def node158 : Cert :=
  .unit 58 (183, true) (
  .split 73 node148 node157)

private def node159 : Cert :=
  .unit 57 (182, false) (
  .unit 129 (545, true) (
  .split 62 node139 node158))

private def node160 : Cert :=
  .unit 89 (303, true) (
  .unit 113 (424, true) (
  .conflict 316))

private def node161 : Cert :=
  .unit 52 (172, true) (
  .unit 54 (173, false) (
  .split 61 node159 node160))

private def node162 : Cert :=
  .unit 30 (147, true) (
  .unit 56 (175, true) (
  .conflict 200))

private def node163 : Cert :=
  .unit 107 (412, false) (
  .unit 108 (413, true) (
  .unit 109 (414, true) (
  .unit 110 (415, true) (
  .unit 111 (416, true) (
  .split 15 node161 node162)))))

private def node164 : Cert :=
  .unit 82 (291, true) (
  .unit 84 (292, false) (
  .unit 85 (293, true) (
  .unit 86 (294, true) (
  .unit 88 (296, true) (
  .split 37 node120 node163)))))

private def node165 : Cert :=
  .unit 76 (280, true) (
  .unit 77 (281, true) (
  .unit 80 (284, true) (
  .unit 81 (285, true) (
  .split 26 node119 node164))))

private def node166 : Cert :=
  .unit 44 (160, false) (
  .unit 47 (163, true) (
  .split 25 node102 node165))

private def node167 : Cert :=
  .unit 104 (98, true) (
  .unit 144 (582, false) (
  .conflict 348))

private def node168 : Cert :=
  .unit 103 (98, false) (
  .unit 127 (461, true) (
  .unit 226 (219, true) (
  .conflict 265)))

private def node169 : Cert :=
  .unit 181 (151, false) (
  .unit 186 (285, false) (
  .unit 197 (294, false) (
  .unit 315 (296, false) (
  .split 340 node167 node168))))

private def node170 : Cert :=
  .unit 90 (304, false) (
  .unit 205 (183, true) (
  .unit 245 (425, false) (
  .conflict 318)))

private def node171 : Cert :=
  .unit 58 (183, true) (
  .unit 114 (425, true) (
  .conflict 245))

private def node172 : Cert :=
  .unit 175 (280, true) (
  .unit 180 (150, true) (
  .split 62 node170 node171))

private def node173 : Cert :=
  .unit 72 (279, false) (
  .unit 112 (417, false) (
  .split 146 node169 node172))

private def node174 : Cert :=
  .unit 41 (158, true) (
  .unit 109 (414, true) (
  .conflict 233))

private def node175 : Cert :=
  .unit 29 (147, false) (
  .split 37 node173 node174)

private def node176 : Cert :=
  .unit 206 (150, true) (
  .unit 267 (170, false) (
  .unit 189 (147, true) (
  .conflict 193)))

private def node177 : Cert :=
  .unit 205 (150, false) (
  .unit 180 (146, true) (
  .unit 181 (151, false) (
  .unit 186 (285, false) (
  .unit 197 (147, true) (
  .unit 200 (175, false) (
  .unit 240 (158, true) (
  .unit 315 (279, true) (
  .conflict 172))))))))

private def node178 : Cert :=
  .unit 90 (304, false) (
  .unit 131 (546, true) (
  .split 183 node176 node177))

private def node179 : Cert :=
  .unit 58 (183, true) (
  .unit 114 (425, true) (
  .conflict 245))

private def node180 : Cert :=
  .unit 112 (417, false) (
  .split 62 node178 node179)

private def node181 : Cert :=
  .unit 41 (158, true) (
  .unit 109 (414, true) (
  .conflict 233))

private def node182 : Cert :=
  .unit 82 (291, true) (
  .unit 85 (293, true) (
  .unit 86 (294, true) (
  .unit 88 (296, true) (
  .split 37 node180 node181))))

private def node183 : Cert :=
  .unit 52 (172, true) (
  .unit 54 (173, false) (
  .split 26 node175 node182))

private def node184 : Cert :=
  .unit 42 (158, true) (
  .unit 106 (412, true) (
  .conflict 227))

private def node185 : Cert :=
  .unit 336 (291, false) (
  .unit 337 (293, true) (
  .unit 342 (315, false) (
  .conflict 349)))

private def node186 : Cert :=
  .unit 202 (149, false) (
  .unit 217 (151, true) (
  .unit 181 (146, false) (
  .unit 175 (280, true) (
  .unit 180 (150, true) (
  .unit 205 (183, true) (
  .unit 245 (425, false) (
  .conflict 318)))))))

private def node187 : Cert :=
  .unit 62 (195, false) (
  .unit 94 (316, true) (
  .split 303 node185 node186))

private def node188 : Cert :=
  .unit 119 (437, true) (
  .unit 137 (558, true) (
  .conflict 373))

private def node189 : Cert :=
  .unit 135 (557, true) (
  .unit 146 (678, false) (
  .split 74 node187 node188))

private def node190 : Cert :=
  .unit 209 (151, true) (
  .unit 320 (280, false) (
  .unit 175 (146, true) (
  .conflict 181)))

private def node191 : Cert :=
  .unit 208 (151, false) (
  .unit 217 (149, true) (
  .unit 353 (303, true) (
  .unit 190 (147, false) (
  .unit 336 (291, false) (
  .conflict 188)))))

private def node192 : Cert :=
  .unit 59 (184, false) (
  .unit 115 (426, true) (
  .unit 150 (679, false) (
  .split 305 node190 node191)))

private def node193 : Cert :=
  .unit 336 (291, false) (
  .unit 341 (548, false) (
  .unit 351 (679, false) (
  .unit 396 (702, true) (
  .conflict 403))))

private def node194 : Cert :=
  .unit 355 (317, false) (
  .unit 364 (812, true) (
  .unit 366 (339, true) (
  .unit 367 (327, true) (
  .unit 405 (811, true) (
  .conflict 361)))))

private def node195 : Cert :=
  .unit 154 (680, false) (
  .unit 167 (823, false) (
  .split 303 node193 node194))

private def node196 : Cert :=
  .unit 63 (196, true) (
  .unit 138 (559, true) (
  .conflict 274))

private def node197 : Cert :=
  .unit 143 (581, false) (
  .unit 170 (944, false) (
  .split 75 node195 node196))

private def node198 : Cert :=
  .unit 351 (679, false) (
  .unit 354 (317, true) (
  .unit 365 (823, false) (
  .conflict 403)))

private def node199 : Cert :=
  .unit 202 (149, false) (
  .unit 217 (151, true) (
  .unit 225 (152, false) (
  .unit 181 (146, false) (
  .unit 185 (284, false) (
  .unit 212 (185, false) (
  .unit 295 (183, true) (
  .unit 332 (449, false) (
  .unit 385 (425, true) (
  .conflict 245)))))))))

private def node200 : Cert :=
  .unit 154 (680, false) (
  .split 303 node198 node199)

private def node201 : Cert :=
  .unit 63 (196, true) (
  .unit 138 (559, true) (
  .conflict 274))

private def node202 : Cert :=
  .unit 69 (218, true) (
  .unit 102 (339, true) (
  .unit 161 (702, true) (
  .split 75 node200 node201)))

private def node203 : Cert :=
  .unit 65 (207, true) (
  .unit 100 (328, false) (
  .unit 157 (691, false) (
  .split 97 node197 node202)))

private def node204 : Cert :=
  .unit 123 (449, true) (
  .unit 141 (570, true) (
  .conflict 376))

private def node205 : Cert :=
  .unit 92 (306, false) (
  .unit 117 (427, true) (
  .split 86 node203 node204))

private def node206 : Cert :=
  .unit 60 (185, true) (
  .unit 134 (548, true) (
  .conflict 270))

private def node207 : Cert :=
  .split 64 node205 node206

private def node208 : Cert :=
  .unit 64 (206, true) (
  .unit 122 (448, true) (
  .conflict 259))

private def node209 : Cert :=
  .unit 91 (305, true) (
  .unit 133 (547, true) (
  .split 85 node207 node208))

private def node210 : Cert :=
  .unit 62 (195, false) (
  .unit 94 (316, true) (
  .split 63 node192 node209))

private def node211 : Cert :=
  .unit 119 (437, true) (
  .unit 137 (558, true) (
  .conflict 373))

private def node212 : Cert :=
  .unit 93 (315, true) (
  .split 74 node210 node211)

private def node213 : Cert :=
  .unit 90 (304, false) (
  .unit 131 (546, true) (
  .split 73 node189 node212))

private def node214 : Cert :=
  .unit 58 (183, true) (
  .unit 114 (425, true) (
  .conflict 245))

private def node215 : Cert :=
  .unit 57 (182, false) (
  .unit 129 (545, true) (
  .split 62 node213 node214))

private def node216 : Cert :=
  .unit 286 (182, true) (
  .unit 381 (437, false) (
  .unit 242 (160, false) (
  .conflict 256)))

private def node217 : Cert :=
  .unit 401 (678, false) (
  .unit 349 (315, true) (
  .unit 325 (281, true) (
  .unit 342 (293, false) (
  .unit 307 (279, false) (
  .conflict 309)))))

private def node218 : Cert :=
  .unit 155 (690, false) (
  .unit 163 (811, false) (
  .split 679 node216 node217))

private def node219 : Cert :=
  .unit 64 (206, true) (
  .unit 122 (448, true) (
  .conflict 259))

private def node220 : Cert :=
  .unit 62 (195, false) (
  .split 85 node218 node219)

private def node221 : Cert :=
  .unit 119 (437, true) (
  .unit 137 (558, true) (
  .conflict 373))

private def node222 : Cert :=
  .unit 59 (184, false) (
  .unit 115 (426, true) (
  .split 74 node220 node221))

private def node223 : Cert :=
  .unit 94 (316, true) (
  .unit 153 (679, true) (
  .conflict 351))

private def node224 : Cert :=
  .unit 119 (437, true) (
  .unit 137 (558, true) (
  .conflict 373))

private def node225 : Cert :=
  .unit 91 (305, true) (
  .split 74 node223 node224)

private def node226 : Cert :=
  .unit 118 (436, false) (
  .unit 135 (557, true) (
  .split 63 node222 node225))

private def node227 : Cert :=
  .unit 351 (679, false) (
  .unit 357 (327, true) (
  .unit 361 (811, false) (
  .conflict 401)))

private def node228 : Cert :=
  .unit 208 (151, false) (
  .unit 217 (149, true) (
  .unit 358 (327, false) (
  .unit 190 (147, false) (
  .unit 213 (150, false) (
  .unit 222 (206, false) (
  .unit 300 (811, true) (
  .unit 329 (448, true) (
  .unit 375 (569, false) (
  .unit 398 (558, true) (
  .unit 195 (293, false) (
  .unit 309 (279, true) (
  .unit 373 (437, false) (
  .unit 256 (160, true) (
  .unit 307 (281, false) (
  .unit 325 (436, true) (
  .conflict 252))))))))))))))))

private def node229 : Cert :=
  .unit 155 (690, false) (
  .split 305 node227 node228)

private def node230 : Cert :=
  .unit 64 (206, true) (
  .unit 122 (448, true) (
  .conflict 259))

private def node231 : Cert :=
  .unit 59 (184, false) (
  .split 85 node229 node230)

private def node232 : Cert :=
  .unit 91 (305, true) (
  .unit 153 (679, true) (
  .conflict 351))

private def node233 : Cert :=
  .unit 62 (195, false) (
  .unit 94 (316, true) (
  .split 63 node231 node232))

private def node234 : Cert :=
  .unit 119 (437, true) (
  .unit 137 (558, true) (
  .conflict 373))

private def node235 : Cert :=
  .unit 61 (194, true) (
  .unit 93 (315, true) (
  .unit 136 (557, false) (
  .unit 148 (678, true) (
  .split 74 node233 node234))))

private def node236 : Cert :=
  .unit 90 (304, false) (
  .split 73 node226 node235)

private def node237 : Cert :=
  .unit 58 (183, true) (
  .unit 114 (425, true) (
  .conflict 245))

private def node238 : Cert :=
  .unit 89 (303, true) (
  .unit 113 (424, true) (
  .split 62 node236 node237))

private def node239 : Cert :=
  .unit 83 (292, true) (
  .unit 87 (295, false) (
  .split 61 node215 node238))

private def node240 : Cert :=
  .unit 30 (147, true) (
  .unit 88 (296, true) (
  .conflict 200))

private def node241 : Cert :=
  .unit 108 (413, true) (
  .unit 109 (414, true) (
  .unit 110 (415, true) (
  .unit 111 (416, true) (
  .split 26 node239 node240))))

private def node242 : Cert :=
  .unit 50 (170, true) (
  .unit 51 (171, true) (
  .unit 53 (172, false) (
  .unit 55 (174, true) (
  .unit 56 (175, true) (
  .split 37 node184 node241)))))

private def node243 : Cert :=
  .unit 78 (282, false) (
  .unit 79 (283, true) (
  .split 15 node183 node242))

private def node244 : Cert :=
  .unit 25 (146, true) (
  .unit 81 (285, true) (
  .conflict 186))

private def node245 : Cert :=
  .unit 43 (159, true) (
  .unit 45 (161, true) (
  .unit 46 (162, true) (
  .unit 48 (163, false) (
  .unit 49 (164, true) (
  .split 25 node243 node244)))))

private def node246 : Cert :=
  .unit 33 (148, false) (
  .unit 38 (153, true) (
  .split 14 node166 node245))

private def node247 : Cert :=
  .unit 126 (97, true) (
  .unit 143 (581, false) (
  .conflict 377))

private def node248 : Cert :=
  .unit 264 (218, true) (
  .unit 334 (339, true) (
  .conflict 225))

private def node249 : Cert :=
  .unit 181 (162, false) (
  .unit 183 (284, false) (
  .unit 237 (415, false) (
  .unit 313 (416, false) (
  .split 460 node247 node248))))

private def node250 : Cert :=
  .unit 118 (436, false) (
  .unit 253 (194, true) (
  .unit 324 (315, true) (
  .conflict 213)))

private def node251 : Cert :=
  .unit 61 (194, true) (
  .unit 93 (315, true) (
  .conflict 213))

private def node252 : Cert :=
  .unit 177 (281, true) (
  .unit 179 (161, true) (
  .split 73 node250 node251))

private def node253 : Cert :=
  .unit 39 (158, false) (
  .unit 72 (279, false) (
  .split 146 node249 node252))

private def node254 : Cert :=
  .unit 254 (161, true) (
  .unit 271 (171, false) (
  .unit 232 (158, true) (
  .conflict 233)))

private def node255 : Cert :=
  .unit 253 (161, false) (
  .unit 179 (146, true) (
  .unit 181 (162, false) (
  .unit 183 (284, false) (
  .unit 237 (158, true) (
  .unit 238 (174, false) (
  .unit 313 (279, true) (
  .unit 172 (147, false) (
  .conflict 198))))))))

private def node256 : Cert :=
  .unit 118 (436, false) (
  .unit 135 (557, true) (
  .split 194 node254 node255))

private def node257 : Cert :=
  .unit 61 (194, true) (
  .unit 93 (315, true) (
  .conflict 213))

private def node258 : Cert :=
  .unit 108 (413, true) (
  .unit 109 (414, true) (
  .unit 110 (415, true) (
  .unit 111 (416, true) (
  .split 73 node256 node257))))

private def node259 : Cert :=
  .unit 87 (295, false) (
  .split 37 node253 node258)

private def node260 : Cert :=
  .unit 31 (147, true) (
  .unit 85 (293, true) (
  .conflict 193))

private def node261 : Cert :=
  .unit 52 (172, true) (
  .unit 54 (173, false) (
  .split 26 node259 node260))

private def node262 : Cert :=
  .unit 32 (147, true) (
  .unit 83 (292, true) (
  .conflict 190))

private def node263 : Cert :=
  .unit 244 (159, true) (
  .unit 368 (413, false) (
  .unit 227 (158, false) (
  .conflict 231)))

private def node264 : Cert :=
  .unit 243 (159, false) (
  .unit 250 (162, true) (
  .unit 181 (146, false) (
  .unit 177 (281, true) (
  .unit 179 (161, true) (
  .unit 253 (194, true) (
  .unit 324 (315, true) (
  .conflict 213)))))))

private def node265 : Cert :=
  .unit 59 (184, false) (
  .unit 115 (426, true) (
  .split 424 node263 node264))

private def node266 : Cert :=
  .unit 91 (305, true) (
  .unit 133 (547, true) (
  .conflict 338))

private def node267 : Cert :=
  .unit 118 (436, false) (
  .split 63 node265 node266)

private def node268 : Cert :=
  .unit 61 (194, true) (
  .unit 93 (315, true) (
  .conflict 213))

private def node269 : Cert :=
  .unit 57 (182, false) (
  .unit 129 (545, true) (
  .split 73 node267 node268))

private def node270 : Cert :=
  .unit 286 (182, true) (
  .unit 351 (305, false) (
  .unit 201 (148, false) (
  .conflict 208)))

private def node271 : Cert :=
  .unit 401 (678, false) (
  .unit 379 (425, true) (
  .unit 319 (280, true) (
  .unit 369 (414, false) (
  .unit 305 (279, false) (
  .conflict 308)))))

private def node272 : Cert :=
  .unit 155 (690, false) (
  .unit 163 (811, false) (
  .split 679 node270 node271))

private def node273 : Cert :=
  .unit 64 (206, true) (
  .unit 99 (327, true) (
  .conflict 221))

private def node274 : Cert :=
  .unit 62 (195, false) (
  .unit 94 (316, true) (
  .split 85 node272 node273))

private def node275 : Cert :=
  .unit 119 (437, true) (
  .unit 152 (679, true) (
  .conflict 381))

private def node276 : Cert :=
  .unit 59 (184, false) (
  .unit 115 (426, true) (
  .split 74 node274 node275))

private def node277 : Cert :=
  .unit 91 (305, true) (
  .unit 133 (547, true) (
  .conflict 338))

private def node278 : Cert :=
  .unit 118 (436, false) (
  .split 63 node276 node277)

private def node279 : Cert :=
  .unit 61 (194, true) (
  .unit 93 (315, true) (
  .conflict 213))

private def node280 : Cert :=
  .unit 90 (304, false) (
  .unit 131 (546, true) (
  .split 73 node278 node279))

private def node281 : Cert :=
  .unit 257 (162, true) (
  .unit 326 (281, false) (
  .unit 177 (146, true) (
  .conflict 181)))

private def node282 : Cert :=
  .unit 256 (162, false) (
  .unit 388 (448, false) (
  .unit 250 (159, true) (
  .unit 329 (327, true) (
  .unit 344 (569, false) (
  .unit 221 (206, false) (
  .unit 227 (158, false) (
  .unit 245 (161, false) (
  .unit 290 (690, true) (
  .unit 394 (547, true) (
  .unit 235 (414, false) (
  .unit 308 (279, true) (
  .unit 338 (305, false) (
  .unit 208 (148, true) (
  .unit 305 (280, false) (
  .unit 319 (304, true) (
  .conflict 204))))))))))))))))

private def node283 : Cert :=
  .unit 163 (811, false) (
  .split 437 node281 node282)

private def node284 : Cert :=
  .unit 64 (206, true) (
  .unit 99 (327, true) (
  .conflict 221))

private def node285 : Cert :=
  .unit 62 (195, false) (
  .unit 94 (316, true) (
  .split 85 node283 node284))

private def node286 : Cert :=
  .unit 119 (437, true) (
  .unit 152 (679, true) (
  .conflict 381))

private def node287 : Cert :=
  .unit 59 (184, false) (
  .unit 115 (426, true) (
  .split 74 node285 node286))

private def node288 : Cert :=
  .unit 91 (305, true) (
  .unit 133 (547, true) (
  .conflict 338))

private def node289 : Cert :=
  .unit 118 (436, false) (
  .split 63 node287 node288)

private def node290 : Cert :=
  .unit 61 (194, true) (
  .unit 93 (315, true) (
  .conflict 213))

private def node291 : Cert :=
  .unit 58 (183, true) (
  .unit 114 (425, true) (
  .unit 132 (546, false) (
  .split 73 node289 node290)))

private def node292 : Cert :=
  .unit 89 (303, true) (
  .unit 113 (424, true) (
  .split 62 node280 node291))

private def node293 : Cert :=
  .unit 106 (412, true) (
  .split 61 node269 node292)

private def node294 : Cert :=
  .unit 40 (158, true) (
  .unit 111 (416, true) (
  .conflict 238))

private def node295 : Cert :=
  .unit 82 (291, true) (
  .unit 85 (293, true) (
  .unit 86 (294, true) (
  .split 37 node293 node294)))

private def node296 : Cert :=
  .unit 50 (170, true) (
  .unit 51 (171, true) (
  .unit 53 (172, false) (
  .unit 55 (174, true) (
  .split 26 node262 node295))))

private def node297 : Cert :=
  .unit 78 (282, false) (
  .unit 79 (283, true) (
  .split 15 node261 node296))

private def node298 : Cert :=
  .unit 26 (146, true) (
  .unit 80 (284, true) (
  .conflict 183))

private def node299 : Cert :=
  .unit 44 (160, false) (
  .unit 47 (163, true) (
  .split 25 node297 node298))

private def node300 : Cert :=
  .unit 27 (146, true) (
  .unit 79 (283, true) (
  .conflict 181))

private def node301 : Cert :=
  .unit 245 (425, false) (
  .unit 290 (206, true) (
  .unit 383 (448, true) (
  .conflict 259)))

private def node302 : Cert :=
  .unit 143 (581, false) (
  .unit 160 (702, false) (
  .unit 170 (944, false) (
  .unit 297 (218, true) (
  .unit 400 (570, true) (
  .unit 277 (174, false) (
  .conflict 279))))))

private def node303 : Cert :=
  .unit 69 (218, true) (
  .unit 102 (339, true) (
  .conflict 225))

private def node304 : Cert :=
  .unit 65 (207, true) (
  .unit 157 (691, false) (
  .unit 295 (185, true) (
  .split 97 node302 node303)))

private def node305 : Cert :=
  .unit 360 (328, true) (
  .unit 384 (425, false) (
  .unit 318 (282, true) (
  .conflict 330)))

private def node306 : Cert :=
  .unit 294 (185, false) (
  .unit 298 (218, false) (
  .unit 359 (328, false) (
  .unit 278 (174, false) (
  .unit 345 (293, true) (
  .unit 193 (147, false) (
  .conflict 198))))))

private def node307 : Cert :=
  .unit 143 (581, false) (
  .unit 160 (702, false) (
  .split 691 node305 node306))

private def node308 : Cert :=
  .unit 69 (218, true) (
  .unit 102 (339, true) (
  .conflict 225))

private def node309 : Cert :=
  .unit 66 (207, false) (
  .unit 123 (449, true) (
  .unit 141 (570, true) (
  .split 97 node307 node308)))

private def node310 : Cert :=
  .unit 92 (306, false) (
  .unit 117 (427, true) (
  .split 86 node304 node309))

private def node311 : Cert :=
  .unit 187 (170, false) (
  .unit 190 (171, false) (
  .conflict 266))

private def node312 : Cert :=
  .unit 196 (294, true) (
  .unit 338 (547, false) (
  .unit 343 (558, false) (
  .conflict 391)))

private def node313 : Cert :=
  .unit 60 (185, true) (
  .unit 134 (548, true) (
  .unit 210 (306, false) (
  .unit 341 (291, true) (
  .unit 336 (303, false) (
  .unit 353 (305, true) (
  .split 147 node311 node312))))))

private def node314 : Cert :=
  .unit 205 (148, true) (
  .unit 291 (206, false) (
  .unit 276 (569, true) (
  .split 64 node310 node313)))

private def node315 : Cert :=
  .unit 155 (690, false) (
  .split 183 node301 node314)

private def node316 : Cert :=
  .unit 64 (206, true) (
  .unit 99 (327, true) (
  .conflict 221))

private def node317 : Cert :=
  .unit 94 (316, true) (
  .unit 150 (679, false) (
  .split 85 node315 node316))

private def node318 : Cert :=
  .unit 245 (425, false) (
  .unit 290 (206, true) (
  .unit 383 (448, true) (
  .conflict 259)))

private def node319 : Cert :=
  .unit 174 (279, true) (
  .unit 227 (170, false) (
  .unit 269 (547, false) (
  .unit 305 (291, false) (
  .unit 337 (293, true) (
  .unit 339 (305, true) (
  .unit 342 (315, false) (
  .unit 349 (303, false) (
  .conflict 352))))))))

private def node320 : Cert :=
  .unit 236 (415, true) (
  .unit 373 (413, false) (
  .unit 375 (414, false) (
  .conflict 372)))

private def node321 : Cert :=
  .unit 283 (194, false) (
  .unit 291 (206, false) (
  .unit 253 (160, true) (
  .unit 255 (195, false) (
  .unit 273 (171, true) (
  .unit 276 (569, true) (
  .unit 286 (679, false) (
  .unit 303 (811, false) (
  .unit 387 (448, true) (
  .unit 190 (147, false) (
  .unit 196 (294, true) (
  .split 158 node319 node320)))))))))))

private def node322 : Cert :=
  .unit 155 (690, false) (
  .split 183 node318 node321)

private def node323 : Cert :=
  .unit 64 (206, true) (
  .unit 99 (327, true) (
  .conflict 221))

private def node324 : Cert :=
  .unit 95 (316, false) (
  .unit 119 (437, true) (
  .unit 137 (558, true) (
  .split 85 node322 node323)))

private def node325 : Cert :=
  .unit 59 (184, false) (
  .unit 115 (426, true) (
  .split 74 node317 node324))

private def node326 : Cert :=
  .unit 213 (315, false) (
  .unit 300 (206, true) (
  .unit 362 (327, true) (
  .conflict 221)))

private def node327 : Cert :=
  .unit 173 (279, true) (
  .unit 190 (171, false) (
  .unit 230 (413, true) (
  .conflict 307)))

private def node328 : Cert :=
  .unit 196 (294, true) (
  .unit 338 (291, false) (
  .unit 344 (293, false) (
  .conflict 337)))

private def node329 : Cert :=
  .unit 253 (160, true) (
  .unit 282 (183, false) (
  .unit 302 (206, false) (
  .unit 205 (148, true) (
  .unit 207 (184, false) (
  .unit 269 (170, true) (
  .unit 276 (569, true) (
  .unit 292 (690, false) (
  .unit 357 (327, true) (
  .unit 227 (158, false) (
  .split 147 node327 node328))))))))))

private def node330 : Cert :=
  .unit 163 (811, false) (
  .split 194 node326 node329)

private def node331 : Cert :=
  .unit 64 (206, true) (
  .unit 99 (327, true) (
  .conflict 221))

private def node332 : Cert :=
  .unit 62 (195, false) (
  .unit 94 (316, true) (
  .split 85 node330 node331))

private def node333 : Cert :=
  .unit 137 (558, true) (
  .unit 151 (679, true) (
  .conflict 390))

private def node334 : Cert :=
  .unit 91 (305, true) (
  .unit 133 (547, true) (
  .split 74 node332 node333))

private def node335 : Cert :=
  .unit 118 (436, false) (
  .unit 135 (557, true) (
  .unit 146 (678, false) (
  .split 63 node325 node334)))

private def node336 : Cert :=
  .unit 61 (194, true) (
  .unit 93 (315, true) (
  .conflict 213))

private def node337 : Cert :=
  .unit 90 (304, false) (
  .unit 131 (546, true) (
  .split 73 node335 node336))

private def node338 : Cert :=
  .unit 58 (183, true) (
  .unit 114 (425, true) (
  .conflict 245))

private def node339 : Cert :=
  .unit 57 (182, false) (
  .unit 129 (545, true) (
  .split 62 node337 node338))

private def node340 : Cert :=
  .unit 89 (303, true) (
  .unit 113 (424, true) (
  .conflict 316))

private def node341 : Cert :=
  .unit 106 (412, true) (
  .split 61 node339 node340)

private def node342 : Cert :=
  .unit 41 (158, true) (
  .unit 109 (414, true) (
  .conflict 233))

private def node343 : Cert :=
  .unit 83 (292, true) (
  .unit 87 (295, false) (
  .split 37 node341 node342))

private def node344 : Cert :=
  .unit 31 (147, true) (
  .unit 85 (293, true) (
  .conflict 193))

private def node345 : Cert :=
  .unit 52 (172, true) (
  .unit 54 (173, false) (
  .split 26 node343 node344))

private def node346 : Cert :=
  .unit 32 (147, true) (
  .unit 83 (292, true) (
  .conflict 190))

private def node347 : Cert :=
  .unit 42 (158, true) (
  .unit 106 (412, true) (
  .conflict 227))

private def node348 : Cert :=
  .unit 344 (327, false) (
  .unit 362 (315, true) (
  .unit 375 (448, false) (
  .unit 383 (425, true) (
  .unit 350 (303, true) (
  .unit 380 (424, true) (
  .conflict 316))))))

private def node349 : Cert :=
  .unit 393 (547, true) (
  .unit 397 (558, true) (
  .unit 338 (305, false) (
  .unit 353 (303, true) (
  .unit 373 (437, false) (
  .unit 382 (424, true) (
  .conflict 316))))))

private def node350 : Cert :=
  .unit 155 (690, false) (
  .unit 163 (811, false) (
  .split 569 node348 node349))

private def node351 : Cert :=
  .unit 64 (206, true) (
  .unit 99 (327, true) (
  .conflict 221))

private def node352 : Cert :=
  .unit 94 (316, true) (
  .unit 150 (679, false) (
  .split 85 node350 node351))

private def node353 : Cert :=
  .unit 119 (437, true) (
  .unit 137 (558, true) (
  .conflict 373))

private def node354 : Cert :=
  .unit 115 (426, true) (
  .split 74 node352 node353)

private def node355 : Cert :=
  .unit 91 (305, true) (
  .unit 133 (547, true) (
  .conflict 338))

private def node356 : Cert :=
  .unit 118 (436, false) (
  .unit 135 (557, true) (
  .unit 146 (678, false) (
  .split 63 node354 node355)))

private def node357 : Cert :=
  .unit 61 (194, true) (
  .unit 93 (315, true) (
  .conflict 213))

private def node358 : Cert :=
  .unit 90 (304, false) (
  .unit 131 (546, true) (
  .split 73 node356 node357))

private def node359 : Cert :=
  .unit 58 (183, true) (
  .unit 114 (425, true) (
  .conflict 245))

private def node360 : Cert :=
  .split 62 node358 node359

private def node361 : Cert :=
  .unit 89 (303, true) (
  .unit 113 (424, true) (
  .conflict 316))

private def node362 : Cert :=
  .unit 108 (413, true) (
  .unit 109 (414, true) (
  .unit 110 (415, true) (
  .split 61 node360 node361)))

private def node363 : Cert :=
  .unit 82 (291, true) (
  .unit 85 (293, true) (
  .unit 86 (294, true) (
  .split 37 node347 node362)))

private def node364 : Cert :=
  .unit 50 (170, true) (
  .unit 51 (171, true) (
  .split 26 node346 node363))

private def node365 : Cert :=
  .unit 28 (146, false) (
  .unit 76 (280, true) (
  .unit 77 (281, true) (
  .unit 80 (284, true) (
  .split 15 node345 node364))))

private def node366 : Cert :=
  .unit 43 (159, true) (
  .unit 45 (161, true) (
  .unit 46 (162, true) (
  .split 25 node300 node365)))

private def node367 : Cert :=
  .unit 34 (149, true) (
  .unit 35 (150, true) (
  .unit 36 (151, true) (
  .unit 37 (152, true) (
  .split 14 node299 node366))))

private def node368 : Cert :=
  .unit 0 (16, true) (
  .unit 1 (27, true) (
  .unit 2 (38, false) (
  .unit 3 (49, false) (
  .unit 4 (17, true) (
  .unit 5 (28, false) (
  .unit 6 (39, true) (
  .unit 7 (50, false) (
  .unit 8 (18, false) (
  .unit 9 (29, true) (
  .unit 10 (40, true) (
  .unit 11 (51, false) (
  .unit 12 (19, true) (
  .unit 13 (30, false) (
  .unit 14 (41, false) (
  .unit 15 (52, true) (
  .unit 16 (20, false) (
  .unit 17 (31, true) (
  .unit 18 (42, false) (
  .unit 19 (53, true) (
  .unit 20 (21, false) (
  .unit 21 (32, false) (
  .unit 22 (43, true) (
  .unit 23 (54, true) (
  .split 13 node246 node367))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem accepted : check (origins.map clause) node368 [] = true := by
  decide +kernel

/-- Six pair traces on four columns contradict the clean quartet law. -/
theorem impossible (b : Bits) (clean : AllLegal b) (pairs : HasPairs b) : False :=
  unsat_of_check (origins.map clause) node368 accepted (assignment b) (models b clean pairs origins)

end W390CleanFour
