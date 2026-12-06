prelude
import Spec139
import PackedCover

namespace Fleet687.Exact139
set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

private def blocked_p2r0_p3r1_p5r3_p7r5_p11r0_p13r0_phase : Profile := [(13,0), (11,0), (7,5), (5,3), (3,1), (2,0)]
private def blocked_p2r0_p3r1_p5r3_p7r5_p11r0_p13r0_sites : Profile := [(9,51), (15,30), (17,27), (21,43), (27,50), (29,27), (35,27), (41,21), (45,52), (51,49), (57,48), (59,31), (69,57), (71,39), (81,57), (87,47), (95,45), (101,51), (105,57), (107,50), (111,63), (119,54), (125,57), (129,65), (135,62), (137,57), (141,64), (147,70), (149,65), (155,63), (161,66), (167,65), (171,69), (177,58), (179,60), (185,67), (189,71), (191,65), (197,43), (207,76), (219,51), (225,70), (227,60), (237,79), (239,42), (245,61), (249,71), (251,59), (255,73), (261,73), (267,67), (269,55), (279,64), (281,47), (287,43), (291,59), (305,47), (309,60), (311,54), (315,53), (317,47), (321,55), (329,48), (335,46), (339,44), (345,46), (347,46), (357,46), (359,47), (365,41), (371,43), (375,35), (381,37), (387,34), (389,41), (395,31), (399,29), (401,34), (405,40)]
private def blocked_p2r0_p3r1_p5r3_p7r5_p11r0_p13r0_caps : Profile := [(17,287), (19,284), (23,245), (29,216), (31,183), (37,173), (41,177), (43,198), (47,153), (53,138), (59,133), (61,126), (67,124), (71,127), (73,117), (79,118), (83,118), (89,115), (97,110), (101,110), (103,111), (107,105), (109,111), (113,100), (127,104), (131,91), (137,87), (139,104)]
private theorem blocked_p2r0_p3r1_p5r3_p7r5_p11r0_p13r0_check : Fleet687.PackedRows.packedOK spec blocked_p2r0_p3r1_p5r3_p7r5_p11r0_p13r0_phase blocked_p2r0_p3r1_p5r3_p7r5_p11r0_p13r0_sites blocked_p2r0_p3r1_p5r3_p7r5_p11r0_p13r0_caps = true :=
  by decide +kernel
theorem blocked_p2r0_p3r1_p5r3_p7r5_p11r0_p13r0 : BlockedFromPrimes [(13,0), (11,0), (7,5), (5,3), (3,1), (2,0)] :=
  blockedFromPrimes_of_leaf blocked_p2r0_p3r1_p5r3_p7r5_p11r0_p13r0_phase blocked_p2r0_p3r1_p5r3_p7r5_p11r0_p13r0_sites blocked_p2r0_p3r1_p5r3_p7r5_p11r0_p13r0_caps
    (Fleet687.PackedRows.leaf_of_packed _ _ _ blocked_p2r0_p3r1_p5r3_p7r5_p11r0_p13r0_check)

end Fleet687.Exact139

#print axioms Fleet687.Exact139.blocked_p2r0_p3r1_p5r3_p7r5_p11r0_p13r0
