import KernelBridge

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace W117GlobalFour166
open Green17Bridge

private theorem apMem (m : Nat) (b : Bool) (a d : Nat) (hd : 0 < d)
    (fitD : d ≤ 277 / m) (fitA : a < 278 - m*d) :
    apClause m b a d ∈ apClauses m b := by
  have eqd : d - 1 + 1 = d := by omega
  apply List.mem_flatMap.mpr
  refine ⟨d-1, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_map.mpr
  exact ⟨a, List.mem_range.mpr (by simpa only [eqd] using fitA), by simp only [eqd]⟩

private theorem pairMem (d : Nat) (lo : 0 < d) (hi : d ≤ 139) :
    pairClause d ∈ pairClauses := by
  have eqd : d - 1 + 1 = d := by omega
  exact List.mem_map.mpr ⟨d-1, List.mem_range.mpr (by omega), by simp only [eqd]⟩

def sourceRows : List (CNF.Clause Nat) := [
[(248, false), (250, false), (252, false)],
[(115, false), (120, false), (125, false)],
[(156, false), (165, false), (174, false)],
[(165, false), (174, false), (183, false)],
[(155, false), (165, false), (175, false)],
[(165, false), (175, false), (185, false)],
[(235, false), (248, false), (261, false)],
[(174, false), (188, false), (202, false)],
[(229, false), (245, false), (261, false)],
[(131, false), (148, false), (165, false)],
[(168, false), (187, false), (206, false)],
[(210, false), (229, false), (248, false)],
[(187, false), (208, false), (229, false)],
[(219, false), (240, false), (261, false)],
[(165, false), (188, false), (211, false)],
[(215, false), (238, false), (261, false)],
[(122, false), (148, false), (174, false)],
[(175, false), (202, false), (229, false)],
[(146, false), (174, false), (202, false)],
[(159, false), (187, false), (215, false)],
[(174, false), (202, false), (230, false)],
[(182, false), (211, false), (240, false)],
[(197, false), (229, false), (261, false)],
[(182, false), (215, false), (248, false)],
[(134, false), (168, false), (202, false)],
[(128, false), (165, false), (202, false)],
[(174, false), (211, false), (248, false)],
[(187, false), (224, false), (261, false)],
[(174, false), (212, false), (250, false)],
[(109, false), (148, false), (187, false)],
[(85, false), (125, false), (165, false)],
[(133, false), (174, false), (215, false)],
[(174, false), (215, false), (256, false)],
[(125, false), (168, false), (211, false)],
[(75, false), (120, false), (165, false)],
[(169, false), (215, false), (261, false)],
[(165, false), (213, false), (261, false)],
[(148, false), (198, false), (248, false)],
[(94, false), (148, false), (202, false)],
[(65, false), (120, false), (175, false)],
[(120, false), (184, false), (248, false)],
[(110, false), (175, false), (240, false)],
[(81, false), (148, false), (215, false)],
[(125, false), (193, false), (261, false)],
[(90, false), (165, false), (240, false)],
[(98, false), (174, false), (250, false)],
[(55, false), (142, false), (229, false)],
[(87, false), (174, false), (261, false)],
[(55, false), (148, false), (241, false)],
[(55, false), (158, false), (261, false)],
[(169, true), (170, true), (171, true), (172, true), (173, true), (174, true), (175, true), (176, true), (177, true), (178, true), (179, true), (180, true), (181, true), (182, true), (183, true), (184, true), (185, true)],
[(175, true), (176, true), (177, true), (178, true), (179, true), (180, true), (181, true), (182, true), (183, true), (184, true), (185, true), (186, true), (187, true), (188, true), (189, true), (190, true), (191, true)],
[(190, true), (191, true), (192, true), (193, true), (194, true), (195, true), (196, true), (197, true), (198, true), (199, true), (200, true), (201, true), (202, true), (203, true), (204, true), (205, true), (206, true)],
[(168, true), (170, true), (172, true), (174, true), (176, true), (178, true), (180, true), (182, true), (184, true), (186, true), (188, true), (190, true), (192, true), (194, true), (196, true), (198, true), (200, true)],
[(193, true), (195, true), (197, true), (199, true), (201, true), (203, true), (205, true), (207, true), (209, true), (211, true), (213, true), (215, true), (217, true), (219, true), (221, true), (223, true), (225, true)],
[(144, true), (148, true), (152, true), (156, true), (160, true), (164, true), (168, true), (172, true), (176, true), (180, true), (184, true), (188, true), (192, true), (196, true), (200, true), (204, true), (208, true)],
[(152, true), (156, true), (160, true), (164, true), (168, true), (172, true), (176, true), (180, true), (184, true), (188, true), (192, true), (196, true), (200, true), (204, true), (208, true), (212, true), (216, true)],
[(35, true), (40, true), (45, true), (50, true), (55, true), (60, true), (65, true), (70, true), (75, true), (80, true), (85, true), (90, true), (95, true), (100, true), (105, true), (110, true), (115, true)],
[(170, true), (175, true), (180, true), (185, true), (190, true), (195, true), (200, true), (205, true), (210, true), (215, true), (220, true), (225, true), (230, true), (235, true), (240, true), (245, true), (250, true)],
[(180, true), (185, true), (190, true), (195, true), (200, true), (205, true), (210, true), (215, true), (220, true), (225, true), (230, true), (235, true), (240, true), (245, true), (250, true), (255, true), (260, true)],
[(122, true), (128, true), (134, true), (140, true), (146, true), (152, true), (158, true), (164, true), (170, true), (176, true), (182, true), (188, true), (194, true), (200, true), (206, true), (212, true), (218, true)],
[(160, true), (166, true), (172, true), (178, true), (184, true), (190, true), (196, true), (202, true), (208, true), (214, true), (220, true), (226, true), (232, true), (238, true), (244, true), (250, true), (256, true)],
[(70, true), (80, true), (90, true), (100, true), (110, true), (120, true), (130, true), (140, true), (150, true), (160, true), (170, true), (180, true), (190, true), (200, true), (210, true), (220, true), (230, true)],
[(87, true), (98, true), (109, true), (120, true), (131, true), (142, true), (153, true), (164, true), (175, true), (186, true), (197, true), (208, true), (219, true), (230, true), (241, true), (252, true), (263, true)],
[(29, true), (42, true), (55, true), (68, true), (81, true), (94, true), (107, true), (120, true), (133, true), (146, true), (159, true), (172, true), (185, true), (198, true), (211, true), (224, true), (237, true)],
[(5, true), (20, true), (35, true), (50, true), (65, true), (80, true), (95, true), (110, true), (125, true), (140, true), (155, true), (170, true), (185, true), (200, true), (215, true), (230, true), (245, true)],
[(248, false), (263, false)],
[(244, false), (261, false)],
[(218, false), (248, false)],
[(180, false), (229, false)],
[(174, false), (226, false)],
[(152, false), (215, false)],
[(120, false), (199, false)]
]
def certifiedRows : List (CNF.Clause Nat) := [
[(261, false), (248, false), (229, false), (165, false), (190, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, true), (192, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, true), (192, true), (196, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, true), (192, true), (196, true), (191, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, true), (192, true), (196, true), (191, true), (187, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, true), (192, true), (196, true), (191, true), (187, true), (189, false), (206, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, true), (192, true), (196, true), (191, true), (187, true), (189, false), (206, true), (204, false), (178, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, true), (192, true), (196, true), (191, true), (187, true), (189, false), (206, true), (204, false), (178, true), (172, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, true), (192, true), (196, true), (191, true), (187, true), (189, false), (206, true), (204, false), (178, true), (172, true), (176, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, true), (192, true), (196, true), (191, true), (187, true), (189, false), (206, true), (204, true), (201, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, true), (192, true), (196, true), (191, true), (187, true), (189, true)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, true), (209, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, true), (209, true), (201, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, true), (209, true), (201, true), (217, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, true), (209, true), (201, true), (217, true), (221, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, true), (209, true), (201, true), (217, true), (221, true), (223, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, true), (105, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, true), (105, true), (35, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, true), (50, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, true), (50, true), (35, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, true), (50, true), (35, true), (20, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, true), (50, true), (35, true), (20, true), (5, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, true), (130, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, true), (130, true), (150, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, true), (130, true), (150, true), (160, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, true), (250, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, true), (250, true), (260, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, true), (250, true), (260, true), (255, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true), (237, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true), (237, true), (250, false), (55, false), (164, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true), (237, true), (250, false), (55, false), (164, true), (153, false), (168, false), (140, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true), (237, true), (250, false), (55, false), (164, true), (153, false), (168, false), (140, true), (194, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true), (237, true), (250, false), (55, false), (164, true), (153, false), (168, true), (216, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true), (237, true), (250, false), (55, false), (164, true), (153, false), (168, true), (216, true), (192, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true), (237, true), (250, false), (55, false), (164, true), (153, false), (168, true), (216, true), (192, true), (204, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true), (237, true), (250, false), (55, false), (164, true), (153, true), (186, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true), (237, true), (250, false), (55, false), (164, true), (153, true), (186, true), (219, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true), (237, true), (250, false), (55, true), (42, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true), (237, true), (250, false), (55, true), (42, true), (29, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true), (237, true), (250, true)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, true), (144, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, true), (144, true), (164, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, true), (144, true), (164, true), (168, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, true), (144, true), (164, true), (168, true), (204, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, true), (144, true), (164, true), (168, true), (204, true), (192, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, true), (220, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, true), (220, true), (214, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, true), (220, true), (214, true), (232, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, true), (220, true), (214, true), (232, true), (250, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, true), (188, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, true), (188, true), (191, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, true), (188, true), (191, true), (181, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, true), (188, true), (191, true), (181, true), (186, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, true), (188, true), (191, true), (181, true), (186, true), (177, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, true), (188, true), (191, true), (181, true), (186, true), (177, true), (179, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, true), (188, true), (191, true), (181, true), (186, true), (177, true), (179, true), (189, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, true), (181, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, true), (181, true), (171, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, true), (181, true), (171, true), (183, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, true), (181, true), (171, true), (183, true), (177, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, true), (181, true), (171, true), (183, true), (177, true), (173, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, true), (181, true), (171, true), (183, true), (177, true), (173, true), (179, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, true), (205, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, true), (205, true), (220, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, true), (205, true), (220, true), (230, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, true), (205, true), (220, true), (230, true), (225, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, true), (205, true), (220, true), (230, true), (225, true), (240, false)],
[(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, true), (205, true), (220, true), (230, true), (225, true), (240, true), (250, false)]
]
def signedGuard : List (Nat × Bool) := [(261, true), (248, true), (229, true), (165, true)]
def guardUnits : List (CNF.Clause Nat) := signedGuard.map fun p => [p]

private theorem sourceModels (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    ∀ c ∈ sourceRows, c.eval f = true := by
  rw [CNF.eval, counterexampleCNF, List.all_toArray, List.all_eq_true] at hf
  intro c hc
  simp only [sourceRows, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (apClause 2 false 248 2).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 248 2 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 115 5).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 115 5 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 156 9).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 156 9 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 165 9).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 165 9 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 155 10).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 155 10 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 165 10).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 165 10 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 235 13).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 235 13 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 174 14).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 174 14 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 229 16).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 229 16 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 131 17).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 131 17 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 168 19).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 168 19 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 210 19).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 210 19 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 187 21).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 187 21 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 219 21).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 219 21 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 165 23).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 165 23 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 215 23).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 215 23 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 122 26).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 122 26 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 175 27).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 175 27 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 146 28).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 146 28 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 159 28).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 159 28 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 174 28).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 174 28 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 182 29).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 182 29 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 197 32).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 197 32 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 182 33).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 182 33 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 134 34).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 134 34 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 128 37).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 128 37 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 174 37).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 174 37 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 187 37).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 187 37 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 174 38).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 174 38 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 109 39).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 109 39 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 85 40).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 85 40 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 133 41).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 133 41 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 174 41).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 174 41 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 125 43).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 125 43 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 75 45).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 75 45 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 169 46).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 169 46 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 165 48).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 165 48 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 148 50).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 148 50 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 94 54).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 94 54 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 65 55).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 65 55 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 120 64).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 120 64 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 110 65).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 110 65 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 81 67).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 81 67 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 125 68).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 125 68 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 90 75).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 90 75 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 98 76).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 98 76 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 55 87).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 55 87 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 87 87).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 87 87 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 55 93).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 55 93 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 55 103).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 55 103 (by decide) (by decide) (by decide)))
  · change (apClause 16 true 169 1).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 169 1 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 175 1).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 175 1 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 190 1).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 190 1 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 168 2).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 168 2 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 193 2).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 193 2 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 144 4).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 144 4 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 152 4).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 152 4 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 35 5).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 35 5 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 170 5).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 170 5 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 180 5).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 180 5 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 122 6).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 122 6 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 160 6).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 160 6 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 70 10).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 70 10 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 87 11).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 87 11 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 29 13).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 29 13 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 5 15).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 5 15 (by decide) (by decide) (by decide))))
  · change (pairClause 15).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 15 (by decide) (by decide)))))
  · change (pairClause 17).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 17 (by decide) (by decide)))))
  · change (pairClause 30).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 30 (by decide) (by decide)))))
  · change (pairClause 49).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 49 (by decide) (by decide)))))
  · change (pairClause 52).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 52 (by decide) (by decide)))))
  · change (pairClause 63).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 63 (by decide) (by decide)))))
  · change (pairClause 79).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 79 (by decide) (by decide)))))

def localFormula : CNF Nat := ⟨(sourceRows ++ (certifiedRows ++ guardUnits)).toArray⟩

def steps : List RUP.Step := [
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, true), (192, true), (196, true), (191, true), (187, true), (189, false), (206, true), (204, false)], [70, 41, 15, 22, 27, 34, 102, 103, 54, 104]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, true), (192, true), (196, true), (191, true), (187, true), (189, false), (206, true)], [23, 18, 73, 44, 181, 53, 105]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, true), (192, true), (196, true), (191, true), (187, true), (189, false)], [101, 182]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, true), (192, true), (196, true), (191, true), (187, true)], [106, 183]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, true), (192, true), (196, true), (191, true)], [100, 184]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, true), (192, true), (196, true)], [99, 185]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, true), (192, true)], [98, 186]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true), (186, true)], [97, 187]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true), (198, true)], [96, 188]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false), (194, true)], [95, 189]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true), (211, false)], [94, 190]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true), (207, true)], [23, 37, 14, 73, 44, 191, 107, 108, 109, 110, 55, 111]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false), (203, true)], [93, 192]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true), (40, false)], [92, 193]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true), (55, true)], [42, 45, 35, 40, 2, 31, 194, 112, 58, 113]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true), (45, true)], [91, 195]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true), (60, true)], [90, 196]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false), (50, true)], [89, 197]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true), (125, false)], [88, 198]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false), (95, true)], [9, 5, 6, 42, 40, 199, 114, 115, 116, 66, 117]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true), (120, false)], [87, 200]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true), (70, true)], [12, 70, 42, 45, 201, 118, 119, 63, 120]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true), (140, true)], [86, 202]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true), (80, true)], [85, 203]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false), (100, true)], [84, 204]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true), (240, false)], [83, 205]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true), (225, true)], [7, 9, 12, 70, 6, 206, 121, 122, 60, 123]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true), (230, true)], [82, 207]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true), (205, true)], [81, 208]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true), (220, true)], [80, 209]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true), (215, true)], [79, 210]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true), (195, true)], [78, 211]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false), (200, true)], [77, 212]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, false)], [76, 213]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true), (237, true), (250, false), (55, false), (164, true), (153, false), (168, false)], [69, 24, 72, 8, 19, 26, 17, 29, 50, 11, 25, 139, 61, 140]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true), (237, true), (250, false), (55, false), (164, true), (153, false)], [70, 72, 3, 13, 8, 29, 215, 141, 142, 57, 143]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true), (237, true), (250, false), (55, false), (164, true)], [67, 23, 48, 13, 21, 10, 30, 1, 46, 47, 49, 216, 144, 64, 145]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true), (237, true), (250, false), (55, false)], [138, 217]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true), (237, true), (250, false)], [27, 32, 20, 28, 19, 38, 39, 43, 218, 146, 65, 147]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true), (237, true)], [148, 219]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true), (120, true)], [137, 220]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true), (68, true)], [136, 221]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false), (107, true)], [135, 222]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false), (148, false)], [134, 223]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true), (202, false)], [70, 72, 3, 13, 8, 224, 149, 150, 151, 152, 56, 153]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true), (166, true)], [68, 16, 33, 71, 13, 225, 154, 155, 156, 62, 157]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true), (160, true)], [133, 226]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false), (196, true)], [132, 227]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false), (187, false)], [131, 228]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true), (174, false)], [70, 24, 4, 229, 158, 159, 160, 161, 162, 163, 52, 164]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true), (176, true)], [70, 24, 36, 230, 165, 166, 167, 168, 169, 51, 170]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true), (184, true)], [130, 231]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true), (178, true)], [129, 232]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false), (172, true)], [128, 233]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true), (215, false)], [127, 234]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true), (185, true)], [7, 9, 12, 70, 235, 171, 172, 173, 174, 175, 59, 176]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true), (195, true)], [126, 236]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true), (200, true)], [125, 237]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true), (175, true)], [124, 238]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, true)], [214, 239]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true)], [75, 240]),
  ([(261, false), (248, false), (229, false), (165, false)], [74, 241]),
  ([], [177, 178, 179, 180, 242])
]

private theorem checked : RUP.replay localFormula.clauses steps = true := by decide +kernel

theorem assemble (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (cert : ∀ c ∈ certifiedRows, c.eval f = true)
    (holds : ∀ p ∈ signedGuard, f p.1 = p.2) : False := by
  have hno := RUP.sound localFormula steps checked f
  have yes : localFormula.eval f = true := by
    rw [CNF.eval, localFormula, List.all_toArray, List.all_eq_true]
    intro c hc
    rcases List.mem_append.mp hc with src | more
    · exact sourceModels f hf c src
    rcases List.mem_append.mp more with proved | unit
    · exact cert c proved
    rcases List.mem_map.mp unit with ⟨p, hp, rfl⟩
    rcases p with ⟨v,b⟩
    exact List.any_eq_true.mpr ⟨(v,b), by simp, by simp [holds (v,b) hp]⟩
  rw [yes] at hno
  cases hno

end W117GlobalFour166
#print axioms W117GlobalFour166.assemble
