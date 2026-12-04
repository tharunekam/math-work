import PhysicalSymmetry35Review

/-!
Exact saved NW three-hole catalog transpose normalization.

The 658 compact row indices retain their distinct original indices in the
662-row source catalog. The representative list is exactly the lower-flag
choice used by the saved final 329-literal normalization clause.

The transpose table is certified once as adjacent even/odd swaps. Its bound,
involution and absence of fixed indices follow by symbolic arithmetic; the
representative ordering test reuses that formula. Other retained finite table
facts and two representative-list identities use explicit kernel-mode decide.
Representative cardinality and membership use an injective even-index
enumeration. Normalization membership uses order, involution and absence of
fixed indices. The physical lemma retains IsPacking 35 F, equal corner
budgets (3,3,3,3), and exact NW catalog membership as explicit premises. It
chooses F or the full-board transpose of F; it never assumes a packing is
itself invariant.

V5 UNCOMPILED CANDIDATE: Full V4 exited -9 with OOM evidence in run
47274716696. Its F/G/H prefixes then each timed out at 180 seconds in run
47279022803 with zero recorded memory events and no internal diagnostics.
V5 changes only the parity-certificate proof body: a closed list scan yields
pointwise facts, and array extensionality derives the same Array.ofFn equality
without deciding that generated-array equality. All 26 theorem statements,
definitions, literal data, imports, options and reports remain unchanged.
No specific failed internal command or improved resource bound is inferred.
This candidate needs a bounded certificate-prefix check before a full retry.
No kernel acceptance, catalog completeness, auxiliary-variable extension,
UNSAT or official target result is claimed.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open OMA.S_oeis_a214294

namespace Packing35.PatternNormalizationReview

abbrev PatternIndex := Fin 658

/-- Original catalog index followed by three local codes 64*r+c. -/
def catalogRows : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (0, 3, 8, 13),
  (1, 192, 512, 832),
  (2, 3, 8, 11),
  (3, 192, 512, 704),
  (4, 3, 8, 199),
  (5, 192, 451, 512),
  (6, 3, 5, 7),
  (7, 192, 320, 448),
  (8, 3, 5, 133),
  (9, 192, 320, 322),
  (10, 3, 6, 13),
  (11, 192, 384, 832),
  (12, 3, 6, 11),
  (13, 192, 384, 704),
  (14, 3, 6, 450),
  (15, 135, 192, 384),
  (16, 3, 69, 450),
  (17, 135, 192, 321),
  (18, 3, 136, 197),
  (19, 192, 323, 514),
  (20, 3, 68, 257),
  (21, 68, 192, 257),
  (22, 3, 131, 192),
  (23, 3, 192, 194),
  (24, 3, 131, 257),
  (25, 68, 192, 194),
  (28, 3, 79, 194),
  (29, 131, 192, 961),
  (30, 3, 80, 194),
  (31, 131, 192, 1025),
  (32, 3, 143, 194),
  (33, 131, 192, 962),
  (34, 3, 144, 194),
  (35, 131, 192, 1026),
  (36, 3, 194, 208),
  (37, 131, 192, 1027),
  (38, 3, 194, 271),
  (39, 131, 192, 964),
  (40, 3, 194, 335),
  (41, 131, 192, 965),
  (42, 3, 194, 336),
  (43, 131, 192, 1029),
  (44, 3, 194, 399),
  (45, 131, 192, 966),
  (46, 3, 194, 463),
  (47, 131, 192, 967),
  (48, 3, 194, 464),
  (49, 131, 192, 1031),
  (50, 3, 194, 528),
  (51, 131, 192, 1032),
  (52, 3, 194, 592),
  (53, 131, 192, 1033),
  (54, 3, 194, 655),
  (55, 131, 192, 970),
  (56, 3, 194, 656),
  (57, 131, 192, 1034),
  (58, 3, 194, 719),
  (59, 131, 192, 971),
  (60, 3, 194, 720),
  (61, 131, 192, 1035),
  (62, 3, 194, 783),
  (63, 131, 192, 972),
  (64, 3, 194, 784),
  (65, 131, 192, 1036),
  (66, 3, 194, 847),
  (67, 131, 192, 973),
  (68, 3, 194, 848),
  (69, 131, 192, 1037),
  (70, 3, 194, 911),
  (71, 131, 192, 974),
  (72, 3, 194, 912),
  (73, 131, 192, 1038),
  (74, 3, 194, 960),
  (75, 15, 131, 192),
  (76, 3, 194, 962),
  (77, 131, 143, 192),
  (78, 3, 194, 965),
  (79, 131, 192, 335),
  (80, 3, 194, 966),
  (81, 131, 192, 399),
  (82, 3, 194, 968),
  (83, 131, 192, 527),
  (84, 3, 194, 969),
  (85, 131, 192, 591),
  (86, 3, 194, 970),
  (87, 131, 192, 655),
  (88, 3, 194, 971),
  (89, 131, 192, 719),
  (90, 3, 194, 972),
  (91, 131, 192, 783),
  (92, 3, 194, 973),
  (93, 131, 192, 847),
  (94, 3, 194, 974),
  (95, 131, 192, 911),
  (96, 3, 194, 975),
  (97, 131, 192, 975),
  (98, 3, 194, 976),
  (99, 131, 192, 1039),
  (100, 3, 194, 1025),
  (101, 80, 131, 192),
  (102, 3, 194, 1029),
  (103, 131, 192, 336),
  (104, 3, 194, 1030),
  (105, 131, 192, 400),
  (106, 3, 194, 1031),
  (107, 131, 192, 464),
  (108, 3, 194, 1033),
  (109, 131, 192, 592),
  (110, 3, 194, 1034),
  (111, 131, 192, 656),
  (112, 3, 194, 1035),
  (113, 131, 192, 720),
  (114, 3, 194, 1036),
  (115, 131, 192, 784),
  (116, 3, 194, 1037),
  (117, 131, 192, 848),
  (118, 3, 194, 1038),
  (119, 131, 192, 912),
  (120, 3, 194, 1039),
  (121, 131, 192, 976),
  (122, 3, 194, 1040),
  (123, 131, 192, 1040),
  (124, 3, 194, 270),
  (125, 131, 192, 900),
  (126, 3, 194, 334),
  (127, 131, 192, 901),
  (128, 3, 194, 397),
  (129, 131, 192, 838),
  (130, 3, 194, 461),
  (131, 131, 192, 839),
  (132, 3, 194, 462),
  (133, 131, 192, 903),
  (134, 3, 194, 525),
  (135, 131, 192, 840),
  (136, 3, 194, 653),
  (137, 131, 192, 842),
  (138, 3, 194, 654),
  (139, 131, 192, 906),
  (140, 3, 194, 717),
  (141, 131, 192, 843),
  (142, 3, 194, 718),
  (143, 131, 192, 907),
  (144, 3, 194, 782),
  (145, 131, 192, 908),
  (146, 3, 194, 842),
  (147, 131, 192, 653),
  (148, 3, 194, 843),
  (149, 131, 192, 717),
  (150, 3, 194, 844),
  (151, 131, 192, 781),
  (152, 3, 194, 845),
  (153, 131, 192, 845),
  (154, 3, 194, 846),
  (155, 131, 192, 909),
  (156, 3, 194, 898),
  (157, 131, 142, 192),
  (158, 3, 194, 904),
  (159, 131, 192, 526),
  (160, 3, 194, 905),
  (161, 131, 192, 590),
  (162, 3, 194, 906),
  (163, 131, 192, 654),
  (164, 3, 194, 907),
  (165, 131, 192, 718),
  (166, 3, 194, 908),
  (167, 131, 192, 782),
  (168, 3, 194, 909),
  (169, 131, 192, 846),
  (170, 3, 194, 910),
  (171, 131, 192, 910),
  (172, 3, 11, 194),
  (173, 131, 192, 704),
  (174, 3, 76, 194),
  (175, 131, 192, 769),
  (176, 3, 194, 332),
  (177, 131, 192, 773),
  (178, 3, 194, 396),
  (179, 131, 192, 774),
  (180, 3, 194, 460),
  (181, 131, 192, 775),
  (182, 3, 194, 588),
  (183, 131, 192, 777),
  (184, 3, 194, 652),
  (185, 131, 192, 778),
  (186, 3, 194, 711),
  (187, 131, 192, 459),
  (188, 3, 194, 714),
  (189, 131, 192, 651),
  (190, 3, 194, 715),
  (191, 131, 192, 715),
  (192, 3, 194, 773),
  (193, 131, 192, 332),
  (194, 3, 194, 774),
  (195, 131, 192, 396),
  (196, 3, 194, 775),
  (197, 131, 192, 460),
  (198, 3, 194, 778),
  (199, 131, 192, 652),
  (200, 3, 194, 779),
  (201, 131, 192, 716),
  (202, 3, 194, 780),
  (203, 131, 192, 780),
  (204, 3, 138, 194),
  (205, 131, 192, 642),
  (206, 3, 194, 457),
  (207, 131, 192, 583),
  (208, 3, 194, 522),
  (209, 131, 192, 648),
  (210, 3, 194, 647),
  (211, 131, 192, 458),
  (212, 3, 194, 327),
  (213, 131, 192, 453),
  (214, 3, 194, 328),
  (215, 131, 192, 517),
  (216, 3, 194, 391),
  (217, 131, 192, 454),
  (218, 3, 194, 448),
  (219, 7, 131, 192),
  (220, 3, 194, 450),
  (221, 131, 135, 192),
  (222, 3, 70, 194),
  (223, 131, 192, 385),
  (224, 68, 194, 195),
  (225, 131, 195, 257),
  (226, 0, 1, 2),
  (227, 0, 64, 128),
  (228, 0, 1, 128),
  (229, 0, 2, 64),
  (232, 0, 2, 15),
  (233, 0, 128, 960),
  (234, 0, 2, 16),
  (235, 0, 128, 1024),
  (236, 0, 2, 80),
  (237, 0, 128, 1025),
  (238, 0, 2, 143),
  (239, 0, 128, 962),
  (240, 0, 2, 144),
  (241, 0, 128, 1026),
  (242, 0, 2, 335),
  (243, 0, 128, 965),
  (244, 0, 2, 336),
  (245, 0, 128, 1029),
  (246, 0, 2, 399),
  (247, 0, 128, 966),
  (248, 0, 2, 400),
  (249, 0, 128, 1030),
  (250, 0, 2, 463),
  (251, 0, 128, 967),
  (252, 0, 2, 464),
  (253, 0, 128, 1031),
  (254, 0, 2, 527),
  (255, 0, 128, 968),
  (256, 0, 2, 528),
  (257, 0, 128, 1032),
  (258, 0, 2, 591),
  (259, 0, 128, 969),
  (260, 0, 2, 592),
  (261, 0, 128, 1033),
  (262, 0, 2, 655),
  (263, 0, 128, 970),
  (264, 0, 2, 656),
  (265, 0, 128, 1034),
  (266, 0, 2, 719),
  (267, 0, 128, 971),
  (268, 0, 2, 720),
  (269, 0, 128, 1035),
  (270, 0, 2, 783),
  (271, 0, 128, 972),
  (272, 0, 2, 784),
  (273, 0, 128, 1036),
  (274, 0, 2, 847),
  (275, 0, 128, 973),
  (276, 0, 2, 848),
  (277, 0, 128, 1037),
  (278, 0, 2, 911),
  (279, 0, 128, 974),
  (280, 0, 2, 912),
  (281, 0, 128, 1038),
  (282, 0, 2, 963),
  (283, 0, 128, 207),
  (284, 0, 2, 965),
  (285, 0, 128, 335),
  (286, 0, 2, 966),
  (287, 0, 128, 399),
  (288, 0, 2, 967),
  (289, 0, 128, 463),
  (290, 0, 2, 968),
  (291, 0, 128, 527),
  (292, 0, 2, 969),
  (293, 0, 128, 591),
  (294, 0, 2, 970),
  (295, 0, 128, 655),
  (296, 0, 2, 971),
  (297, 0, 128, 719),
  (298, 0, 2, 972),
  (299, 0, 128, 783),
  (300, 0, 2, 973),
  (301, 0, 128, 847),
  (302, 0, 2, 974),
  (303, 0, 128, 911),
  (304, 0, 2, 975),
  (305, 0, 128, 975),
  (306, 0, 2, 976),
  (307, 0, 128, 1039),
  (308, 0, 2, 1028),
  (309, 0, 128, 272),
  (310, 0, 2, 1029),
  (311, 0, 128, 336),
  (312, 0, 2, 1030),
  (313, 0, 128, 400),
  (314, 0, 2, 1031),
  (315, 0, 128, 464),
  (316, 0, 2, 1032),
  (317, 0, 128, 528),
  (318, 0, 2, 1033),
  (319, 0, 128, 592),
  (320, 0, 2, 1034),
  (321, 0, 128, 656),
  (322, 0, 2, 1035),
  (323, 0, 128, 720),
  (324, 0, 2, 1036),
  (325, 0, 128, 784),
  (326, 0, 2, 1037),
  (327, 0, 128, 848),
  (328, 0, 2, 1038),
  (329, 0, 128, 912),
  (330, 0, 2, 1039),
  (331, 0, 128, 976),
  (332, 0, 2, 1040),
  (333, 0, 128, 1040),
  (334, 0, 2, 13),
  (335, 0, 128, 832),
  (336, 0, 2, 77),
  (337, 0, 128, 833),
  (338, 0, 2, 78),
  (339, 0, 128, 897),
  (340, 0, 2, 141),
  (341, 0, 128, 834),
  (342, 0, 2, 142),
  (343, 0, 128, 898),
  (344, 0, 2, 333),
  (345, 0, 128, 837),
  (346, 0, 2, 397),
  (347, 0, 128, 838),
  (348, 0, 2, 398),
  (349, 0, 128, 902),
  (350, 0, 2, 461),
  (351, 0, 128, 839),
  (352, 0, 2, 462),
  (353, 0, 128, 903),
  (354, 0, 2, 525),
  (355, 0, 128, 840),
  (356, 0, 2, 526),
  (357, 0, 128, 904),
  (358, 0, 2, 589),
  (359, 0, 128, 841),
  (360, 0, 2, 590),
  (361, 0, 128, 905),
  (362, 0, 2, 653),
  (363, 0, 128, 842),
  (364, 0, 2, 654),
  (365, 0, 128, 906),
  (366, 0, 2, 717),
  (367, 0, 128, 843),
  (368, 0, 2, 718),
  (369, 0, 128, 907),
  (370, 0, 2, 781),
  (371, 0, 128, 844),
  (372, 0, 2, 782),
  (373, 0, 128, 908),
  (374, 0, 2, 832),
  (375, 0, 13, 128),
  (376, 0, 2, 837),
  (377, 0, 128, 333),
  (378, 0, 2, 838),
  (379, 0, 128, 397),
  (380, 0, 2, 839),
  (381, 0, 128, 461),
  (382, 0, 2, 841),
  (383, 0, 128, 589),
  (384, 0, 2, 842),
  (385, 0, 128, 653),
  (386, 0, 2, 843),
  (387, 0, 128, 717),
  (388, 0, 2, 844),
  (389, 0, 128, 781),
  (390, 0, 2, 845),
  (391, 0, 128, 845),
  (392, 0, 2, 846),
  (393, 0, 128, 909),
  (394, 0, 2, 896),
  (395, 0, 14, 128),
  (396, 0, 2, 897),
  (397, 0, 78, 128),
  (398, 0, 2, 898),
  (399, 0, 128, 142),
  (400, 0, 2, 901),
  (401, 0, 128, 334),
  (402, 0, 2, 902),
  (403, 0, 128, 398),
  (404, 0, 2, 903),
  (405, 0, 128, 462),
  (406, 0, 2, 904),
  (407, 0, 128, 526),
  (408, 0, 2, 905),
  (409, 0, 128, 590),
  (410, 0, 2, 906),
  (411, 0, 128, 654),
  (412, 0, 2, 907),
  (413, 0, 128, 718),
  (414, 0, 2, 908),
  (415, 0, 128, 782),
  (416, 0, 2, 909),
  (417, 0, 128, 846),
  (418, 0, 2, 910),
  (419, 0, 128, 910),
  (420, 0, 2, 268),
  (421, 0, 128, 772),
  (422, 0, 2, 332),
  (423, 0, 128, 773),
  (424, 0, 2, 459),
  (425, 0, 128, 711),
  (426, 0, 2, 460),
  (427, 0, 128, 775),
  (428, 0, 2, 523),
  (429, 0, 128, 712),
  (430, 0, 2, 524),
  (431, 0, 128, 776),
  (432, 0, 2, 587),
  (433, 0, 128, 713),
  (434, 0, 2, 651),
  (435, 0, 128, 714),
  (436, 0, 2, 652),
  (437, 0, 128, 778),
  (438, 0, 2, 704),
  (439, 0, 11, 128),
  (440, 0, 2, 705),
  (441, 0, 75, 128),
  (442, 0, 2, 706),
  (443, 0, 128, 139),
  (444, 0, 2, 710),
  (445, 0, 128, 395),
  (446, 0, 2, 712),
  (447, 0, 128, 523),
  (448, 0, 2, 713),
  (449, 0, 128, 587),
  (450, 0, 2, 714),
  (451, 0, 128, 651),
  (452, 0, 2, 715),
  (453, 0, 128, 715),
  (454, 0, 2, 716),
  (455, 0, 128, 779),
  (456, 0, 2, 770),
  (457, 0, 128, 140),
  (458, 0, 2, 773),
  (459, 0, 128, 332),
  (460, 0, 2, 774),
  (461, 0, 128, 396),
  (462, 0, 2, 775),
  (463, 0, 128, 460),
  (464, 0, 2, 776),
  (465, 0, 128, 524),
  (466, 0, 2, 777),
  (467, 0, 128, 588),
  (468, 0, 2, 778),
  (469, 0, 128, 652),
  (470, 0, 2, 779),
  (471, 0, 128, 716),
  (472, 0, 2, 780),
  (473, 0, 128, 780),
  (474, 0, 2, 9),
  (475, 0, 128, 576),
  (476, 0, 2, 329),
  (477, 0, 128, 581),
  (478, 0, 2, 393),
  (479, 0, 128, 582),
  (480, 0, 2, 394),
  (481, 0, 128, 646),
  (482, 0, 2, 458),
  (483, 0, 128, 647),
  (484, 0, 2, 584),
  (485, 0, 128, 521),
  (486, 0, 2, 585),
  (487, 0, 128, 585),
  (488, 0, 2, 586),
  (489, 0, 128, 649),
  (490, 0, 2, 644),
  (491, 0, 128, 266),
  (492, 0, 2, 647),
  (493, 0, 128, 458),
  (494, 0, 2, 648),
  (495, 0, 128, 522),
  (496, 0, 2, 649),
  (497, 0, 128, 586),
  (498, 0, 2, 650),
  (499, 0, 128, 650),
  (500, 0, 2, 135),
  (501, 0, 128, 450),
  (502, 0, 2, 136),
  (503, 0, 128, 514),
  (504, 0, 2, 327),
  (505, 0, 128, 453),
  (506, 0, 2, 448),
  (507, 0, 7, 128),
  (508, 0, 2, 450),
  (509, 0, 128, 135),
  (510, 0, 2, 517),
  (511, 0, 128, 328),
  (512, 0, 2, 518),
  (513, 0, 128, 392),
  (514, 0, 2, 519),
  (515, 0, 128, 456),
  (516, 0, 2, 70),
  (517, 0, 128, 385),
  (518, 0, 2, 198),
  (519, 0, 128, 387),
  (520, 0, 2, 261),
  (521, 0, 128, 324),
  (522, 0, 2, 262),
  (523, 0, 128, 388),
  (524, 0, 2, 3),
  (525, 0, 128, 192),
  (526, 0, 2, 260),
  (527, 0, 128, 260),
  (528, 0, 66, 327),
  (529, 0, 129, 453),
  (530, 0, 66, 453),
  (531, 0, 129, 327),
  (532, 0, 66, 261),
  (533, 0, 129, 324),
  (534, 0, 66, 262),
  (535, 0, 129, 388),
  (536, 0, 66, 67),
  (537, 0, 129, 193),
  (538, 0, 66, 130),
  (539, 0, 129, 130),
  (540, 0, 7, 130),
  (541, 0, 130, 448),
  (542, 0, 130, 133),
  (543, 0, 130, 322),
  (544, 0, 130, 131),
  (545, 0, 130, 194),
  (546, 1, 8, 13),
  (547, 64, 512, 832),
  (548, 1, 8, 11),
  (549, 64, 512, 704),
  (550, 1, 8, 199),
  (551, 64, 451, 512),
  (552, 1, 5, 7),
  (553, 64, 320, 448),
  (554, 1, 5, 133),
  (555, 64, 320, 322),
  (556, 1, 6, 13),
  (557, 64, 384, 832),
  (558, 1, 6, 11),
  (559, 64, 384, 704),
  (560, 1, 136, 197),
  (561, 64, 323, 514),
  (562, 1, 322, 323),
  (563, 64, 133, 197),
  (564, 1, 322, 386),
  (565, 64, 133, 134),
  (566, 1, 323, 384),
  (567, 6, 64, 197),
  (568, 1, 137, 384),
  (569, 6, 64, 578),
  (570, 1, 384, 576),
  (571, 6, 9, 64),
  (572, 1, 384, 577),
  (573, 6, 64, 73),
  (574, 1, 135, 384),
  (575, 6, 64, 450),
  (576, 1, 384, 513),
  (577, 6, 64, 72),
  (578, 1, 384, 515),
  (579, 6, 64, 200),
  (580, 1, 192, 194),
  (581, 3, 64, 131),
  (582, 1, 257, 450),
  (583, 64, 68, 135),
  (584, 1, 257, 387),
  (585, 64, 68, 198),
  (586, 1, 137, 258),
  (587, 64, 132, 578),
  (588, 1, 135, 258),
  (589, 64, 132, 450),
  (590, 1, 258, 327),
  (591, 64, 132, 453),
  (592, 1, 258, 453),
  (593, 64, 132, 327),
  (594, 1, 134, 258),
  (595, 64, 132, 386),
  (596, 1, 260, 449),
  (597, 64, 71, 260),
  (598, 1, 260, 322),
  (599, 64, 133, 260),
  (600, 1, 2, 68),
  (601, 64, 128, 257),
  (602, 1, 2, 65),
  (603, 64, 65, 128),
  (604, 65, 68, 132),
  (605, 65, 257, 258),
  (606, 65, 131, 195),
  (607, 65, 194, 195),
  (608, 65, 132, 450),
  (609, 65, 135, 258),
  (610, 65, 132, 453),
  (611, 65, 258, 327),
  (612, 65, 132, 514),
  (613, 65, 136, 258),
  (614, 65, 132, 260),
  (615, 65, 258, 260),
  (616, 65, 66, 449),
  (617, 65, 71, 129),
  (618, 65, 66, 322),
  (619, 65, 129, 133),
  (620, 65, 66, 67),
  (621, 65, 129, 193),
  (622, 3, 65, 129),
  (623, 65, 66, 192),
  (624, 65, 66, 130),
  (625, 65, 129, 130),
  (626, 3, 11, 66),
  (627, 129, 192, 704),
  (628, 3, 66, 75),
  (629, 129, 192, 705),
  (630, 3, 66, 139),
  (631, 129, 192, 706),
  (632, 3, 66, 137),
  (633, 129, 192, 578),
  (634, 3, 66, 136),
  (635, 129, 192, 514),
  (636, 3, 66, 327),
  (637, 129, 192, 453),
  (638, 3, 66, 453),
  (639, 129, 192, 327),
  (640, 3, 66, 261),
  (641, 129, 192, 324),
  (642, 3, 66, 262),
  (643, 129, 192, 388),
  (644, 66, 67, 68),
  (645, 129, 193, 257),
  (646, 66, 130, 257),
  (647, 68, 129, 130),
  (648, 68, 130, 194),
  (649, 130, 131, 257),
  (650, 130, 131, 135),
  (651, 130, 194, 450),
  (652, 130, 131, 136),
  (653, 130, 194, 514),
  (654, 130, 131, 327),
  (655, 130, 194, 453),
  (656, 130, 131, 391),
  (657, 130, 194, 454),
  (658, 130, 131, 450),
  (659, 130, 135, 194),
  (660, 130, 131, 260),
  (661, 130, 194, 260)
]

/-- Exact compact-index transpose table from the saved geometric catalog. -/
def transposeRows : Array ℕ := #[
  1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14,
  17, 16, 19, 18, 21, 20, 23, 22, 25, 24, 27, 26, 29, 28, 31, 30,
  33, 32, 35, 34, 37, 36, 39, 38, 41, 40, 43, 42, 45, 44, 47, 46,
  49, 48, 51, 50, 53, 52, 55, 54, 57, 56, 59, 58, 61, 60, 63, 62,
  65, 64, 67, 66, 69, 68, 71, 70, 73, 72, 75, 74, 77, 76, 79, 78,
  81, 80, 83, 82, 85, 84, 87, 86, 89, 88, 91, 90, 93, 92, 95, 94,
  97, 96, 99, 98, 101, 100, 103, 102, 105, 104, 107, 106, 109, 108, 111, 110,
  113, 112, 115, 114, 117, 116, 119, 118, 121, 120, 123, 122, 125, 124, 127, 126,
  129, 128, 131, 130, 133, 132, 135, 134, 137, 136, 139, 138, 141, 140, 143, 142,
  145, 144, 147, 146, 149, 148, 151, 150, 153, 152, 155, 154, 157, 156, 159, 158,
  161, 160, 163, 162, 165, 164, 167, 166, 169, 168, 171, 170, 173, 172, 175, 174,
  177, 176, 179, 178, 181, 180, 183, 182, 185, 184, 187, 186, 189, 188, 191, 190,
  193, 192, 195, 194, 197, 196, 199, 198, 201, 200, 203, 202, 205, 204, 207, 206,
  209, 208, 211, 210, 213, 212, 215, 214, 217, 216, 219, 218, 221, 220, 223, 222,
  225, 224, 227, 226, 229, 228, 231, 230, 233, 232, 235, 234, 237, 236, 239, 238,
  241, 240, 243, 242, 245, 244, 247, 246, 249, 248, 251, 250, 253, 252, 255, 254,
  257, 256, 259, 258, 261, 260, 263, 262, 265, 264, 267, 266, 269, 268, 271, 270,
  273, 272, 275, 274, 277, 276, 279, 278, 281, 280, 283, 282, 285, 284, 287, 286,
  289, 288, 291, 290, 293, 292, 295, 294, 297, 296, 299, 298, 301, 300, 303, 302,
  305, 304, 307, 306, 309, 308, 311, 310, 313, 312, 315, 314, 317, 316, 319, 318,
  321, 320, 323, 322, 325, 324, 327, 326, 329, 328, 331, 330, 333, 332, 335, 334,
  337, 336, 339, 338, 341, 340, 343, 342, 345, 344, 347, 346, 349, 348, 351, 350,
  353, 352, 355, 354, 357, 356, 359, 358, 361, 360, 363, 362, 365, 364, 367, 366,
  369, 368, 371, 370, 373, 372, 375, 374, 377, 376, 379, 378, 381, 380, 383, 382,
  385, 384, 387, 386, 389, 388, 391, 390, 393, 392, 395, 394, 397, 396, 399, 398,
  401, 400, 403, 402, 405, 404, 407, 406, 409, 408, 411, 410, 413, 412, 415, 414,
  417, 416, 419, 418, 421, 420, 423, 422, 425, 424, 427, 426, 429, 428, 431, 430,
  433, 432, 435, 434, 437, 436, 439, 438, 441, 440, 443, 442, 445, 444, 447, 446,
  449, 448, 451, 450, 453, 452, 455, 454, 457, 456, 459, 458, 461, 460, 463, 462,
  465, 464, 467, 466, 469, 468, 471, 470, 473, 472, 475, 474, 477, 476, 479, 478,
  481, 480, 483, 482, 485, 484, 487, 486, 489, 488, 491, 490, 493, 492, 495, 494,
  497, 496, 499, 498, 501, 500, 503, 502, 505, 504, 507, 506, 509, 508, 511, 510,
  513, 512, 515, 514, 517, 516, 519, 518, 521, 520, 523, 522, 525, 524, 527, 526,
  529, 528, 531, 530, 533, 532, 535, 534, 537, 536, 539, 538, 541, 540, 543, 542,
  545, 544, 547, 546, 549, 548, 551, 550, 553, 552, 555, 554, 557, 556, 559, 558,
  561, 560, 563, 562, 565, 564, 567, 566, 569, 568, 571, 570, 573, 572, 575, 574,
  577, 576, 579, 578, 581, 580, 583, 582, 585, 584, 587, 586, 589, 588, 591, 590,
  593, 592, 595, 594, 597, 596, 599, 598, 601, 600, 603, 602, 605, 604, 607, 606,
  609, 608, 611, 610, 613, 612, 615, 614, 617, 616, 619, 618, 621, 620, 623, 622,
  625, 624, 627, 626, 629, 628, 631, 630, 633, 632, 635, 634, 637, 636, 639, 638,
  641, 640, 643, 642, 645, 644, 647, 646, 649, 648, 651, 650, 653, 652, 655, 654,
  657, 656
]

def row (i : PatternIndex) : ℕ × ℕ × ℕ × ℕ := catalogRows[i.val]!

def catalogIndex (i : PatternIndex) : ℕ := (row i).1

def decode (n : ℕ) : Cell := (n / 64, n % 64)

def pattern (i : PatternIndex) : Tile :=
  {decode (row i).2.1, decode (row i).2.2.1, decode (row i).2.2.2}

def transposeRaw (i : PatternIndex) : ℕ := transposeRows[i.val]!

theorem catalogRows_size : catalogRows.size = 658 := by decide +kernel

#check catalogRows_size

theorem transposeRows_size : transposeRows.size = 658 := by decide +kernel

#check transposeRows_size

theorem catalogIndex_bounded : ∀ i : PatternIndex, catalogIndex i < 662 := by decide +kernel

#check catalogIndex_bounded

theorem transposeRows_parity :
    transposeRows = Array.ofFn (fun i : PatternIndex =>
      if i.val % 2 = 0 then i.val + 1 else i.val - 1) := by
  let swapValue : ℕ → ℕ := fun i =>
    if i % 2 = 0 then i + 1 else i - 1
  let rowMatches : ℕ → ℕ → Bool := fun i value => decide (value = swapValue i)
  have scanned :
      (List.zipWith rowMatches (List.range 658) transposeRows.toList).all id = true := by
    decide +kernel
  have checked_rows :
      (Array.zipWith rowMatches (Array.range 658) transposeRows).all id = true := by
    simpa only [← Array.all_toList, Array.toList_zipWith, Array.toList_range]
      using scanned
  have pointwise (i : ℕ) (small : i < 658) : transposeRows[i]! = swapValue i := by
    have in_rows : i < transposeRows.size := by
      simpa only [transposeRows_size] using small
    have in_zip : i < (Array.zipWith rowMatches (Array.range 658) transposeRows).size := by
      simpa only [Array.size_zipWith, Array.size_range, transposeRows_size, Nat.min_self]
        using small
    have value_true := (Array.all_eq_true.mp checked_rows) i in_zip
    change (Array.zipWith rowMatches (Array.range 658) transposeRows)[i]'in_zip = true
      at value_true
    have checked : rowMatches i (transposeRows[i]'in_rows) = true := by
      simpa only [Array.getElem_zipWith, Array.getElem_range] using value_true
    calc
      transposeRows[i]! = transposeRows[i]'in_rows := getElem!_pos transposeRows i in_rows
      _ = swapValue i := of_decide_eq_true checked
  change transposeRows = Array.ofFn (fun i : PatternIndex => swapValue i.val)
  apply Array.ext_getElem?
  intro i
  by_cases small : i < 658
  · have in_rows : i < transposeRows.size := by
      simpa only [transposeRows_size] using small
    calc
      transposeRows[i]? = some (transposeRows[i]!) :=
        Array.getElem?_eq_some_getElem! transposeRows i in_rows
      _ = some (swapValue i) := congrArg some (pointwise i small)
      _ = (Array.ofFn (fun j : PatternIndex => swapValue j.val))[i]? := by
        simp only [Array.getElem?_ofFn, dif_pos small]
  · have outside : transposeRows.size ≤ i := by
      rw [transposeRows_size]
      omega
    calc
      transposeRows[i]? = none := Array.getElem?_eq_none outside
      _ = (Array.ofFn (fun j : PatternIndex => swapValue j.val))[i]? := by
        simp only [Array.getElem?_ofFn, dif_neg small]

#check transposeRows_parity

theorem transposeRaw_parity (i : PatternIndex) :
    transposeRaw i =
      if i.val % 2 = 0 then i.val + 1 else i.val - 1 := by
  have lookup_eq (n : ℕ) (values : Array ℕ) (f : Fin n → ℕ)
      (same : values = Array.ofFn f) (j : Fin n) :
      values[j.val]! = f j := by
    have hi : j.val < (Array.ofFn f).size := by
      simpa only [Array.size_ofFn] using j.isLt
    calc
      values[j.val]! = (Array.ofFn f)[j.val]! :=
        congrArg (fun rows : Array ℕ => rows[j.val]!) same
      _ = (Array.ofFn f)[j.val]'hi := getElem!_pos (Array.ofFn f) j.val hi
      _ = f j := Array.getElem_ofFn hi
  simpa only [transposeRaw] using
    lookup_eq 658 transposeRows
      (fun j => if j.val % 2 = 0 then j.val + 1 else j.val - 1)
      transposeRows_parity i

#check transposeRaw_parity

theorem transposeRaw_bounded : ∀ i : PatternIndex, transposeRaw i < 658 := by
  intro i
  rw [transposeRaw_parity i]
  have hi := i.isLt
  split_ifs <;> omega

#check transposeRaw_bounded

def transposeIndex (i : PatternIndex) : PatternIndex :=
  ⟨transposeRaw i, transposeRaw_bounded i⟩

theorem transposeIndex_involutive :
    ∀ i : PatternIndex, transposeIndex (transposeIndex i) = i := by
  intro i
  apply Fin.ext
  change transposeRaw (transposeIndex i) = i.val
  rw [transposeRaw_parity (transposeIndex i)]
  change (if transposeRaw i % 2 = 0 then transposeRaw i + 1
    else transposeRaw i - 1) = i.val
  rw [transposeRaw_parity i]
  split_ifs <;> omega

#check transposeIndex_involutive

theorem transposeIndex_no_fixed :
    ∀ i : PatternIndex, transposeIndex i ≠ i := by
  intro i equal
  have values := congrArg Fin.val equal
  change transposeRaw i = i.val at values
  rw [transposeRaw_parity i] at values
  split_ifs at values <;> omega

#check transposeIndex_no_fixed

def representativeIndices : List PatternIndex := [
  0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30,
  32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62,
  64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94,
  96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126,
  128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 152, 154, 156, 158,
  160, 162, 164, 166, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 188, 190,
  192, 194, 196, 198, 200, 202, 204, 206, 208, 210, 212, 214, 216, 218, 220, 222,
  224, 226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254,
  256, 258, 260, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286,
  288, 290, 292, 294, 296, 298, 300, 302, 304, 306, 308, 310, 312, 314, 316, 318,
  320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 340, 342, 344, 346, 348, 350,
  352, 354, 356, 358, 360, 362, 364, 366, 368, 370, 372, 374, 376, 378, 380, 382,
  384, 386, 388, 390, 392, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412, 414,
  416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446,
  448, 450, 452, 454, 456, 458, 460, 462, 464, 466, 468, 470, 472, 474, 476, 478,
  480, 482, 484, 486, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506, 508, 510,
  512, 514, 516, 518, 520, 522, 524, 526, 528, 530, 532, 534, 536, 538, 540, 542,
  544, 546, 548, 550, 552, 554, 556, 558, 560, 562, 564, 566, 568, 570, 572, 574,
  576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 600, 602, 604, 606,
  608, 610, 612, 614, 616, 618, 620, 622, 624, 626, 628, 630, 632, 634, 636, 638,
  640, 642, 644, 646, 648, 650, 652, 654, 656
]

def representatives : Finset PatternIndex := representativeIndices.toFinset

theorem representatives_card : representatives.card = 329 := by
  let evenIndex : Fin 329 → PatternIndex := fun j => ⟨2 * j.val, by omega⟩
  have enumerated :
      representativeIndices = (List.finRange 329).map evenIndex := by decide +kernel
  have injective : Function.Injective evenIndex := by
    intro i j same
    have values : 2 * i.val = 2 * j.val := congrArg Fin.val same
    apply Fin.ext
    omega
  have as_image : representatives = Finset.univ.image evenIndex := by
    ext i
    simp only [representatives, List.mem_toFinset, enumerated, List.mem_map,
      List.mem_finRange, Finset.mem_image, Finset.mem_univ, true_and]
  rw [as_image, Finset.card_image_of_injective _ injective]
  simp

#check representatives_card

theorem representatives_lower : ∀ i : PatternIndex,
    i ∈ representatives ↔ i.val < (transposeIndex i).val := by
  let evenIndex : Fin 329 → PatternIndex := fun j => ⟨2 * j.val, by omega⟩
  have enumerated :
      representativeIndices = (List.finRange 329).map evenIndex := by decide +kernel
  have numeric_lower : ∀ i : PatternIndex,
      i.val % 2 = 0 ↔ i.val < (transposeIndex i).val := by
    intro i
    change i.val % 2 = 0 ↔ i.val < transposeRaw i
    rw [transposeRaw_parity i]
    split_ifs <;> omega
  intro i
  have member_iff : i ∈ representatives ↔ ∃ j : Fin 329, evenIndex j = i := by
    simp only [representatives, List.mem_toFinset, enumerated, List.mem_map,
      List.mem_finRange, true_and]
  have even_iff : (∃ j : Fin 329, evenIndex j = i) ↔ i.val % 2 = 0 := by
    constructor
    · rintro ⟨j, same⟩
      have values : 2 * j.val = i.val := congrArg Fin.val same
      omega
    · intro even
      have bound := i.isLt
      refine ⟨⟨i.val / 2, by omega⟩, ?_⟩
      apply Fin.ext
      dsimp only [evenIndex]
      omega
  exact member_iff.trans (even_iff.trans (numeric_lower i))

#check representatives_lower

def normalizeIndex (i : PatternIndex) : PatternIndex :=
  if i ∈ representatives then i else transposeIndex i

theorem normalizeIndex_mem :
    ∀ i : PatternIndex, normalizeIndex i ∈ representatives := by
  intro i
  by_cases selected : i ∈ representatives
  · simpa only [normalizeIndex, if_pos selected] using selected
  · have not_lower : ¬ i.val < (transposeIndex i).val := by
      intro lower
      exact selected ((representatives_lower i).mpr lower)
    have different : (transposeIndex i).val ≠ i.val := by
      intro equal
      exact transposeIndex_no_fixed i (Fin.ext equal)
    have lower : (transposeIndex i).val < i.val := by omega
    have transpose_selected : transposeIndex i ∈ representatives := by
      apply (representatives_lower (transposeIndex i)).mpr
      simpa only [transposeIndex_involutive] using lower
    simpa only [normalizeIndex, if_neg selected] using transpose_selected

#check normalizeIndex_mem

theorem pattern_card : ∀ i : PatternIndex, (pattern i).card = 3 := by decide +kernel

#check pattern_card

theorem pattern_bounds : ∀ i : PatternIndex, ∀ p ∈ pattern i,
    p.1 < 17 ∧ p.2 < 17 := by decide +kernel

#check pattern_bounds

theorem pattern_inside (i : PatternIndex) :
    pattern i ⊆ PhysicalSymmetryReview.corner false false := by
  intro p member
  have bounds := pattern_bounds i p member
  apply Finset.mem_filter.mpr
  refine ⟨mem_board.mpr ⟨by omega, by omega⟩, ?_⟩
  simpa using bounds

private abbrev AdjRow := ℕ × ℕ × ℕ × ℕ

private abbrev rowTile (r : AdjRow) : Tile :=
  {decode r.2.1, decode r.2.2.1, decode r.2.2.2}

private abbrev inRow (p : Cell) (r : AdjRow) : Prop :=
  p = decode r.2.1 ∨ p = decode r.2.2.1 ∨ p = decode r.2.2.2

private abbrev swapped (code : ℕ) : Cell :=
  PhysicalSymmetryReview.transposeCell (decode code)

private abbrev sendsInto (a b : AdjRow) : Prop :=
  inRow (swapped a.2.1) b ∧ inRow (swapped a.2.2.1) b ∧ inRow (swapped a.2.2.2) b

private abbrev adjacentSpec (a b : AdjRow) : Prop :=
  sendsInto a b ∧ sendsInto b a

private def pairsOK : List AdjRow → Bool
  | [] => true
  | [_] => false
  | a :: b :: rest => decide (adjacentSpec a b) && pairsOK rest

private theorem pairsOK_at (k : ℕ) :
    ∀ (xs : List AdjRow) (small : 2*k+1 < xs.length), pairsOK xs = true →
      adjacentSpec (xs[2*k]'(by omega)) (xs[2*k+1]'small) := by
  induction k with
  | zero =>
      intro xs small checked
      cases xs with
      | nil => simp at small
      | cons a rest =>
          cases rest with
          | nil => simp at small
          | cons b rest =>
              have yes : decide (adjacentSpec a b) = true :=
                (Bool.and_eq_true_iff.mp checked).1
              exact of_decide_eq_true yes
  | succ k ih =>
      intro xs small checked
      cases xs with
      | nil => simp at small
      | cons a rest =>
          cases rest with
          | nil =>
              simp only [List.length_cons, List.length_nil] at small
              omega
          | cons b rest =>
              have tail : pairsOK rest = true := (Bool.and_eq_true_iff.mp checked).2
              have bound : 2*k+1 < rest.length := by
                simp only [List.length_cons] at small
                omega
              have even : 2 * k.succ = (2*k).succ.succ := by omega
              have odd : 2 * k.succ + 1 = (2*k+1).succ.succ := by omega
              have takeEven :
                  (a :: b :: rest)[2 * k.succ]'(by omega) = rest[2*k]'(by omega) := by
                simp only [even, List.getElem_cons_succ]
              have takeOdd :
                  (a :: b :: rest)[2 * k.succ + 1]'small = rest[2*k+1]'bound := by
                simp only [odd, List.getElem_cons_succ]
              simpa only [takeEven, takeOdd] using ih rest bound tail

private theorem pairsOK_array (rows : Array AdjRow) (checked : pairsOK rows.toList = true)
    (k : ℕ) (small : 2*k+1 < rows.size) :
    adjacentSpec (rows[2*k]!) (rows[2*k+1]!) := by
  have bound : 2*k+1 < rows.toList.length := by simpa only [Array.length_toList] using small
  rw [getElem!_pos rows (2*k) (by omega), getElem!_pos rows (2*k+1) small]
  simpa only [Array.getElem_toList] using pairsOK_at k rows.toList bound checked

private theorem catalog_pairs_checked : pairsOK catalogRows.toList = true := by decide +kernel

private theorem factsForRow (i : PatternIndex) :
    adjacentSpec (row i) (row (transposeIndex i)) := by
  let k := i.val / 2
  have hi := i.isLt
  have bound : 2*k+1 < catalogRows.size := by
    rw [catalogRows_size]
    dsimp only [k]
    omega
  have pair := pairsOK_array catalogRows catalog_pairs_checked k bound
  have lookup (j : PatternIndex) (n : ℕ) (same : j.val = n) :
      row j = catalogRows[n]! :=
    congrArg (fun t : ℕ => catalogRows[t]!) same
  by_cases even : i.val % 2 = 0
  · have left : i.val = 2*k := by dsimp only [k]; omega
    have right : (transposeIndex i).val = 2*k+1 := by
      change transposeRaw i = 2*k+1
      rw [transposeRaw_parity, if_pos even, left]
    rw [lookup i _ left, lookup (transposeIndex i) _ right]
    exact pair
  · have right : i.val = 2*k+1 := by dsimp only [k]; omega
    have left : (transposeIndex i).val = 2*k := by
      change transposeRaw i = 2*k
      rw [transposeRaw_parity, if_neg even]
      omega
    rw [lookup i _ right, lookup (transposeIndex i) _ left]
    exact ⟨pair.2, pair.1⟩

private theorem mem_rowTile (p : Cell) (r : AdjRow) : p ∈ rowTile r ↔ inRow p r := by
  simp only [rowTile, inRow, Finset.mem_insert, Finset.mem_singleton]

private theorem sends_cell {a b : AdjRow} (h : sendsInto a b) {p : Cell}
    (hp : p ∈ rowTile a) : PhysicalSymmetryReview.transposeCell p ∈ rowTile b := by
  apply (mem_rowTile _ b).mpr
  rcases (mem_rowTile p a).mp hp with hp | hp | hp
  · subst p
    exact h.1
  · subst p
    exact h.2.1
  · subst p
    exact h.2.2

private theorem row_transpose {a b : AdjRow} (go : sendsInto a b) (back : sendsInto b a) :
    PhysicalSymmetryReview.mapTile PhysicalSymmetryReview.transposeCell (rowTile a) = rowTile b := by
  apply Finset.ext
  intro p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact sends_cell go hq
  · intro hp
    exact Finset.mem_image.mpr ⟨PhysicalSymmetryReview.transposeCell p, sends_cell back hp,
      PhysicalSymmetryReview.transposeCell_involutive p⟩

theorem pattern_transpose : ∀ i : PatternIndex,
    PhysicalSymmetryReview.mapTile PhysicalSymmetryReview.transposeCell (pattern i) =
      pattern (transposeIndex i) := by
  intro i
  have h := factsForRow i
  exact row_transpose (a := row i) (b := row (transposeIndex i)) h.1 h.2

#check pattern_transpose

/-- A finite fact about these three-cell sets, not about full packings. -/
theorem pattern_no_fixed : ∀ i : PatternIndex,
    PhysicalSymmetryReview.mapTile PhysicalSymmetryReview.transposeCell (pattern i) ≠
      pattern i := by decide +kernel

#check pattern_no_fixed

/-- Saved interface flag numbering for the compact NW table. -/
def flag (i : PatternIndex) : ℕ := 1151 + i.val

/-- The exact ordered positive literals of the saved final normalization clause. -/
def representativeFlags : List ℕ := [
  1151, 1153, 1155, 1157, 1159, 1161, 1163, 1165, 1167, 1169, 1171, 1173, 1175, 1177, 1179, 1181,
  1183, 1185, 1187, 1189, 1191, 1193, 1195, 1197, 1199, 1201, 1203, 1205, 1207, 1209, 1211, 1213,
  1215, 1217, 1219, 1221, 1223, 1225, 1227, 1229, 1231, 1233, 1235, 1237, 1239, 1241, 1243, 1245,
  1247, 1249, 1251, 1253, 1255, 1257, 1259, 1261, 1263, 1265, 1267, 1269, 1271, 1273, 1275, 1277,
  1279, 1281, 1283, 1285, 1287, 1289, 1291, 1293, 1295, 1297, 1299, 1301, 1303, 1305, 1307, 1309,
  1311, 1313, 1315, 1317, 1319, 1321, 1323, 1325, 1327, 1329, 1331, 1333, 1335, 1337, 1339, 1341,
  1343, 1345, 1347, 1349, 1351, 1353, 1355, 1357, 1359, 1361, 1363, 1365, 1367, 1369, 1371, 1373,
  1375, 1377, 1379, 1381, 1383, 1385, 1387, 1389, 1391, 1393, 1395, 1397, 1399, 1401, 1403, 1405,
  1407, 1409, 1411, 1413, 1415, 1417, 1419, 1421, 1423, 1425, 1427, 1429, 1431, 1433, 1435, 1437,
  1439, 1441, 1443, 1445, 1447, 1449, 1451, 1453, 1455, 1457, 1459, 1461, 1463, 1465, 1467, 1469,
  1471, 1473, 1475, 1477, 1479, 1481, 1483, 1485, 1487, 1489, 1491, 1493, 1495, 1497, 1499, 1501,
  1503, 1505, 1507, 1509, 1511, 1513, 1515, 1517, 1519, 1521, 1523, 1525, 1527, 1529, 1531, 1533,
  1535, 1537, 1539, 1541, 1543, 1545, 1547, 1549, 1551, 1553, 1555, 1557, 1559, 1561, 1563, 1565,
  1567, 1569, 1571, 1573, 1575, 1577, 1579, 1581, 1583, 1585, 1587, 1589, 1591, 1593, 1595, 1597,
  1599, 1601, 1603, 1605, 1607, 1609, 1611, 1613, 1615, 1617, 1619, 1621, 1623, 1625, 1627, 1629,
  1631, 1633, 1635, 1637, 1639, 1641, 1643, 1645, 1647, 1649, 1651, 1653, 1655, 1657, 1659, 1661,
  1663, 1665, 1667, 1669, 1671, 1673, 1675, 1677, 1679, 1681, 1683, 1685, 1687, 1689, 1691, 1693,
  1695, 1697, 1699, 1701, 1703, 1705, 1707, 1709, 1711, 1713, 1715, 1717, 1719, 1721, 1723, 1725,
  1727, 1729, 1731, 1733, 1735, 1737, 1739, 1741, 1743, 1745, 1747, 1749, 1751, 1753, 1755, 1757,
  1759, 1761, 1763, 1765, 1767, 1769, 1771, 1773, 1775, 1777, 1779, 1781, 1783, 1785, 1787, 1789,
  1791, 1793, 1795, 1797, 1799, 1801, 1803, 1805, 1807
]

theorem representativeFlags_eq :
    representativeFlags = representativeIndices.map flag := by decide +kernel

#check representativeFlags_eq

theorem representativeFlag_mem (i : PatternIndex) (member : i ∈ representatives) :
    flag i ∈ representativeFlags := by
  rw [representativeFlags_eq]
  apply List.mem_map.mpr
  have in_list : i ∈ representativeIndices := by
    simpa only [representatives, List.mem_toFinset] using member
  exact ⟨i, in_list, rfl⟩

def nwHoles (F : Family) : Tile :=
  PhysicalSymmetryReview.corner false false ∩ holes 35 F

def C3333 (F : Family) : Prop := PhysicalSymmetryReview.budgets F = (3,3,3,3)

theorem nwHoles_transpose (F : Family) :
    nwHoles (PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.transposeCell F) =
      PhysicalSymmetryReview.mapTile PhysicalSymmetryReview.transposeCell (nwHoles F) := by
  unfold nwHoles
  rw [PhysicalSymmetryReview.holes_mapFamily PhysicalSymmetryReview.transposeCell
        PhysicalSymmetryReview.transposeCell_involutive
        PhysicalSymmetryReview.transpose_mem_board,
      PhysicalSymmetryReview.mapTile_inter PhysicalSymmetryReview.transposeCell
        PhysicalSymmetryReview.transposeCell_involutive,
      PhysicalSymmetryReview.transpose_corner]

theorem transpose_c3333 (F : Family) (counts : C3333 F) :
    C3333 (PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.transposeCell F) := by
  unfold C3333 at *
  rw [PhysicalSymmetryReview.transpose_budgets, counts]

def normalizeFamily (i : PatternIndex) (F : Family) : Family :=
  if i ∈ representatives then F
  else PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.transposeCell F

theorem normalizeFamily_choice (i : PatternIndex) (F : Family) :
    normalizeFamily i F = F ∨
      normalizeFamily i F =
        PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.transposeCell F := by
  by_cases selected : i ∈ representatives
  · exact Or.inl (by simp only [normalizeFamily, if_pos selected])
  · exact Or.inr (by simp only [normalizeFamily, if_neg selected])

theorem normalizeFamily_preserves (i : PatternIndex) (F : Family)
    (packing : IsPacking 35 F) :
    IsPacking 35 (normalizeFamily i F) ∧ (normalizeFamily i F).card = F.card ∧
      (holes 35 (normalizeFamily i F)).card = (holes 35 F).card := by
  by_cases selected : i ∈ representatives
  · simp only [normalizeFamily, if_pos selected]
    exact ⟨packing, rfl, rfl⟩
  · simp only [normalizeFamily, if_neg selected]
    exact PhysicalSymmetryReview.transpose_preserves packing

theorem normalizeFamily_c3333 (i : PatternIndex) (F : Family) (counts : C3333 F) :
    C3333 (normalizeFamily i F) := by
  by_cases selected : i ∈ representatives
  · simpa only [normalizeFamily, if_pos selected] using counts
  · simpa only [normalizeFamily, if_neg selected] using transpose_c3333 F counts

theorem normalizeFamily_pattern (i : PatternIndex) (F : Family)
    (catalog_member : nwHoles F = pattern i) :
    nwHoles (normalizeFamily i F) = pattern (normalizeIndex i) := by
  by_cases selected : i ∈ representatives
  · simpa only [normalizeFamily, normalizeIndex, if_pos selected] using catalog_member
  · simp only [normalizeFamily, normalizeIndex, if_neg selected]
    rw [nwHoles_transpose, catalog_member, pattern_transpose]

/-- Conditional physical normalization. The actual catalog-membership premise
is retained until its separate certificate/semantics bridge is checked. -/
theorem physical_pattern_normalization (F : Family) (packing : IsPacking 35 F)
    (counts : C3333 F) (catalog_member : ∃ i : PatternIndex, nwHoles F = pattern i) :
    ∃ (G : Family) (i : PatternIndex),
      (G = F ∨ G = PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.transposeCell F) ∧
      IsPacking 35 G ∧ G.card = F.card ∧
      (holes 35 G).card = (holes 35 F).card ∧ C3333 G ∧
      i ∈ representatives ∧ nwHoles G = pattern i := by
  obtain ⟨j, catalog_j⟩ := catalog_member
  obtain ⟨normalized_packing, same_tiles, same_holes⟩ :=
    normalizeFamily_preserves j F packing
  exact ⟨normalizeFamily j F, normalizeIndex j, normalizeFamily_choice j F,
    normalized_packing, same_tiles, same_holes, normalizeFamily_c3333 j F counts,
    normalizeIndex_mem j, normalizeFamily_pattern j F catalog_j⟩

/-- Physical meaning of a positive NW pattern flag, without auxiliary variables. -/
def patternFlagValue (F : Family) (variable : ℕ) : Prop :=
  ∃ i : PatternIndex, flag i = variable ∧ nwHoles F = pattern i

/-- The saved 329 positive literals have a true member for an oriented physical
witness. This does not assert a syntactic automorphism or full CNF extension. -/
theorem physical_normalization_clause (F : Family) (packing : IsPacking 35 F)
    (counts : C3333 F) (catalog_member : ∃ i : PatternIndex, nwHoles F = pattern i) :
    ∃ G : Family,
      (G = F ∨ G = PhysicalSymmetryReview.mapFamily PhysicalSymmetryReview.transposeCell F) ∧
      IsPacking 35 G ∧ G.card = F.card ∧
      (holes 35 G).card = (holes 35 F).card ∧ C3333 G ∧
      ∃ variable ∈ representativeFlags, patternFlagValue G variable := by
  obtain ⟨G, i, choice, legal, tiles, holes_count, budgets, selected, meaning⟩ :=
    physical_pattern_normalization F packing counts catalog_member
  exact ⟨G, choice, legal, tiles, holes_count, budgets,
    flag i, representativeFlag_mem i selected, i, rfl, meaning⟩

#print axioms catalogRows_size
#print axioms transposeRows_size
#print axioms catalogIndex_bounded
#print axioms transposeRows_parity
#print axioms transposeRaw_parity
#print axioms transposeRaw_bounded
#print axioms transposeIndex_involutive
#print axioms transposeIndex_no_fixed
#print axioms representatives_card
#print axioms representatives_lower
#print axioms normalizeIndex_mem
#print axioms pattern_card
#print axioms pattern_bounds
#print axioms pattern_inside
#print axioms pattern_transpose
#print axioms pattern_no_fixed
#print axioms representativeFlags_eq
#print axioms representativeFlag_mem
#print axioms nwHoles_transpose
#print axioms transpose_c3333
#print axioms normalizeFamily_choice
#print axioms normalizeFamily_preserves
#print axioms normalizeFamily_c3333
#print axioms normalizeFamily_pattern
#print axioms physical_pattern_normalization
#print axioms physical_normalization_clause

end Packing35.PatternNormalizationReview
