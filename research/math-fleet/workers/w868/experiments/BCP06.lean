module
prelude
public import W868Draft.UnitPropagation

@[expose] public section

namespace W868.BCP06

open Std.Sat W868.UnitPropagation

/- n11-1x1-1x1-3x1-5x1
DIMACS SHA-256 a30d3a70480b1d93ba784b1506c3a5c435d6651bd2069bbd741193f35d615e29
LRAT SHA-256 b5f50d897a73e20f9a042afa53f0719db631898c3b38f7049b0a2f4f9b8b1b35
-/

def part0 : Array Clause := #[
  [(0, true)],
  [(1, true)],
  [(2, true)],
  [(3, false)],
  [(4, false)],
  [(5, true)],
  [(6, false)],
  [(7, false)],
  [(8, false)],
  [(9, false)],
  [(27, false)],
  [(28, false)],
  [(34, false)],
  [(45, false)],
  [(46, false)],
  [(47, false)],
  [(48, false)],
  [(49, false)],
  [(50, false)],
  [(51, false)],
  [(52, false)],
  [(53, false)],
  [(54, false)],
  [(10, false), (55, true)],
  [(55, false), (56, true)],
  [(11, false), (55, false), (57, true)],
  [(57, false), (58, true)],
  [(12, false), (57, false), (59, true)],
  [(59, false), (60, true)],
  [(13, false), (59, false), (61, true)],
  [(61, false), (62, true)],
  [(14, false), (61, false), (63, true)],
  [(63, false), (64, true)],
  [(15, false), (63, false), (65, true)],
  [(65, false), (66, true)],
  [(16, false), (65, false), (67, true)],
  [(67, false), (68, true)],
  [(17, false), (67, false), (69, true)],
  [(69, false), (70, true)],
  [(18, false), (69, false), (71, true)],
  [(71, false), (72, true)],
  [(19, false), (71, false), (73, true)],
  [(73, false), (74, true)],
  [(20, false), (73, false), (75, true)],
  [(75, false), (76, true)],
  [(21, false), (75, false), (77, true)],
  [(77, false), (78, true)],
  [(22, false), (77, false), (79, true)],
  [(79, false), (80, true)],
  [(23, false), (79, false), (81, true)],
  [(81, false), (82, true)],
  [(24, false), (81, false), (83, true)],
  [(83, false), (84, true)],
  [(25, false), (83, false), (85, true)],
  [(85, false), (86, true)],
  [(26, false), (85, false), (87, true)],
  [(87, false), (88, true)],
  [(29, false), (87, false), (89, true)],
  [(89, false), (90, true)],
  [(30, false), (89, false), (91, true)],
  [(91, false), (92, true)],
  [(31, false), (91, false), (93, true)],
  [(93, false), (94, true)],
  [(32, false), (93, false), (95, true)]]

def part1 : Array Clause := #[
  [(95, false), (96, true)],
  [(33, false), (95, false), (97, true)],
  [(97, false), (98, true)],
  [(35, false), (97, false), (99, true)],
  [(99, false), (100, true)],
  [(36, false), (99, false), (101, true)],
  [(101, false), (102, true)],
  [(37, false), (101, false)],
  [(11, false), (56, true)],
  [(56, false), (103, true)],
  [(12, false), (56, false), (58, true)],
  [(58, false), (104, true)],
  [(13, false), (58, false), (60, true)],
  [(60, false), (105, true)],
  [(14, false), (60, false), (62, true)],
  [(62, false), (106, true)],
  [(15, false), (62, false), (64, true)],
  [(64, false), (107, true)],
  [(16, false), (64, false), (66, true)],
  [(66, false), (108, true)],
  [(17, false), (66, false), (68, true)],
  [(68, false), (109, true)],
  [(18, false), (68, false), (70, true)],
  [(70, false), (110, true)],
  [(19, false), (70, false), (72, true)],
  [(72, false), (111, true)],
  [(20, false), (72, false), (74, true)],
  [(74, false), (112, true)],
  [(21, false), (74, false), (76, true)],
  [(76, false), (113, true)],
  [(22, false), (76, false), (78, true)],
  [(78, false), (114, true)],
  [(23, false), (78, false), (80, true)],
  [(80, false), (115, true)],
  [(24, false), (80, false), (82, true)],
  [(82, false), (116, true)],
  [(25, false), (82, false), (84, true)],
  [(84, false), (117, true)],
  [(26, false), (84, false), (86, true)],
  [(86, false), (118, true)],
  [(29, false), (86, false), (88, true)],
  [(88, false), (119, true)],
  [(30, false), (88, false), (90, true)],
  [(90, false), (120, true)],
  [(31, false), (90, false), (92, true)],
  [(92, false), (121, true)],
  [(32, false), (92, false), (94, true)],
  [(94, false), (122, true)],
  [(33, false), (94, false), (96, true)],
  [(96, false), (123, true)],
  [(35, false), (96, false), (98, true)],
  [(98, false), (124, true)],
  [(36, false), (98, false), (100, true)],
  [(100, false), (125, true)],
  [(37, false), (100, false), (102, true)],
  [(102, false), (126, true)],
  [(38, false), (102, false)],
  [(12, false), (103, true)],
  [(103, false), (127, true)],
  [(13, false), (103, false), (104, true)],
  [(104, false), (128, true)],
  [(14, false), (104, false), (105, true)],
  [(105, false), (129, true)],
  [(15, false), (105, false), (106, true)]]

def part2 : Array Clause := #[
  [(106, false), (130, true)],
  [(16, false), (106, false), (107, true)],
  [(107, false), (131, true)],
  [(17, false), (107, false), (108, true)],
  [(108, false), (132, true)],
  [(18, false), (108, false), (109, true)],
  [(109, false), (133, true)],
  [(19, false), (109, false), (110, true)],
  [(110, false), (134, true)],
  [(20, false), (110, false), (111, true)],
  [(111, false), (135, true)],
  [(21, false), (111, false), (112, true)],
  [(112, false), (136, true)],
  [(22, false), (112, false), (113, true)],
  [(113, false), (137, true)],
  [(23, false), (113, false), (114, true)],
  [(114, false), (138, true)],
  [(24, false), (114, false), (115, true)],
  [(115, false), (139, true)],
  [(25, false), (115, false), (116, true)],
  [(116, false), (140, true)],
  [(26, false), (116, false), (117, true)],
  [(117, false), (141, true)],
  [(29, false), (117, false), (118, true)],
  [(118, false), (142, true)],
  [(30, false), (118, false), (119, true)],
  [(119, false), (143, true)],
  [(31, false), (119, false), (120, true)],
  [(120, false), (144, true)],
  [(32, false), (120, false), (121, true)],
  [(121, false), (145, true)],
  [(33, false), (121, false), (122, true)],
  [(122, false), (146, true)],
  [(35, false), (122, false), (123, true)],
  [(123, false), (147, true)],
  [(36, false), (123, false), (124, true)],
  [(124, false), (148, true)],
  [(37, false), (124, false), (125, true)],
  [(125, false), (149, true)],
  [(38, false), (125, false), (126, true)],
  [(126, false), (150, true)],
  [(39, false), (126, false)],
  [(13, false), (127, true)],
  [(127, false), (151, true)],
  [(14, false), (127, false), (128, true)],
  [(128, false), (152, true)],
  [(15, false), (128, false), (129, true)],
  [(129, false), (153, true)],
  [(16, false), (129, false), (130, true)],
  [(130, false), (154, true)],
  [(17, false), (130, false), (131, true)],
  [(131, false), (155, true)],
  [(18, false), (131, false), (132, true)],
  [(132, false), (156, true)],
  [(19, false), (132, false), (133, true)],
  [(133, false), (157, true)],
  [(20, false), (133, false), (134, true)],
  [(134, false), (158, true)],
  [(21, false), (134, false), (135, true)],
  [(135, false), (159, true)],
  [(22, false), (135, false), (136, true)],
  [(136, false), (160, true)],
  [(23, false), (136, false), (137, true)],
  [(137, false), (161, true)]]

def part3 : Array Clause := #[
  [(24, false), (137, false), (138, true)],
  [(138, false), (162, true)],
  [(25, false), (138, false), (139, true)],
  [(139, false), (163, true)],
  [(26, false), (139, false), (140, true)],
  [(140, false), (164, true)],
  [(29, false), (140, false), (141, true)],
  [(141, false), (165, true)],
  [(30, false), (141, false), (142, true)],
  [(142, false), (166, true)],
  [(31, false), (142, false), (143, true)],
  [(143, false), (167, true)],
  [(32, false), (143, false), (144, true)],
  [(144, false), (168, true)],
  [(33, false), (144, false), (145, true)],
  [(145, false), (169, true)],
  [(35, false), (145, false), (146, true)],
  [(146, false), (170, true)],
  [(36, false), (146, false), (147, true)],
  [(147, false), (171, true)],
  [(37, false), (147, false), (148, true)],
  [(148, false), (172, true)],
  [(38, false), (148, false), (149, true)],
  [(149, false), (173, true)],
  [(39, false), (149, false), (150, true)],
  [(150, false), (174, true)],
  [(40, false), (150, false)],
  [(14, false), (151, true)],
  [(151, false), (175, true)],
  [(15, false), (151, false), (152, true)],
  [(152, false), (176, true)],
  [(16, false), (152, false), (153, true)],
  [(153, false), (177, true)],
  [(17, false), (153, false), (154, true)],
  [(154, false), (178, true)],
  [(18, false), (154, false), (155, true)],
  [(155, false), (179, true)],
  [(19, false), (155, false), (156, true)],
  [(156, false), (180, true)],
  [(20, false), (156, false), (157, true)],
  [(157, false), (181, true)],
  [(21, false), (157, false), (158, true)],
  [(158, false), (182, true)],
  [(22, false), (158, false), (159, true)],
  [(159, false), (183, true)],
  [(23, false), (159, false), (160, true)],
  [(160, false), (184, true)],
  [(24, false), (160, false), (161, true)],
  [(161, false), (185, true)],
  [(25, false), (161, false), (162, true)],
  [(162, false), (186, true)],
  [(26, false), (162, false), (163, true)],
  [(163, false), (187, true)],
  [(29, false), (163, false), (164, true)],
  [(164, false), (188, true)],
  [(30, false), (164, false), (165, true)],
  [(165, false), (189, true)],
  [(31, false), (165, false), (166, true)],
  [(166, false), (190, true)],
  [(32, false), (166, false), (167, true)],
  [(167, false), (191, true)],
  [(33, false), (167, false), (168, true)],
  [(168, false), (192, true)],
  [(35, false), (168, false), (169, true)]]

def part4 : Array Clause := #[
  [(169, false), (193, true)],
  [(36, false), (169, false), (170, true)],
  [(170, false), (194, true)],
  [(37, false), (170, false), (171, true)],
  [(171, false), (195, true)],
  [(38, false), (171, false), (172, true)],
  [(172, false), (196, true)],
  [(39, false), (172, false), (173, true)],
  [(173, false), (197, true)],
  [(40, false), (173, false), (174, true)],
  [(174, false), (198, true)],
  [(41, false), (174, false)],
  [(15, false), (175, true)],
  [(175, false), (199, true)],
  [(16, false), (175, false), (176, true)],
  [(176, false), (200, true)],
  [(17, false), (176, false), (177, true)],
  [(177, false), (201, true)],
  [(18, false), (177, false), (178, true)],
  [(178, false), (202, true)],
  [(19, false), (178, false), (179, true)],
  [(179, false), (203, true)],
  [(20, false), (179, false), (180, true)],
  [(180, false), (204, true)],
  [(21, false), (180, false), (181, true)],
  [(181, false), (205, true)],
  [(22, false), (181, false), (182, true)],
  [(182, false), (206, true)],
  [(23, false), (182, false), (183, true)],
  [(183, false), (207, true)],
  [(24, false), (183, false), (184, true)],
  [(184, false), (208, true)],
  [(25, false), (184, false), (185, true)],
  [(185, false), (209, true)],
  [(26, false), (185, false), (186, true)],
  [(186, false), (210, true)],
  [(29, false), (186, false), (187, true)],
  [(187, false), (211, true)],
  [(30, false), (187, false), (188, true)],
  [(188, false), (212, true)],
  [(31, false), (188, false), (189, true)],
  [(189, false), (213, true)],
  [(32, false), (189, false), (190, true)],
  [(190, false), (214, true)],
  [(33, false), (190, false), (191, true)],
  [(191, false), (215, true)],
  [(35, false), (191, false), (192, true)],
  [(192, false), (216, true)],
  [(36, false), (192, false), (193, true)],
  [(193, false), (217, true)],
  [(37, false), (193, false), (194, true)],
  [(194, false), (218, true)],
  [(38, false), (194, false), (195, true)],
  [(195, false), (219, true)],
  [(39, false), (195, false), (196, true)],
  [(196, false), (220, true)],
  [(40, false), (196, false), (197, true)],
  [(197, false), (221, true)],
  [(41, false), (197, false), (198, true)],
  [(198, false), (222, true)],
  [(42, false), (198, false)],
  [(16, false), (199, true)],
  [(199, false), (223, true)],
  [(17, false), (199, false), (200, true)]]

def part5 : Array Clause := #[
  [(200, false), (224, true)],
  [(18, false), (200, false), (201, true)],
  [(201, false), (225, true)],
  [(19, false), (201, false), (202, true)],
  [(202, false), (226, true)],
  [(20, false), (202, false), (203, true)],
  [(203, false), (227, true)],
  [(21, false), (203, false), (204, true)],
  [(204, false), (228, true)],
  [(22, false), (204, false), (205, true)],
  [(205, false), (229, true)],
  [(23, false), (205, false), (206, true)],
  [(206, false), (230, true)],
  [(24, false), (206, false), (207, true)],
  [(207, false), (231, true)],
  [(25, false), (207, false), (208, true)],
  [(208, false), (232, true)],
  [(26, false), (208, false), (209, true)],
  [(209, false), (233, true)],
  [(29, false), (209, false), (210, true)],
  [(210, false), (234, true)],
  [(30, false), (210, false), (211, true)],
  [(211, false), (235, true)],
  [(31, false), (211, false), (212, true)],
  [(212, false), (236, true)],
  [(32, false), (212, false), (213, true)],
  [(213, false), (237, true)],
  [(33, false), (213, false), (214, true)],
  [(214, false), (238, true)],
  [(35, false), (214, false), (215, true)],
  [(215, false), (239, true)],
  [(36, false), (215, false), (216, true)],
  [(216, false), (240, true)],
  [(37, false), (216, false), (217, true)],
  [(217, false), (241, true)],
  [(38, false), (217, false), (218, true)],
  [(218, false), (242, true)],
  [(39, false), (218, false), (219, true)],
  [(219, false), (243, true)],
  [(40, false), (219, false), (220, true)],
  [(220, false), (244, true)],
  [(41, false), (220, false), (221, true)],
  [(221, false), (245, true)],
  [(42, false), (221, false), (222, true)],
  [(222, false), (246, true)],
  [(43, false), (222, false)],
  [(17, false), (223, true)],
  [(18, false), (223, false), (224, true)],
  [(19, false), (224, false), (225, true)],
  [(20, false), (225, false), (226, true)],
  [(21, false), (226, false), (227, true)],
  [(22, false), (227, false), (228, true)],
  [(23, false), (228, false), (229, true)],
  [(24, false), (229, false), (230, true)],
  [(25, false), (230, false), (231, true)],
  [(26, false), (231, false), (232, true)],
  [(29, false), (232, false), (233, true)],
  [(30, false), (233, false), (234, true)],
  [(31, false), (234, false), (235, true)],
  [(32, false), (235, false), (236, true)],
  [(33, false), (236, false), (237, true)],
  [(35, false), (237, false), (238, true)],
  [(36, false), (238, false), (239, true)],
  [(37, false), (239, false), (240, true)]]

def part6 : Array Clause := #[
  [(38, false), (240, false), (241, true)],
  [(39, false), (241, false), (242, true)],
  [(40, false), (242, false), (243, true)],
  [(41, false), (243, false), (244, true)],
  [(42, false), (244, false), (245, true)],
  [(43, false), (245, false), (246, true)],
  [(44, false), (246, false)],
  [(10, true), (247, true)],
  [(247, false), (248, true)],
  [(11, true), (247, false), (249, true)],
  [(249, false), (250, true)],
  [(12, true), (249, false), (251, true)],
  [(251, false), (252, true)],
  [(13, true), (251, false), (253, true)],
  [(253, false), (254, true)],
  [(14, true), (253, false), (255, true)],
  [(255, false), (256, true)],
  [(15, true), (255, false), (257, true)],
  [(257, false), (258, true)],
  [(16, true), (257, false)],
  [(11, true), (248, true)],
  [(248, false), (259, true)],
  [(12, true), (248, false), (250, true)],
  [(250, false), (260, true)],
  [(13, true), (250, false), (252, true)],
  [(252, false), (261, true)],
  [(14, true), (252, false), (254, true)],
  [(254, false), (262, true)],
  [(15, true), (254, false), (256, true)],
  [(256, false), (263, true)],
  [(16, true), (256, false), (258, true)],
  [(258, false), (264, true)],
  [(17, true), (258, false)],
  [(12, true), (259, true)],
  [(13, true), (259, false), (260, true)],
  [(14, true), (260, false), (261, true)],
  [(15, true), (261, false), (262, true)],
  [(16, true), (262, false), (263, true)],
  [(17, true), (263, false), (264, true)],
  [(18, true), (264, false)],
  [(10, true), (265, true)],
  [(265, false), (266, true)],
  [(19, true), (265, false), (267, true)],
  [(267, false), (268, true)],
  [(20, true), (267, false), (269, true)],
  [(269, false), (270, true)],
  [(21, true), (269, false), (271, true)],
  [(271, false), (272, true)],
  [(22, true), (271, false), (273, true)],
  [(273, false), (274, true)],
  [(23, true), (273, false), (275, true)],
  [(275, false), (276, true)],
  [(24, true), (275, false)],
  [(19, true), (266, true)],
  [(266, false), (277, true)],
  [(20, true), (266, false), (268, true)],
  [(268, false), (278, true)],
  [(21, true), (268, false), (270, true)],
  [(270, false), (279, true)],
  [(22, true), (270, false), (272, true)],
  [(272, false), (280, true)],
  [(23, true), (272, false), (274, true)],
  [(274, false), (281, true)],
  [(24, true), (274, false), (276, true)]]

def part7 : Array Clause := #[
  [(276, false), (282, true)],
  [(25, true), (276, false)],
  [(20, true), (277, true)],
  [(21, true), (277, false), (278, true)],
  [(22, true), (278, false), (279, true)],
  [(23, true), (279, false), (280, true)],
  [(24, true), (280, false), (281, true)],
  [(25, true), (281, false), (282, true)],
  [(26, true), (282, false)],
  [(11, true), (283, true)],
  [(283, false), (284, true)],
  [(19, true), (283, false), (285, true)],
  [(285, false), (286, true)],
  [(29, true), (285, false), (287, true)],
  [(287, false), (288, true)],
  [(30, true), (287, false), (289, true)],
  [(289, false), (290, true)],
  [(31, true), (289, false)],
  [(19, true), (284, true)],
  [(284, false), (291, true)],
  [(29, true), (284, false), (286, true)],
  [(286, false), (292, true)],
  [(30, true), (286, false), (288, true)],
  [(288, false), (293, true)],
  [(31, true), (288, false), (290, true)],
  [(290, false), (294, true)],
  [(32, true), (290, false)],
  [(29, true), (291, true)],
  [(30, true), (291, false), (292, true)],
  [(31, true), (292, false), (293, true)],
  [(32, true), (293, false), (294, true)],
  [(33, true), (294, false)],
  [(12, true), (295, true)],
  [(295, false), (296, true)],
  [(20, true), (295, false), (297, true)],
  [(297, false), (298, true)],
  [(35, true), (297, false), (299, true)],
  [(299, false), (300, true)],
  [(36, true), (299, false)],
  [(20, true), (296, true)],
  [(296, false), (301, true)],
  [(35, true), (296, false), (298, true)],
  [(298, false), (302, true)],
  [(36, true), (298, false), (300, true)],
  [(300, false), (303, true)],
  [(37, true), (300, false)],
  [(35, true), (301, true)],
  [(301, false), (304, true)],
  [(36, true), (301, false), (302, true)],
  [(302, false), (305, true)],
  [(37, true), (302, false), (303, true)],
  [(303, false), (306, true)],
  [(38, true), (303, false)],
  [(36, true), (304, true)],
  [(37, true), (304, false), (305, true)],
  [(38, true), (305, false), (306, true)],
  [(39, true), (306, false)],
  [(13, true), (307, true)],
  [(307, false), (308, true)],
  [(21, true), (307, false), (309, true)],
  [(309, false), (310, true)],
  [(40, true), (309, false), (311, true)],
  [(311, false), (312, true)],
  [(41, true), (311, false)]]

def part8 : Array Clause := #[
  [(21, true), (308, true)],
  [(308, false), (313, true)],
  [(40, true), (308, false), (310, true)],
  [(310, false), (314, true)],
  [(41, true), (310, false), (312, true)],
  [(312, false), (315, true)],
  [(42, true), (312, false)],
  [(40, true), (313, true)],
  [(313, false), (316, true)],
  [(41, true), (313, false), (314, true)],
  [(314, false), (317, true)],
  [(42, true), (314, false), (315, true)],
  [(315, false), (318, true)],
  [(43, true), (315, false)],
  [(41, true), (316, true)],
  [(42, true), (316, false), (317, true)],
  [(43, true), (317, false), (318, true)],
  [(44, true), (318, false)],
  [(14, true), (319, true)],
  [(319, false), (320, true)],
  [(22, true), (319, false), (321, true)],
  [(321, false), (322, true)],
  [(29, true), (321, false)],
  [(22, true), (320, true)],
  [(320, false), (323, true)],
  [(29, true), (320, false), (322, true)],
  [(322, false), (324, true)],
  [(35, true), (322, false)],
  [(29, true), (323, true)],
  [(35, true), (323, false), (324, true)],
  [(40, true), (324, false)],
  [(15, true), (325, true)],
  [(325, false), (326, true)],
  [(23, true), (325, false)],
  [(23, true), (326, true)],
  [(326, false), (327, true)],
  [(30, true), (326, false)],
  [(30, true), (327, true)],
  [(327, false), (328, true)],
  [(36, true), (327, false)],
  [(36, true), (328, true)],
  [(41, true), (328, false)],
  [(16, true), (329, true)],
  [(329, false), (330, true)],
  [(24, true), (329, false)],
  [(24, true), (330, true)],
  [(330, false), (331, true)],
  [(31, true), (330, false)],
  [(31, true), (331, true)],
  [(331, false), (332, true)],
  [(37, true), (331, false)],
  [(37, true), (332, true)],
  [(42, true), (332, false)],
  [(17, true), (333, true)],
  [(333, false), (334, true)],
  [(25, true), (333, false)],
  [(25, true), (334, true)],
  [(334, false), (335, true)],
  [(32, true), (334, false)],
  [(32, true), (335, true)],
  [(335, false), (336, true)],
  [(38, true), (335, false)],
  [(38, true), (336, true)],
  [(43, true), (336, false)]]

def part9 : Array Clause := #[
  [(18, true), (337, true)],
  [(337, false), (338, true)],
  [(26, true), (337, false)],
  [(26, true), (338, true)],
  [(338, false), (339, true)],
  [(33, true), (338, false)],
  [(33, true), (339, true)],
  [(339, false), (340, true)],
  [(39, true), (339, false)],
  [(39, true), (340, true)],
  [(44, true), (340, false)],
  [(10, false), (11, false), (19, false)],
  [(10, false), (14, false), (22, false)],
  [(11, false), (14, false), (29, false)],
  [(19, false), (22, false), (29, false)],
  [(10, false), (11, false), (14, false), (19, false), (22, false), (29, false)],
  [(10, false), (11, false), (15, false), (19, false), (23, false), (30, false)],
  [(10, false), (11, false), (16, false), (19, false), (24, false), (31, false)],
  [(10, false), (11, false), (17, false), (19, false), (25, false), (32, false)],
  [(10, false), (11, false), (18, false), (19, false), (26, false), (33, false)],
  [(10, false), (12, false), (14, false), (20, false), (22, false), (35, false)],
  [(10, false), (12, false), (15, false), (20, false), (23, false), (36, false)],
  [(10, false), (12, false), (16, false), (20, false), (24, false), (37, false)],
  [(10, false), (12, false), (17, false), (20, false), (25, false), (38, false)],
  [(10, false), (12, false), (18, false), (20, false), (26, false), (39, false)],
  [(10, false), (13, false), (14, false), (21, false), (22, false), (40, false)],
  [(10, false), (13, false), (15, false), (21, false), (23, false), (41, false)],
  [(10, false), (13, false), (16, false), (21, false), (24, false), (42, false)],
  [(10, false), (13, false), (17, false), (21, false), (25, false), (43, false)],
  [(10, false), (13, false), (18, false), (21, false), (26, false), (44, false)],
  [(12, true), (13, false)],
  [(12, true), (13, true), (341, true)],
  [(12, false), (13, false), (341, true)],
  [(341, false), (20, true), (21, false)],
  [(341, false), (20, true), (21, true), (342, true)],
  [(341, false), (20, false), (21, false), (342, true)],
  [(342, false), (35, true), (40, false)],
  [(342, false), (35, true), (40, true), (343, true)],
  [(342, false), (35, false), (40, false), (343, true)],
  [(343, false), (36, true), (41, false)],
  [(343, false), (36, true), (41, true), (344, true)],
  [(343, false), (36, false), (41, false), (344, true)],
  [(344, false), (37, true), (42, false)],
  [(344, false), (37, true), (42, true), (345, true)],
  [(344, false), (37, false), (42, false), (345, true)],
  [(345, false), (38, true), (43, false)],
  [(345, false), (38, true), (43, true), (346, true)],
  [(345, false), (38, false), (43, false), (346, true)],
  [(346, false), (39, true), (44, false)],
  [(346, false), (39, true), (44, true), (347, true)],
  [(346, false), (39, false), (44, false), (347, true)],
  [(15, true), (16, false)],
  [(15, true), (16, true), (348, true)],
  [(15, false), (16, false), (348, true)],
  [(348, false), (23, true), (24, false)],
  [(348, false), (23, true), (24, true), (349, true)],
  [(348, false), (23, false), (24, false), (349, true)],
  [(349, false), (30, true), (31, false)],
  [(349, false), (30, true), (31, true), (350, true)],
  [(349, false), (30, false), (31, false), (350, true)],
  [(350, false), (36, true), (37, false)],
  [(350, false), (36, true), (37, true), (351, true)],
  [(350, false), (36, false), (37, false), (351, true)],
  [(351, false), (41, true), (42, false)]]

def part10 : Array Clause := #[
  [(351, false), (41, true), (42, true), (352, true)],
  [(351, false), (41, false), (42, false), (352, true)],
  [(15, true), (17, false)],
  [(15, true), (17, true), (353, true)],
  [(15, false), (17, false), (353, true)],
  [(353, false), (23, true), (25, false)],
  [(353, false), (23, true), (25, true), (354, true)],
  [(353, false), (23, false), (25, false), (354, true)],
  [(354, false), (30, true), (32, false)],
  [(354, false), (30, true), (32, true), (355, true)],
  [(354, false), (30, false), (32, false), (355, true)],
  [(355, false), (36, true), (38, false)],
  [(355, false), (36, true), (38, true), (356, true)],
  [(355, false), (36, false), (38, false), (356, true)],
  [(356, false), (41, true), (43, false)],
  [(356, false), (41, true), (43, true), (357, true)],
  [(356, false), (41, false), (43, false), (357, true)],
  [(15, true), (18, false)],
  [(15, true), (18, true), (358, true)],
  [(15, false), (18, false), (358, true)],
  [(358, false), (23, true), (26, false)],
  [(358, false), (23, true), (26, true), (359, true)],
  [(358, false), (23, false), (26, false), (359, true)],
  [(359, false), (30, true), (33, false)],
  [(359, false), (30, true), (33, true), (360, true)],
  [(359, false), (30, false), (33, false), (360, true)],
  [(360, false), (36, true), (39, false)],
  [(360, false), (36, true), (39, true), (361, true)],
  [(360, false), (36, false), (39, false), (361, true)],
  [(361, false), (41, true), (44, false)],
  [(361, false), (41, true), (44, true), (362, true)],
  [(361, false), (41, false), (44, false), (362, true)],
  [(16, true), (17, false)],
  [(16, true), (17, true), (363, true)],
  [(16, false), (17, false), (363, true)],
  [(363, false), (24, true), (25, false)],
  [(363, false), (24, true), (25, true), (364, true)],
  [(363, false), (24, false), (25, false), (364, true)],
  [(364, false), (31, true), (32, false)],
  [(364, false), (31, true), (32, true), (365, true)],
  [(364, false), (31, false), (32, false), (365, true)],
  [(365, false), (37, true), (38, false)],
  [(365, false), (37, true), (38, true), (366, true)],
  [(365, false), (37, false), (38, false), (366, true)],
  [(366, false), (42, true), (43, false)],
  [(366, false), (42, true), (43, true), (367, true)],
  [(366, false), (42, false), (43, false), (367, true)],
  [(16, true), (18, false)],
  [(16, true), (18, true), (368, true)],
  [(16, false), (18, false), (368, true)],
  [(368, false), (24, true), (26, false)],
  [(368, false), (24, true), (26, true), (369, true)],
  [(368, false), (24, false), (26, false), (369, true)],
  [(369, false), (31, true), (33, false)],
  [(369, false), (31, true), (33, true), (370, true)],
  [(369, false), (31, false), (33, false), (370, true)],
  [(370, false), (37, true), (39, false)],
  [(370, false), (37, true), (39, true), (371, true)],
  [(370, false), (37, false), (39, false), (371, true)],
  [(371, false), (42, true), (44, false)],
  [(371, false), (42, true), (44, true), (372, true)],
  [(371, false), (42, false), (44, false), (372, true)],
  [(17, true), (18, false)],
  [(17, true), (18, true), (373, true)]]

def part11 : Array Clause := #[
  [(17, false), (18, false), (373, true)],
  [(373, false), (25, true), (26, false)],
  [(373, false), (25, true), (26, true), (374, true)],
  [(373, false), (25, false), (26, false), (374, true)],
  [(374, false), (32, true), (33, false)],
  [(374, false), (32, true), (33, true), (375, true)],
  [(374, false), (32, false), (33, false), (375, true)],
  [(375, false), (38, true), (39, false)],
  [(375, false), (38, true), (39, true), (376, true)],
  [(375, false), (38, false), (39, false), (376, true)],
  [(376, false), (43, true), (44, false)],
  [(376, false), (43, true), (44, true), (377, true)],
  [(376, false), (43, false), (44, false), (377, true)],
  [(10, true)],
  [(11, true), (12, true), (13, true)],
  [(11, true), (13, true)],
  [(11, true), (12, true)],
  [(11, true)],
  [(14, true), (15, true), (16, true), (17, true), (18, true)],
  [(14, true), (16, true), (17, true), (18, true)],
  [(14, true), (15, true), (17, true), (18, true)],
  [(14, true), (17, true), (18, true)],
  [(14, true), (15, true), (16, true), (18, true)],
  [(14, true), (16, true), (18, true)],
  [(14, true), (15, true), (18, true)],
  [(14, true), (18, true)],
  [(14, true), (15, true), (16, true), (17, true)],
  [(14, true), (16, true), (17, true)],
  [(14, true), (15, true), (17, true)],
  [(14, true), (17, true)],
  [(14, true), (15, true), (16, true)],
  [(14, true), (16, true)],
  [(14, true), (15, true)],
  [(14, true)],
  [(19, true), (20, true), (21, true)],
  [(19, true), (21, true)],
  [(19, true), (20, true)],
  [(19, true)],
  [(22, true), (23, true), (24, true), (25, true), (26, true)],
  [(22, true), (24, true), (25, true), (26, true)],
  [(22, true), (23, true), (25, true), (26, true)],
  [(22, true), (25, true), (26, true)],
  [(22, true), (23, true), (24, true), (26, true)],
  [(22, true), (24, true), (26, true)],
  [(22, true), (23, true), (26, true)],
  [(22, true), (26, true)],
  [(22, true), (23, true), (24, true), (25, true)],
  [(22, true), (24, true), (25, true)],
  [(22, true), (23, true), (25, true)],
  [(22, true), (25, true)],
  [(22, true), (23, true), (24, true)],
  [(22, true), (24, true)],
  [(22, true), (23, true)],
  [(22, true)],
  [(29, true), (30, true), (31, true), (32, true), (33, true)],
  [(29, true), (30, true), (31, true), (32, true), (33, true), (35, true), (36, true), (37, true), (38, true), (39, true)],
  [(29, true), (30, true), (31, true), (32, true), (33, true), (40, true), (41, true), (42, true), (43, true), (44, true)],
  [(29, true), (30, true), (31, true), (32, true), (33, true), (35, true), (36, true), (37, true), (38, true), (39, true), (40, true), (41, true), (42, true), (43, true), (44, true)],
  [(29, true), (31, true), (32, true), (33, true), (36, true), (41, true)],
  [(29, true), (31, true), (32, true), (33, true), (35, true), (37, true), (38, true), (39, true), (41, true)],
  [(29, true), (31, true), (32, true), (33, true), (36, true), (40, true), (42, true), (43, true), (44, true)],
  [(29, true), (31, true), (32, true), (33, true), (35, true), (37, true), (38, true), (39, true), (40, true), (42, true), (43, true), (44, true)],
  [(29, true), (30, true), (32, true), (33, true), (37, true), (42, true)],
  [(29, true), (30, true), (32, true), (33, true), (35, true), (36, true), (38, true), (39, true), (42, true)]]

def part12 : Array Clause := #[
  [(29, true), (30, true), (32, true), (33, true), (37, true), (40, true), (41, true), (43, true), (44, true)],
  [(29, true), (30, true), (32, true), (33, true), (35, true), (36, true), (38, true), (39, true), (40, true), (41, true), (43, true), (44, true)],
  [(29, true), (32, true), (33, true), (36, true), (37, true), (41, true), (42, true)],
  [(29, true), (32, true), (33, true), (35, true), (38, true), (39, true), (41, true), (42, true)],
  [(29, true), (32, true), (33, true), (36, true), (37, true), (40, true), (43, true), (44, true)],
  [(29, true), (32, true), (33, true), (35, true), (38, true), (39, true), (40, true), (43, true), (44, true)],
  [(29, true), (30, true), (31, true), (33, true), (38, true), (43, true)],
  [(29, true), (30, true), (31, true), (33, true), (35, true), (36, true), (37, true), (39, true), (43, true)],
  [(29, true), (30, true), (31, true), (33, true), (38, true), (40, true), (41, true), (42, true), (44, true)],
  [(29, true), (30, true), (31, true), (33, true), (35, true), (36, true), (37, true), (39, true), (40, true), (41, true), (42, true), (44, true)],
  [(29, true), (31, true), (33, true), (36, true), (38, true), (41, true), (43, true)],
  [(29, true), (31, true), (33, true), (35, true), (37, true), (39, true), (41, true), (43, true)],
  [(29, true), (31, true), (33, true), (36, true), (38, true), (40, true), (42, true), (44, true)],
  [(29, true), (31, true), (33, true), (35, true), (37, true), (39, true), (40, true), (42, true), (44, true)],
  [(29, true), (30, true), (33, true), (37, true), (38, true), (42, true), (43, true)],
  [(29, true), (30, true), (33, true), (35, true), (36, true), (39, true), (42, true), (43, true)],
  [(29, true), (30, true), (33, true), (37, true), (38, true), (40, true), (41, true), (44, true)],
  [(29, true), (30, true), (33, true), (35, true), (36, true), (39, true), (40, true), (41, true), (44, true)],
  [(29, true), (33, true), (36, true), (37, true), (38, true), (41, true), (42, true), (43, true)],
  [(29, true), (33, true), (35, true), (39, true), (41, true), (42, true), (43, true)],
  [(29, true), (33, true), (36, true), (37, true), (38, true), (40, true), (44, true)],
  [(29, true), (33, true), (35, true), (39, true), (40, true), (44, true)],
  [(29, true), (30, true), (31, true), (32, true), (39, true), (44, true)],
  [(29, true), (30, true), (31, true), (32, true), (35, true), (36, true), (37, true), (38, true), (44, true)],
  [(29, true), (30, true), (31, true), (32, true), (39, true), (40, true), (41, true), (42, true), (43, true)],
  [(29, true), (30, true), (31, true), (32, true), (35, true), (36, true), (37, true), (38, true), (40, true), (41, true), (42, true), (43, true)],
  [(29, true), (31, true), (32, true), (36, true), (39, true), (41, true), (44, true)],
  [(29, true), (31, true), (32, true), (35, true), (37, true), (38, true), (41, true), (44, true)],
  [(29, true), (31, true), (32, true), (36, true), (39, true), (40, true), (42, true), (43, true)],
  [(29, true), (31, true), (32, true), (35, true), (37, true), (38, true), (40, true), (42, true), (43, true)],
  [(29, true), (30, true), (32, true), (37, true), (39, true), (42, true), (44, true)],
  [(29, true), (30, true), (32, true), (35, true), (36, true), (38, true), (42, true), (44, true)],
  [(29, true), (30, true), (32, true), (37, true), (39, true), (40, true), (41, true), (43, true)],
  [(29, true), (30, true), (32, true), (35, true), (36, true), (38, true), (40, true), (41, true), (43, true)],
  [(29, true), (32, true), (36, true), (37, true), (39, true), (41, true), (42, true), (44, true)],
  [(29, true), (32, true), (35, true), (38, true), (41, true), (42, true), (44, true)],
  [(29, true), (32, true), (36, true), (37, true), (39, true), (40, true), (43, true)],
  [(29, true), (32, true), (35, true), (38, true), (40, true), (43, true)],
  [(29, true), (30, true), (31, true), (38, true), (39, true), (43, true), (44, true)],
  [(29, true), (30, true), (31, true), (35, true), (36, true), (37, true), (43, true), (44, true)],
  [(29, true), (30, true), (31, true), (38, true), (39, true), (40, true), (41, true), (42, true)],
  [(29, true), (30, true), (31, true), (35, true), (36, true), (37, true), (40, true), (41, true), (42, true)],
  [(29, true), (31, true), (36, true), (38, true), (39, true), (41, true), (43, true), (44, true)],
  [(29, true), (31, true), (35, true), (37, true), (41, true), (43, true), (44, true)],
  [(29, true), (31, true), (36, true), (38, true), (39, true), (40, true), (42, true)],
  [(29, true), (31, true), (35, true), (37, true), (40, true), (42, true)],
  [(29, true), (30, true), (37, true), (38, true), (39, true), (42, true), (43, true), (44, true)],
  [(29, true), (30, true), (35, true), (36, true), (42, true), (43, true), (44, true)],
  [(29, true), (30, true), (37, true), (38, true), (39, true), (40, true), (41, true)],
  [(29, true), (30, true), (35, true), (36, true), (40, true), (41, true)],
  [(29, true), (36, true), (37, true), (38, true), (39, true), (41, true), (42, true), (43, true), (44, true)],
  [(29, true), (35, true), (41, true), (42, true), (43, true), (44, true)],
  [(29, true), (36, true), (37, true), (38, true), (39, true), (40, true)],
  [(29, true), (35, true), (40, true)]]

def formula : CNF Nat := ⟨part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12⟩

private theorem holds_cons (a : Nat → Bool) {c : Clause} {cs : List Clause}
    (h : c.eval a = true) (hs : ∀ d ∈ cs, d.eval a = true) :
    ∀ d ∈ c :: cs, d.eval a = true := List.forall_mem_cons.mpr ⟨h, hs⟩

private theorem holds_nil (a : Nat → Bool) :
    ∀ d ∈ ([] : List Clause), d.eval a = true := by simp

def hints0 : List Clause := [
    [(0, true)],
    [(1, true)],
    [(2, true)],
    [(3, false)],
    [(4, false)],
    [(5, true)],
    [(6, false)],
    [(7, false)],
    [(8, false)],
    [(9, false)],
    [(27, false)],
    [(28, false)],
    [(34, false)],
    [(45, false)],
    [(46, false)],
    [(47, false)],
    [(48, false)],
    [(49, false)],
    [(50, false)],
    [(51, false)],
    [(52, false)],
    [(53, false)],
    [(54, false)],
    [(10, true)],
    [(11, true)],
    [(14, true)],
    [(19, true)],
    [(22, true)],
    [(10, false), (55, true)],
    [(55, false), (56, true)],
    [(11, false), (55, false), (57, true)],
    [(57, false), (58, true)],
    [(56, false), (103, true)],
    [(58, false), (104, true)],
    [(103, false), (127, true)],
    [(104, false), (128, true)],
    [(14, false), (104, false), (105, true)],
    [(105, false), (129, true)],
    [(127, false), (151, true)],
    [(128, false), (152, true)],
    [(129, false), (153, true)],
    [(151, false), (175, true)],
    [(152, false), (176, true)],
    [(153, false), (177, true)],
    [(175, false), (199, true)],
    [(176, false), (200, true)],
    [(177, false), (201, true)],
    [(199, false), (223, true)],
    [(200, false), (224, true)],
    [(201, false), (225, true)],
    [(19, false), (201, false), (202, true)],
    [(202, false), (226, true)],
    [(10, false), (11, false), (19, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check0 : rup [] hints0 = true := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem formula_unsat : formula.Unsat := by
  intro a
  cases h : formula.eval a with
  | false => rfl
  | true =>
    exfalso
    have sat : ∀ c ∈ formula.clauses, c.eval a = true := Array.all_eq_true'.mp h
    have partSat0 (c : Clause) (hc : c ∈ part0) : c.eval a = true := by
      apply sat c
      simp [formula, hc]
    have partSat1 (c : Clause) (hc : c ∈ part1) : c.eval a = true := by
      apply sat c
      simp [formula, hc]
    have partSat2 (c : Clause) (hc : c ∈ part2) : c.eval a = true := by
      apply sat c
      simp [formula, hc]
    have partSat3 (c : Clause) (hc : c ∈ part3) : c.eval a = true := by
      apply sat c
      simp [formula, hc]
    have partSat4 (c : Clause) (hc : c ∈ part4) : c.eval a = true := by
      apply sat c
      simp [formula, hc]
    have partSat5 (c : Clause) (hc : c ∈ part5) : c.eval a = true := by
      apply sat c
      simp [formula, hc]
    have partSat9 (c : Clause) (hc : c ∈ part9) : c.eval a = true := by
      apply sat c
      simp [formula, hc]
    have partSat11 (c : Clause) (hc : c ∈ part11) : c.eval a = true := by
      apply sat c
      simp [formula, hc]
    have c0 : CNF.Clause.eval a [(0, true)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 0) (by decide))
    have c1 : CNF.Clause.eval a [(1, true)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 1) (by decide))
    have c2 : CNF.Clause.eval a [(2, true)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 2) (by decide))
    have c3 : CNF.Clause.eval a [(3, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 3) (by decide))
    have c4 : CNF.Clause.eval a [(4, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 4) (by decide))
    have c5 : CNF.Clause.eval a [(5, true)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 5) (by decide))
    have c6 : CNF.Clause.eval a [(6, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 6) (by decide))
    have c7 : CNF.Clause.eval a [(7, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 7) (by decide))
    have c8 : CNF.Clause.eval a [(8, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 8) (by decide))
    have c9 : CNF.Clause.eval a [(9, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 9) (by decide))
    have c10 : CNF.Clause.eval a [(27, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 10) (by decide))
    have c11 : CNF.Clause.eval a [(28, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 11) (by decide))
    have c12 : CNF.Clause.eval a [(34, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 12) (by decide))
    have c13 : CNF.Clause.eval a [(45, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 13) (by decide))
    have c14 : CNF.Clause.eval a [(46, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 14) (by decide))
    have c15 : CNF.Clause.eval a [(47, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 15) (by decide))
    have c16 : CNF.Clause.eval a [(48, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 16) (by decide))
    have c17 : CNF.Clause.eval a [(49, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 17) (by decide))
    have c18 : CNF.Clause.eval a [(50, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 18) (by decide))
    have c19 : CNF.Clause.eval a [(51, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 19) (by decide))
    have c20 : CNF.Clause.eval a [(52, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 20) (by decide))
    have c21 : CNF.Clause.eval a [(53, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 21) (by decide))
    have c22 : CNF.Clause.eval a [(54, false)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 22) (by decide))
    have c23 : CNF.Clause.eval a [(10, false), (55, true)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 23) (by decide))
    have c24 : CNF.Clause.eval a [(55, false), (56, true)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 24) (by decide))
    have c25 : CNF.Clause.eval a [(11, false), (55, false), (57, true)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 25) (by decide))
    have c26 : CNF.Clause.eval a [(57, false), (58, true)] = true :=
      partSat0 _ (Array.getElem_mem (xs := part0) (i := 26) (by decide))
    have c73 : CNF.Clause.eval a [(56, false), (103, true)] = true :=
      partSat1 _ (Array.getElem_mem (xs := part1) (i := 9) (by decide))
    have c75 : CNF.Clause.eval a [(58, false), (104, true)] = true :=
      partSat1 _ (Array.getElem_mem (xs := part1) (i := 11) (by decide))
    have c122 : CNF.Clause.eval a [(103, false), (127, true)] = true :=
      partSat1 _ (Array.getElem_mem (xs := part1) (i := 58) (by decide))
    have c124 : CNF.Clause.eval a [(104, false), (128, true)] = true :=
      partSat1 _ (Array.getElem_mem (xs := part1) (i := 60) (by decide))
    have c125 : CNF.Clause.eval a [(14, false), (104, false), (105, true)] = true :=
      partSat1 _ (Array.getElem_mem (xs := part1) (i := 61) (by decide))
    have c126 : CNF.Clause.eval a [(105, false), (129, true)] = true :=
      partSat1 _ (Array.getElem_mem (xs := part1) (i := 62) (by decide))
    have c171 : CNF.Clause.eval a [(127, false), (151, true)] = true :=
      partSat2 _ (Array.getElem_mem (xs := part2) (i := 43) (by decide))
    have c173 : CNF.Clause.eval a [(128, false), (152, true)] = true :=
      partSat2 _ (Array.getElem_mem (xs := part2) (i := 45) (by decide))
    have c175 : CNF.Clause.eval a [(129, false), (153, true)] = true :=
      partSat2 _ (Array.getElem_mem (xs := part2) (i := 47) (by decide))
    have c220 : CNF.Clause.eval a [(151, false), (175, true)] = true :=
      partSat3 _ (Array.getElem_mem (xs := part3) (i := 28) (by decide))
    have c222 : CNF.Clause.eval a [(152, false), (176, true)] = true :=
      partSat3 _ (Array.getElem_mem (xs := part3) (i := 30) (by decide))
    have c224 : CNF.Clause.eval a [(153, false), (177, true)] = true :=
      partSat3 _ (Array.getElem_mem (xs := part3) (i := 32) (by decide))
    have c269 : CNF.Clause.eval a [(175, false), (199, true)] = true :=
      partSat4 _ (Array.getElem_mem (xs := part4) (i := 13) (by decide))
    have c271 : CNF.Clause.eval a [(176, false), (200, true)] = true :=
      partSat4 _ (Array.getElem_mem (xs := part4) (i := 15) (by decide))
    have c273 : CNF.Clause.eval a [(177, false), (201, true)] = true :=
      partSat4 _ (Array.getElem_mem (xs := part4) (i := 17) (by decide))
    have c318 : CNF.Clause.eval a [(199, false), (223, true)] = true :=
      partSat4 _ (Array.getElem_mem (xs := part4) (i := 62) (by decide))
    have c320 : CNF.Clause.eval a [(200, false), (224, true)] = true :=
      partSat5 _ (Array.getElem_mem (xs := part5) (i := 0) (by decide))
    have c322 : CNF.Clause.eval a [(201, false), (225, true)] = true :=
      partSat5 _ (Array.getElem_mem (xs := part5) (i := 2) (by decide))
    have c323 : CNF.Clause.eval a [(19, false), (201, false), (202, true)] = true :=
      partSat5 _ (Array.getElem_mem (xs := part5) (i := 3) (by decide))
    have c324 : CNF.Clause.eval a [(202, false), (226, true)] = true :=
      partSat5 _ (Array.getElem_mem (xs := part5) (i := 4) (by decide))
    have c587 : CNF.Clause.eval a [(10, false), (11, false), (19, false)] = true :=
      partSat9 _ (Array.getElem_mem (xs := part9) (i := 11) (by decide))
    have c717 : CNF.Clause.eval a [(10, true)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 13) (by decide))
    have c721 : CNF.Clause.eval a [(11, true)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 17) (by decide))
    have c737 : CNF.Clause.eval a [(14, true)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 33) (by decide))
    have c741 : CNF.Clause.eval a [(19, true)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 37) (by decide))
    have c757 : CNF.Clause.eval a [(22, true)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 53) (by decide))
    have c822 := rup_sound [] hints0 check0 a (holds_cons a c0 (holds_cons a c1 (holds_cons a c2 (holds_cons a c3 (holds_cons a c4 (holds_cons a c5 (holds_cons a c6 (holds_cons a c7 (holds_cons a c8 (holds_cons a c9 (holds_cons a c10 (holds_cons a c11 (holds_cons a c12 (holds_cons a c13 (holds_cons a c14 (holds_cons a c15 (holds_cons a c16 (holds_cons a c17 (holds_cons a c18 (holds_cons a c19 (holds_cons a c20 (holds_cons a c21 (holds_cons a c22 (holds_cons a c717 (holds_cons a c721 (holds_cons a c737 (holds_cons a c741 (holds_cons a c757 (holds_cons a c23 (holds_cons a c24 (holds_cons a c25 (holds_cons a c26 (holds_cons a c73 (holds_cons a c75 (holds_cons a c122 (holds_cons a c124 (holds_cons a c125 (holds_cons a c126 (holds_cons a c171 (holds_cons a c173 (holds_cons a c175 (holds_cons a c220 (holds_cons a c222 (holds_cons a c224 (holds_cons a c269 (holds_cons a c271 (holds_cons a c273 (holds_cons a c318 (holds_cons a c320 (holds_cons a c322 (holds_cons a c323 (holds_cons a c324 (holds_cons a c587 (holds_nil a))))))))))))))))))))))))))))))))))))))))))))))))))))))
    exact Bool.false_ne_true c822

end W868.BCP06

#print axioms W868.BCP06.formula_unsat
