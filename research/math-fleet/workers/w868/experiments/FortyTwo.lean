module
prelude
public import W868Draft.UnitPropagation

@[expose] public section

namespace W868.FortyTwo

open Std.Sat W868.UnitPropagation

/- n11-1x1-2x1-3x1-4x1
DIMACS SHA-256 c88df5e035450a38f3782f3e29916676c67e9658e7e0705cd98393664badef33
LRAT SHA-256 0c06c4bc229d1635322e9f79f7e6b0c871b0c6b8fdf9b2c2e5cc3b2ce148d31a
-/

def part0 : Array Clause := #[
  [(0, true)],
  [(1, true)],
  [(2, false)],
  [(3, true)],
  [(4, false)],
  [(5, false)],
  [(6, true)],
  [(7, false)],
  [(8, false)],
  [(9, false)],
  [(19, false)],
  [(34, false)],
  [(35, false)],
  [(40, false)],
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
  [(20, false), (71, false), (73, true)],
  [(73, false), (74, true)],
  [(21, false), (73, false), (75, true)],
  [(75, false), (76, true)],
  [(22, false), (75, false), (77, true)],
  [(77, false), (78, true)],
  [(23, false), (77, false), (79, true)],
  [(79, false), (80, true)],
  [(24, false), (79, false), (81, true)],
  [(81, false), (82, true)],
  [(25, false), (81, false), (83, true)],
  [(83, false), (84, true)],
  [(26, false), (83, false), (85, true)],
  [(85, false), (86, true)],
  [(27, false), (85, false), (87, true)],
  [(87, false), (88, true)],
  [(28, false), (87, false), (89, true)],
  [(89, false), (90, true)],
  [(29, false), (89, false), (91, true)],
  [(91, false), (92, true)],
  [(30, false), (91, false), (93, true)],
  [(93, false), (94, true)],
  [(31, false), (93, false), (95, true)],
  [(95, false), (96, true)],
  [(32, false), (95, false), (97, true)],
  [(97, false), (98, true)]]

def part1 : Array Clause := #[
  [(33, false), (97, false), (99, true)],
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
  [(20, false), (70, false), (72, true)],
  [(72, false), (111, true)],
  [(21, false), (72, false), (74, true)],
  [(74, false), (112, true)],
  [(22, false), (74, false), (76, true)],
  [(76, false), (113, true)],
  [(23, false), (76, false), (78, true)],
  [(78, false), (114, true)],
  [(24, false), (78, false), (80, true)],
  [(80, false), (115, true)],
  [(25, false), (80, false), (82, true)],
  [(82, false), (116, true)],
  [(26, false), (82, false), (84, true)],
  [(84, false), (117, true)],
  [(27, false), (84, false), (86, true)],
  [(86, false), (118, true)],
  [(28, false), (86, false), (88, true)],
  [(88, false), (119, true)],
  [(29, false), (88, false), (90, true)],
  [(90, false), (120, true)],
  [(30, false), (90, false), (92, true)],
  [(92, false), (121, true)],
  [(31, false), (92, false), (94, true)],
  [(94, false), (122, true)],
  [(32, false), (94, false), (96, true)],
  [(96, false), (123, true)],
  [(33, false), (96, false), (98, true)],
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
  [(15, false), (105, false), (106, true)],
  [(106, false), (130, true)],
  [(16, false), (106, false), (107, true)],
  [(107, false), (131, true)]]

def part2 : Array Clause := #[
  [(17, false), (107, false), (108, true)],
  [(108, false), (132, true)],
  [(18, false), (108, false), (109, true)],
  [(109, false), (133, true)],
  [(20, false), (109, false), (110, true)],
  [(110, false), (134, true)],
  [(21, false), (110, false), (111, true)],
  [(111, false), (135, true)],
  [(22, false), (111, false), (112, true)],
  [(112, false), (136, true)],
  [(23, false), (112, false), (113, true)],
  [(113, false), (137, true)],
  [(24, false), (113, false), (114, true)],
  [(114, false), (138, true)],
  [(25, false), (114, false), (115, true)],
  [(115, false), (139, true)],
  [(26, false), (115, false), (116, true)],
  [(116, false), (140, true)],
  [(27, false), (116, false), (117, true)],
  [(117, false), (141, true)],
  [(28, false), (117, false), (118, true)],
  [(118, false), (142, true)],
  [(29, false), (118, false), (119, true)],
  [(119, false), (143, true)],
  [(30, false), (119, false), (120, true)],
  [(120, false), (144, true)],
  [(31, false), (120, false), (121, true)],
  [(121, false), (145, true)],
  [(32, false), (121, false), (122, true)],
  [(122, false), (146, true)],
  [(33, false), (122, false), (123, true)],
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
  [(20, false), (132, false), (133, true)],
  [(133, false), (157, true)],
  [(21, false), (133, false), (134, true)],
  [(134, false), (158, true)],
  [(22, false), (134, false), (135, true)],
  [(135, false), (159, true)],
  [(23, false), (135, false), (136, true)],
  [(136, false), (160, true)],
  [(24, false), (136, false), (137, true)],
  [(137, false), (161, true)],
  [(25, false), (137, false), (138, true)],
  [(138, false), (162, true)],
  [(26, false), (138, false), (139, true)]]

def part3 : Array Clause := #[
  [(139, false), (163, true)],
  [(27, false), (139, false), (140, true)],
  [(140, false), (164, true)],
  [(28, false), (140, false), (141, true)],
  [(141, false), (165, true)],
  [(29, false), (141, false), (142, true)],
  [(142, false), (166, true)],
  [(30, false), (142, false), (143, true)],
  [(143, false), (167, true)],
  [(31, false), (143, false), (144, true)],
  [(144, false), (168, true)],
  [(32, false), (144, false), (145, true)],
  [(145, false), (169, true)],
  [(33, false), (145, false), (146, true)],
  [(146, false), (170, true)],
  [(36, false), (146, false), (147, true)],
  [(147, false), (171, true)],
  [(37, false), (147, false), (148, true)],
  [(148, false), (172, true)],
  [(38, false), (148, false), (149, true)],
  [(149, false), (173, true)],
  [(39, false), (149, false), (150, true)],
  [(150, false), (174, true)],
  [(41, false), (150, false)],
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
  [(20, false), (155, false), (156, true)],
  [(156, false), (180, true)],
  [(21, false), (156, false), (157, true)],
  [(157, false), (181, true)],
  [(22, false), (157, false), (158, true)],
  [(158, false), (182, true)],
  [(23, false), (158, false), (159, true)],
  [(159, false), (183, true)],
  [(24, false), (159, false), (160, true)],
  [(160, false), (184, true)],
  [(25, false), (160, false), (161, true)],
  [(161, false), (185, true)],
  [(26, false), (161, false), (162, true)],
  [(162, false), (186, true)],
  [(27, false), (162, false), (163, true)],
  [(163, false), (187, true)],
  [(28, false), (163, false), (164, true)],
  [(164, false), (188, true)],
  [(29, false), (164, false), (165, true)],
  [(165, false), (189, true)],
  [(30, false), (165, false), (166, true)],
  [(166, false), (190, true)],
  [(31, false), (166, false), (167, true)],
  [(167, false), (191, true)],
  [(32, false), (167, false), (168, true)],
  [(168, false), (192, true)],
  [(33, false), (168, false), (169, true)],
  [(169, false), (193, true)],
  [(36, false), (169, false), (170, true)],
  [(170, false), (194, true)]]

def part4 : Array Clause := #[
  [(37, false), (170, false), (171, true)],
  [(171, false), (195, true)],
  [(38, false), (171, false), (172, true)],
  [(172, false), (196, true)],
  [(39, false), (172, false), (173, true)],
  [(173, false), (197, true)],
  [(41, false), (173, false), (174, true)],
  [(174, false), (198, true)],
  [(42, false), (174, false)],
  [(15, false), (175, true)],
  [(175, false), (199, true)],
  [(16, false), (175, false), (176, true)],
  [(176, false), (200, true)],
  [(17, false), (176, false), (177, true)],
  [(177, false), (201, true)],
  [(18, false), (177, false), (178, true)],
  [(178, false), (202, true)],
  [(20, false), (178, false), (179, true)],
  [(179, false), (203, true)],
  [(21, false), (179, false), (180, true)],
  [(180, false), (204, true)],
  [(22, false), (180, false), (181, true)],
  [(181, false), (205, true)],
  [(23, false), (181, false), (182, true)],
  [(182, false), (206, true)],
  [(24, false), (182, false), (183, true)],
  [(183, false), (207, true)],
  [(25, false), (183, false), (184, true)],
  [(184, false), (208, true)],
  [(26, false), (184, false), (185, true)],
  [(185, false), (209, true)],
  [(27, false), (185, false), (186, true)],
  [(186, false), (210, true)],
  [(28, false), (186, false), (187, true)],
  [(187, false), (211, true)],
  [(29, false), (187, false), (188, true)],
  [(188, false), (212, true)],
  [(30, false), (188, false), (189, true)],
  [(189, false), (213, true)],
  [(31, false), (189, false), (190, true)],
  [(190, false), (214, true)],
  [(32, false), (190, false), (191, true)],
  [(191, false), (215, true)],
  [(33, false), (191, false), (192, true)],
  [(192, false), (216, true)],
  [(36, false), (192, false), (193, true)],
  [(193, false), (217, true)],
  [(37, false), (193, false), (194, true)],
  [(194, false), (218, true)],
  [(38, false), (194, false), (195, true)],
  [(195, false), (219, true)],
  [(39, false), (195, false), (196, true)],
  [(196, false), (220, true)],
  [(41, false), (196, false), (197, true)],
  [(197, false), (221, true)],
  [(42, false), (197, false), (198, true)],
  [(198, false), (222, true)],
  [(43, false), (198, false)],
  [(16, false), (199, true)],
  [(199, false), (223, true)],
  [(17, false), (199, false), (200, true)],
  [(200, false), (224, true)],
  [(18, false), (200, false), (201, true)],
  [(201, false), (225, true)]]

def part5 : Array Clause := #[
  [(20, false), (201, false), (202, true)],
  [(202, false), (226, true)],
  [(21, false), (202, false), (203, true)],
  [(203, false), (227, true)],
  [(22, false), (203, false), (204, true)],
  [(204, false), (228, true)],
  [(23, false), (204, false), (205, true)],
  [(205, false), (229, true)],
  [(24, false), (205, false), (206, true)],
  [(206, false), (230, true)],
  [(25, false), (206, false), (207, true)],
  [(207, false), (231, true)],
  [(26, false), (207, false), (208, true)],
  [(208, false), (232, true)],
  [(27, false), (208, false), (209, true)],
  [(209, false), (233, true)],
  [(28, false), (209, false), (210, true)],
  [(210, false), (234, true)],
  [(29, false), (210, false), (211, true)],
  [(211, false), (235, true)],
  [(30, false), (211, false), (212, true)],
  [(212, false), (236, true)],
  [(31, false), (212, false), (213, true)],
  [(213, false), (237, true)],
  [(32, false), (213, false), (214, true)],
  [(214, false), (238, true)],
  [(33, false), (214, false), (215, true)],
  [(215, false), (239, true)],
  [(36, false), (215, false), (216, true)],
  [(216, false), (240, true)],
  [(37, false), (216, false), (217, true)],
  [(217, false), (241, true)],
  [(38, false), (217, false), (218, true)],
  [(218, false), (242, true)],
  [(39, false), (218, false), (219, true)],
  [(219, false), (243, true)],
  [(41, false), (219, false), (220, true)],
  [(220, false), (244, true)],
  [(42, false), (220, false), (221, true)],
  [(221, false), (245, true)],
  [(43, false), (221, false), (222, true)],
  [(222, false), (246, true)],
  [(44, false), (222, false)],
  [(17, false), (223, true)],
  [(223, false), (247, true)],
  [(18, false), (223, false), (224, true)],
  [(224, false), (248, true)],
  [(20, false), (224, false), (225, true)],
  [(225, false), (249, true)],
  [(21, false), (225, false), (226, true)],
  [(226, false), (250, true)],
  [(22, false), (226, false), (227, true)],
  [(227, false), (251, true)],
  [(23, false), (227, false), (228, true)],
  [(228, false), (252, true)],
  [(24, false), (228, false), (229, true)],
  [(229, false), (253, true)],
  [(25, false), (229, false), (230, true)],
  [(230, false), (254, true)],
  [(26, false), (230, false), (231, true)],
  [(231, false), (255, true)],
  [(27, false), (231, false), (232, true)],
  [(232, false), (256, true)],
  [(28, false), (232, false), (233, true)]]

def part6 : Array Clause := #[
  [(233, false), (257, true)],
  [(29, false), (233, false), (234, true)],
  [(234, false), (258, true)],
  [(30, false), (234, false), (235, true)],
  [(235, false), (259, true)],
  [(31, false), (235, false), (236, true)],
  [(236, false), (260, true)],
  [(32, false), (236, false), (237, true)],
  [(237, false), (261, true)],
  [(33, false), (237, false), (238, true)],
  [(238, false), (262, true)],
  [(36, false), (238, false), (239, true)],
  [(239, false), (263, true)],
  [(37, false), (239, false), (240, true)],
  [(240, false), (264, true)],
  [(38, false), (240, false), (241, true)],
  [(241, false), (265, true)],
  [(39, false), (241, false), (242, true)],
  [(242, false), (266, true)],
  [(41, false), (242, false), (243, true)],
  [(243, false), (267, true)],
  [(42, false), (243, false), (244, true)],
  [(244, false), (268, true)],
  [(43, false), (244, false), (245, true)],
  [(245, false), (269, true)],
  [(44, false), (245, false), (246, true)],
  [(246, false), (270, true)],
  [(45, false), (246, false)],
  [(18, false), (247, true)],
  [(247, false), (271, true)],
  [(20, false), (247, false), (248, true)],
  [(248, false), (272, true)],
  [(21, false), (248, false), (249, true)],
  [(249, false), (273, true)],
  [(22, false), (249, false), (250, true)],
  [(250, false), (274, true)],
  [(23, false), (250, false), (251, true)],
  [(251, false), (275, true)],
  [(24, false), (251, false), (252, true)],
  [(252, false), (276, true)],
  [(25, false), (252, false), (253, true)],
  [(253, false), (277, true)],
  [(26, false), (253, false), (254, true)],
  [(254, false), (278, true)],
  [(27, false), (254, false), (255, true)],
  [(255, false), (279, true)],
  [(28, false), (255, false), (256, true)],
  [(256, false), (280, true)],
  [(29, false), (256, false), (257, true)],
  [(257, false), (281, true)],
  [(30, false), (257, false), (258, true)],
  [(258, false), (282, true)],
  [(31, false), (258, false), (259, true)],
  [(259, false), (283, true)],
  [(32, false), (259, false), (260, true)],
  [(260, false), (284, true)],
  [(33, false), (260, false), (261, true)],
  [(261, false), (285, true)],
  [(36, false), (261, false), (262, true)],
  [(262, false), (286, true)],
  [(37, false), (262, false), (263, true)],
  [(263, false), (287, true)],
  [(38, false), (263, false), (264, true)],
  [(264, false), (288, true)]]

def part7 : Array Clause := #[
  [(39, false), (264, false), (265, true)],
  [(265, false), (289, true)],
  [(41, false), (265, false), (266, true)],
  [(266, false), (290, true)],
  [(42, false), (266, false), (267, true)],
  [(267, false), (291, true)],
  [(43, false), (267, false), (268, true)],
  [(268, false), (292, true)],
  [(44, false), (268, false), (269, true)],
  [(269, false), (293, true)],
  [(45, false), (269, false), (270, true)],
  [(270, false), (294, true)],
  [(46, false), (270, false)],
  [(20, false), (271, true)],
  [(271, false), (295, true)],
  [(21, false), (271, false), (272, true)],
  [(272, false), (296, true)],
  [(22, false), (272, false), (273, true)],
  [(273, false), (297, true)],
  [(23, false), (273, false), (274, true)],
  [(274, false), (298, true)],
  [(24, false), (274, false), (275, true)],
  [(275, false), (299, true)],
  [(25, false), (275, false), (276, true)],
  [(276, false), (300, true)],
  [(26, false), (276, false), (277, true)],
  [(277, false), (301, true)],
  [(27, false), (277, false), (278, true)],
  [(278, false), (302, true)],
  [(28, false), (278, false), (279, true)],
  [(279, false), (303, true)],
  [(29, false), (279, false), (280, true)],
  [(280, false), (304, true)],
  [(30, false), (280, false), (281, true)],
  [(281, false), (305, true)],
  [(31, false), (281, false), (282, true)],
  [(282, false), (306, true)],
  [(32, false), (282, false), (283, true)],
  [(283, false), (307, true)],
  [(33, false), (283, false), (284, true)],
  [(284, false), (308, true)],
  [(36, false), (284, false), (285, true)],
  [(285, false), (309, true)],
  [(37, false), (285, false), (286, true)],
  [(286, false), (310, true)],
  [(38, false), (286, false), (287, true)],
  [(287, false), (311, true)],
  [(39, false), (287, false), (288, true)],
  [(288, false), (312, true)],
  [(41, false), (288, false), (289, true)],
  [(289, false), (313, true)],
  [(42, false), (289, false), (290, true)],
  [(290, false), (314, true)],
  [(43, false), (290, false), (291, true)],
  [(291, false), (315, true)],
  [(44, false), (291, false), (292, true)],
  [(292, false), (316, true)],
  [(45, false), (292, false), (293, true)],
  [(293, false), (317, true)],
  [(46, false), (293, false), (294, true)],
  [(294, false), (318, true)],
  [(47, false), (294, false)],
  [(21, false), (295, true)],
  [(22, false), (295, false), (296, true)]]

def part8 : Array Clause := #[
  [(23, false), (296, false), (297, true)],
  [(24, false), (297, false), (298, true)],
  [(25, false), (298, false), (299, true)],
  [(26, false), (299, false), (300, true)],
  [(27, false), (300, false), (301, true)],
  [(28, false), (301, false), (302, true)],
  [(29, false), (302, false), (303, true)],
  [(30, false), (303, false), (304, true)],
  [(31, false), (304, false), (305, true)],
  [(32, false), (305, false), (306, true)],
  [(33, false), (306, false), (307, true)],
  [(36, false), (307, false), (308, true)],
  [(37, false), (308, false), (309, true)],
  [(38, false), (309, false), (310, true)],
  [(39, false), (310, false), (311, true)],
  [(41, false), (311, false), (312, true)],
  [(42, false), (312, false), (313, true)],
  [(43, false), (313, false), (314, true)],
  [(44, false), (314, false), (315, true)],
  [(45, false), (315, false), (316, true)],
  [(46, false), (316, false), (317, true)],
  [(47, false), (317, false), (318, true)],
  [(48, false), (318, false)],
  [(10, true), (319, true)],
  [(319, false), (320, true)],
  [(11, true), (319, false), (321, true)],
  [(321, false), (322, true)],
  [(12, true), (321, false), (323, true)],
  [(323, false), (324, true)],
  [(13, true), (323, false), (325, true)],
  [(325, false), (326, true)],
  [(14, true), (325, false), (327, true)],
  [(327, false), (328, true)],
  [(15, true), (327, false), (329, true)],
  [(329, false), (330, true)],
  [(16, true), (329, false)],
  [(11, true), (320, true)],
  [(320, false), (331, true)],
  [(12, true), (320, false), (322, true)],
  [(322, false), (332, true)],
  [(13, true), (322, false), (324, true)],
  [(324, false), (333, true)],
  [(14, true), (324, false), (326, true)],
  [(326, false), (334, true)],
  [(15, true), (326, false), (328, true)],
  [(328, false), (335, true)],
  [(16, true), (328, false), (330, true)],
  [(330, false), (336, true)],
  [(17, true), (330, false)],
  [(12, true), (331, true)],
  [(13, true), (331, false), (332, true)],
  [(14, true), (332, false), (333, true)],
  [(15, true), (333, false), (334, true)],
  [(16, true), (334, false), (335, true)],
  [(17, true), (335, false), (336, true)],
  [(18, true), (336, false)],
  [(10, true), (337, true)],
  [(337, false), (338, true)],
  [(20, true), (337, false), (339, true)],
  [(339, false), (340, true)],
  [(21, true), (339, false), (341, true)],
  [(341, false), (342, true)],
  [(22, true), (341, false), (343, true)],
  [(343, false), (344, true)]]

def part9 : Array Clause := #[
  [(23, true), (343, false), (345, true)],
  [(345, false), (346, true)],
  [(24, true), (345, false)],
  [(20, true), (338, true)],
  [(338, false), (347, true)],
  [(21, true), (338, false), (340, true)],
  [(340, false), (348, true)],
  [(22, true), (340, false), (342, true)],
  [(342, false), (349, true)],
  [(23, true), (342, false), (344, true)],
  [(344, false), (350, true)],
  [(24, true), (344, false), (346, true)],
  [(346, false), (351, true)],
  [(25, true), (346, false)],
  [(21, true), (347, true)],
  [(22, true), (347, false), (348, true)],
  [(23, true), (348, false), (349, true)],
  [(24, true), (349, false), (350, true)],
  [(25, true), (350, false), (351, true)],
  [(26, true), (351, false)],
  [(11, true), (352, true)],
  [(352, false), (353, true)],
  [(27, true), (352, false), (354, true)],
  [(354, false), (355, true)],
  [(28, true), (354, false), (356, true)],
  [(356, false), (357, true)],
  [(29, true), (356, false), (358, true)],
  [(358, false), (359, true)],
  [(30, true), (358, false)],
  [(27, true), (353, true)],
  [(353, false), (360, true)],
  [(28, true), (353, false), (355, true)],
  [(355, false), (361, true)],
  [(29, true), (355, false), (357, true)],
  [(357, false), (362, true)],
  [(30, true), (357, false), (359, true)],
  [(359, false), (363, true)],
  [(31, true), (359, false)],
  [(28, true), (360, true)],
  [(360, false), (364, true)],
  [(29, true), (360, false), (361, true)],
  [(361, false), (365, true)],
  [(30, true), (361, false), (362, true)],
  [(362, false), (366, true)],
  [(31, true), (362, false), (363, true)],
  [(363, false), (367, true)],
  [(32, true), (363, false)],
  [(29, true), (364, true)],
  [(30, true), (364, false), (365, true)],
  [(31, true), (365, false), (366, true)],
  [(32, true), (366, false), (367, true)],
  [(33, true), (367, false)],
  [(12, true), (368, true)],
  [(368, false), (369, true)],
  [(20, true), (368, false), (370, true)],
  [(370, false), (371, true)],
  [(27, true), (370, false), (372, true)],
  [(372, false), (373, true)],
  [(36, true), (372, false), (374, true)],
  [(374, false), (375, true)],
  [(37, true), (374, false)],
  [(20, true), (369, true)],
  [(369, false), (376, true)],
  [(27, true), (369, false), (371, true)]]

def part10 : Array Clause := #[
  [(371, false), (377, true)],
  [(36, true), (371, false), (373, true)],
  [(373, false), (378, true)],
  [(37, true), (373, false), (375, true)],
  [(375, false), (379, true)],
  [(38, true), (375, false)],
  [(27, true), (376, true)],
  [(36, true), (376, false), (377, true)],
  [(37, true), (377, false), (378, true)],
  [(38, true), (378, false), (379, true)],
  [(39, true), (379, false)],
  [(13, true), (380, true)],
  [(380, false), (381, true)],
  [(21, true), (380, false), (382, true)],
  [(382, false), (383, true)],
  [(28, true), (382, false), (384, true)],
  [(384, false), (385, true)],
  [(41, true), (384, false)],
  [(21, true), (381, true)],
  [(381, false), (386, true)],
  [(28, true), (381, false), (383, true)],
  [(383, false), (387, true)],
  [(41, true), (383, false), (385, true)],
  [(385, false), (388, true)],
  [(42, true), (385, false)],
  [(28, true), (386, true)],
  [(386, false), (389, true)],
  [(41, true), (386, false), (387, true)],
  [(387, false), (390, true)],
  [(42, true), (387, false), (388, true)],
  [(388, false), (391, true)],
  [(43, true), (388, false)],
  [(41, true), (389, true)],
  [(42, true), (389, false), (390, true)],
  [(43, true), (390, false), (391, true)],
  [(44, true), (391, false)],
  [(14, true), (392, true)],
  [(392, false), (393, true)],
  [(22, true), (392, false), (394, true)],
  [(394, false), (395, true)],
  [(29, true), (394, false), (396, true)],
  [(396, false), (397, true)],
  [(45, true), (396, false)],
  [(22, true), (393, true)],
  [(393, false), (398, true)],
  [(29, true), (393, false), (395, true)],
  [(395, false), (399, true)],
  [(45, true), (395, false), (397, true)],
  [(397, false), (400, true)],
  [(46, true), (397, false)],
  [(29, true), (398, true)],
  [(398, false), (401, true)],
  [(45, true), (398, false), (399, true)],
  [(399, false), (402, true)],
  [(46, true), (399, false), (400, true)],
  [(400, false), (403, true)],
  [(47, true), (400, false)],
  [(45, true), (401, true)],
  [(46, true), (401, false), (402, true)],
  [(47, true), (402, false), (403, true)],
  [(48, true), (403, false)],
  [(15, true), (404, true)],
  [(404, false), (405, true)],
  [(23, true), (404, false), (406, true)]]

def part11 : Array Clause := #[
  [(406, false), (407, true)],
  [(30, true), (406, false), (408, true)],
  [(408, false), (409, true)],
  [(36, true), (408, false)],
  [(23, true), (405, true)],
  [(405, false), (410, true)],
  [(30, true), (405, false), (407, true)],
  [(407, false), (411, true)],
  [(36, true), (407, false), (409, true)],
  [(409, false), (412, true)],
  [(41, true), (409, false)],
  [(30, true), (410, true)],
  [(36, true), (410, false), (411, true)],
  [(41, true), (411, false), (412, true)],
  [(45, true), (412, false)],
  [(16, true), (413, true)],
  [(413, false), (414, true)],
  [(24, true), (413, false), (415, true)],
  [(415, false), (416, true)],
  [(31, true), (415, false)],
  [(24, true), (414, true)],
  [(414, false), (417, true)],
  [(31, true), (414, false), (416, true)],
  [(416, false), (418, true)],
  [(37, true), (416, false)],
  [(31, true), (417, true)],
  [(417, false), (419, true)],
  [(37, true), (417, false), (418, true)],
  [(418, false), (420, true)],
  [(42, true), (418, false)],
  [(37, true), (419, true)],
  [(42, true), (419, false), (420, true)],
  [(46, true), (420, false)],
  [(17, true), (421, true)],
  [(421, false), (422, true)],
  [(25, true), (421, false), (423, true)],
  [(423, false), (424, true)],
  [(32, true), (423, false)],
  [(25, true), (422, true)],
  [(422, false), (425, true)],
  [(32, true), (422, false), (424, true)],
  [(424, false), (426, true)],
  [(38, true), (424, false)],
  [(32, true), (425, true)],
  [(425, false), (427, true)],
  [(38, true), (425, false), (426, true)],
  [(426, false), (428, true)],
  [(43, true), (426, false)],
  [(38, true), (427, true)],
  [(43, true), (427, false), (428, true)],
  [(47, true), (428, false)],
  [(18, true), (429, true)],
  [(429, false), (430, true)],
  [(26, true), (429, false), (431, true)],
  [(431, false), (432, true)],
  [(33, true), (431, false)],
  [(26, true), (430, true)],
  [(430, false), (433, true)],
  [(33, true), (430, false), (432, true)],
  [(432, false), (434, true)],
  [(39, true), (432, false)],
  [(33, true), (433, true)],
  [(433, false), (435, true)],
  [(39, true), (433, false), (434, true)]]

def part12 : Array Clause := #[
  [(434, false), (436, true)],
  [(44, true), (434, false)],
  [(39, true), (435, true)],
  [(44, true), (435, false), (436, true)],
  [(48, true), (436, false)],
  [(10, false), (12, false), (20, false)],
  [(10, false), (15, false), (23, false)],
  [(12, false), (15, false), (36, false)],
  [(20, false), (23, false), (36, false)],
  [(10, false), (12, false), (15, false), (20, false), (23, false), (36, false)],
  [(10, false), (12, false), (16, false), (20, false), (24, false), (37, false)],
  [(10, false), (12, false), (17, false), (20, false), (25, false), (38, false)],
  [(10, false), (12, false), (18, false), (20, false), (26, false), (39, false)],
  [(10, false), (13, false), (15, false), (21, false), (23, false), (41, false)],
  [(10, false), (13, false), (16, false), (21, false), (24, false), (42, false)],
  [(10, false), (13, false), (17, false), (21, false), (25, false), (43, false)],
  [(10, false), (13, false), (18, false), (21, false), (26, false), (44, false)],
  [(10, false), (14, false), (15, false), (22, false), (23, false), (45, false)],
  [(10, false), (14, false), (16, false), (22, false), (24, false), (46, false)],
  [(10, false), (14, false), (17, false), (22, false), (25, false), (47, false)],
  [(10, false), (14, false), (18, false), (22, false), (26, false), (48, false)],
  [(11, false), (12, false), (15, false), (27, false), (30, false), (36, false)],
  [(11, false), (12, false), (16, false), (27, false), (31, false), (37, false)],
  [(11, false), (12, false), (17, false), (27, false), (32, false), (38, false)],
  [(11, false), (12, false), (18, false), (27, false), (33, false), (39, false)],
  [(11, false), (13, false), (15, false), (28, false), (30, false), (41, false)],
  [(11, false), (13, false), (16, false), (28, false), (31, false), (42, false)],
  [(11, false), (13, false), (17, false), (28, false), (32, false), (43, false)],
  [(11, false), (13, false), (18, false), (28, false), (33, false), (44, false)],
  [(11, false), (14, false), (15, false), (29, false), (30, false), (45, false)],
  [(11, false), (14, false), (16, false), (29, false), (31, false), (46, false)],
  [(11, false), (14, false), (17, false), (29, false), (32, false), (47, false)],
  [(11, false), (14, false), (18, false), (29, false), (33, false), (48, false)],
  [(13, true), (14, false)],
  [(13, true), (14, true), (437, true)],
  [(13, false), (14, false), (437, true)],
  [(437, false), (21, true), (22, false)],
  [(437, false), (21, true), (22, true), (438, true)],
  [(437, false), (21, false), (22, false), (438, true)],
  [(438, false), (28, true), (29, false)],
  [(438, false), (28, true), (29, true), (439, true)],
  [(438, false), (28, false), (29, false), (439, true)],
  [(439, false), (41, true), (45, false)],
  [(439, false), (41, true), (45, true), (440, true)],
  [(439, false), (41, false), (45, false), (440, true)],
  [(440, false), (42, true), (46, false)],
  [(440, false), (42, true), (46, true), (441, true)],
  [(440, false), (42, false), (46, false), (441, true)],
  [(441, false), (43, true), (47, false)],
  [(441, false), (43, true), (47, true), (442, true)],
  [(441, false), (43, false), (47, false), (442, true)],
  [(442, false), (44, true), (48, false)],
  [(442, false), (44, true), (48, true), (443, true)],
  [(442, false), (44, false), (48, false), (443, true)],
  [(16, true), (17, false)],
  [(16, true), (17, true), (444, true)],
  [(16, false), (17, false), (444, true)],
  [(444, false), (24, true), (25, false)],
  [(444, false), (24, true), (25, true), (445, true)],
  [(444, false), (24, false), (25, false), (445, true)],
  [(445, false), (31, true), (32, false)],
  [(445, false), (31, true), (32, true), (446, true)],
  [(445, false), (31, false), (32, false), (446, true)],
  [(446, false), (37, true), (38, false)]]

def part13 : Array Clause := #[
  [(446, false), (37, true), (38, true), (447, true)],
  [(446, false), (37, false), (38, false), (447, true)],
  [(447, false), (42, true), (43, false)],
  [(447, false), (42, true), (43, true), (448, true)],
  [(447, false), (42, false), (43, false), (448, true)],
  [(448, false), (46, true), (47, false)],
  [(448, false), (46, true), (47, true), (449, true)],
  [(448, false), (46, false), (47, false), (449, true)],
  [(16, true), (18, false)],
  [(16, true), (18, true), (450, true)],
  [(16, false), (18, false), (450, true)],
  [(450, false), (24, true), (26, false)],
  [(450, false), (24, true), (26, true), (451, true)],
  [(450, false), (24, false), (26, false), (451, true)],
  [(451, false), (31, true), (33, false)],
  [(451, false), (31, true), (33, true), (452, true)],
  [(451, false), (31, false), (33, false), (452, true)],
  [(452, false), (37, true), (39, false)],
  [(452, false), (37, true), (39, true), (453, true)],
  [(452, false), (37, false), (39, false), (453, true)],
  [(453, false), (42, true), (44, false)],
  [(453, false), (42, true), (44, true), (454, true)],
  [(453, false), (42, false), (44, false), (454, true)],
  [(454, false), (46, true), (48, false)],
  [(454, false), (46, true), (48, true), (455, true)],
  [(454, false), (46, false), (48, false), (455, true)],
  [(17, true), (18, false)],
  [(17, true), (18, true), (456, true)],
  [(17, false), (18, false), (456, true)],
  [(456, false), (25, true), (26, false)],
  [(456, false), (25, true), (26, true), (457, true)],
  [(456, false), (25, false), (26, false), (457, true)],
  [(457, false), (32, true), (33, false)],
  [(457, false), (32, true), (33, true), (458, true)],
  [(457, false), (32, false), (33, false), (458, true)],
  [(458, false), (38, true), (39, false)],
  [(458, false), (38, true), (39, true), (459, true)],
  [(458, false), (38, false), (39, false), (459, true)],
  [(459, false), (43, true), (44, false)],
  [(459, false), (43, true), (44, true), (460, true)],
  [(459, false), (43, false), (44, false), (460, true)],
  [(460, false), (47, true), (48, false)],
  [(460, false), (47, true), (48, true), (461, true)],
  [(460, false), (47, false), (48, false), (461, true)],
  [(10, true), (11, true)],
  [(10, true)],
  [(12, true), (13, true), (14, true)],
  [(12, true), (14, true)],
  [(12, true), (13, true)],
  [(12, true)],
  [(15, true), (16, true), (17, true), (18, true)],
  [(15, true), (17, true), (18, true)],
  [(15, true), (16, true), (18, true)],
  [(15, true), (18, true)],
  [(15, true), (16, true), (17, true)],
  [(15, true), (17, true)],
  [(15, true), (16, true)],
  [(15, true)],
  [(20, true), (21, true), (22, true)],
  [(20, true), (21, true), (22, true), (27, true), (28, true), (29, true)],
  [(20, true), (22, true), (28, true)],
  [(20, true), (22, true), (27, true), (29, true)],
  [(20, true), (21, true), (29, true)],
  [(20, true), (21, true), (27, true), (28, true)]]

def part14 : Array Clause := #[
  [(20, true), (28, true), (29, true)],
  [(20, true), (27, true)],
  [(23, true), (24, true), (25, true), (26, true)],
  [(23, true), (24, true), (25, true), (26, true), (30, true), (31, true), (32, true), (33, true)],
  [(23, true), (25, true), (26, true), (31, true)],
  [(23, true), (25, true), (26, true), (30, true), (32, true), (33, true)],
  [(23, true), (24, true), (26, true), (32, true)],
  [(23, true), (24, true), (26, true), (30, true), (31, true), (33, true)],
  [(23, true), (26, true), (31, true), (32, true)],
  [(23, true), (26, true), (30, true), (33, true)],
  [(23, true), (24, true), (25, true), (33, true)],
  [(23, true), (24, true), (25, true), (30, true), (31, true), (32, true)],
  [(23, true), (25, true), (31, true), (33, true)],
  [(23, true), (25, true), (30, true), (32, true)],
  [(23, true), (24, true), (32, true), (33, true)],
  [(23, true), (24, true), (30, true), (31, true)],
  [(23, true), (31, true), (32, true), (33, true)],
  [(23, true), (30, true)],
  [(36, true), (37, true), (38, true), (39, true)],
  [(36, true), (37, true), (38, true), (39, true), (41, true), (42, true), (43, true), (44, true)],
  [(36, true), (37, true), (38, true), (39, true), (45, true), (46, true), (47, true), (48, true)],
  [(36, true), (37, true), (38, true), (39, true), (41, true), (42, true), (43, true), (44, true), (45, true), (46, true), (47, true), (48, true)],
  [(36, true), (38, true), (39, true), (42, true), (46, true)],
  [(36, true), (38, true), (39, true), (41, true), (43, true), (44, true), (46, true)],
  [(36, true), (38, true), (39, true), (42, true), (45, true), (47, true), (48, true)],
  [(36, true), (38, true), (39, true), (41, true), (43, true), (44, true), (45, true), (47, true), (48, true)],
  [(36, true), (37, true), (39, true), (43, true), (47, true)],
  [(36, true), (37, true), (39, true), (41, true), (42, true), (44, true), (47, true)],
  [(36, true), (37, true), (39, true), (43, true), (45, true), (46, true), (48, true)],
  [(36, true), (37, true), (39, true), (41, true), (42, true), (44, true), (45, true), (46, true), (48, true)],
  [(36, true), (39, true), (42, true), (43, true), (46, true), (47, true)],
  [(36, true), (39, true), (41, true), (44, true), (46, true), (47, true)],
  [(36, true), (39, true), (42, true), (43, true), (45, true), (48, true)],
  [(36, true), (39, true), (41, true), (44, true), (45, true), (48, true)],
  [(36, true), (37, true), (38, true), (44, true), (48, true)],
  [(36, true), (37, true), (38, true), (41, true), (42, true), (43, true), (48, true)],
  [(36, true), (37, true), (38, true), (44, true), (45, true), (46, true), (47, true)],
  [(36, true), (37, true), (38, true), (41, true), (42, true), (43, true), (45, true), (46, true), (47, true)],
  [(36, true), (38, true), (42, true), (44, true), (46, true), (48, true)],
  [(36, true), (38, true), (41, true), (43, true), (46, true), (48, true)],
  [(36, true), (38, true), (42, true), (44, true), (45, true), (47, true)],
  [(36, true), (38, true), (41, true), (43, true), (45, true), (47, true)],
  [(36, true), (37, true), (43, true), (44, true), (47, true), (48, true)],
  [(36, true), (37, true), (41, true), (42, true), (47, true), (48, true)],
  [(36, true), (37, true), (43, true), (44, true), (45, true), (46, true)],
  [(36, true), (37, true), (41, true), (42, true), (45, true), (46, true)],
  [(36, true), (42, true), (43, true), (44, true), (46, true), (47, true), (48, true)],
  [(36, true), (41, true), (46, true), (47, true), (48, true)],
  [(36, true), (42, true), (43, true), (44, true), (45, true)],
  [(36, true), (41, true), (45, true)],
  [(22, true), (29, true), (36, true), (41, true)],
  [(18, true), (22, true), (29, true), (36, true), (41, true)],
  [(14, true), (36, true), (41, true)],
  [(16, true), (17, true), (18, true), (22, true), (29, true), (36, true), (41, true)],
  [(16, true), (17, true), (22, true), (29, true), (36, true), (41, true)],
  [(16, true), (17, true), (18, true), (36, true), (41, true)],
  [(16, true), (17, true), (18, true), (29, true), (36, true), (41, true)],
  [(16, true), (17, true), (26, true), (29, true), (36, true), (41, true)],
  [(16, true), (17, true), (18, true), (22, true), (36, true), (41, true)],
  [(16, true), (17, true), (18, true), (23, true), (29, true)],
  [(16, true), (17, true), (23, true), (26, true), (29, true)],
  [(16, true), (17, true), (18, true), (23, true)],
  [(16, true), (17, true), (23, true), (26, true)],
  [(11, true), (14, true), (29, true), (36, true), (41, true)]]

def part15 : Array Clause := #[
  [(11, true), (14, true), (26, true), (29, true), (36, true), (41, true)],
  [(11, true), (22, true), (36, true), (41, true)],
  [(11, true), (14, true), (23, true), (29, true)],
  [(11, true), (14, true), (23, true), (26, true), (29, true)],
  [(11, true), (23, true)],
  [(11, true), (23, true), (26, true)],
  [(16, true), (22, true), (29, true), (36, true), (41, true)],
  [(16, true), (18, true), (22, true), (29, true), (36, true), (41, true)],
  [(17, true), (18, true), (22, true), (29, true), (36, true), (41, true)],
  [(17, true), (22, true), (29, true), (36, true), (41, true)],
  [(16, true), (25, true), (26, true), (29, true), (36, true), (41, true)],
  [(16, true), (18, true), (25, true), (29, true), (36, true), (41, true)],
  [(16, true), (23, true), (25, true), (26, true), (29, true)],
  [(16, true), (18, true), (23, true), (25, true), (29, true)],
  [(16, true), (23, true), (25, true), (26, true)],
  [(16, true), (18, true), (23, true), (25, true)],
  [(11, true), (14, true), (25, true), (26, true), (29, true), (36, true), (41, true)],
  [(11, true), (14, true), (25, true), (29, true), (36, true), (41, true)],
  [(11, true), (14, true), (23, true), (25, true), (26, true), (29, true)],
  [(11, true), (14, true), (23, true), (25, true), (29, true)],
  [(11, true), (23, true), (25, true), (26, true)],
  [(11, true), (23, true), (25, true)],
  [(13, true), (22, true), (29, true), (36, true), (37, true)],
  [(13, true), (14, true), (36, true), (37, true)],
  [(17, true), (18, true), (22, true), (29, true), (36, true), (37, true)],
  [(17, true), (18, true), (36, true), (37, true)],
  [(13, true), (25, true), (26, true), (29, true), (36, true), (37, true)],
  [(13, true), (23, true), (25, true), (26, true), (29, true), (37, true)],
  [(13, true), (14, true), (25, true), (26, true), (36, true), (37, true)],
  [(13, true), (14, true), (23, true), (25, true), (26, true), (37, true)],
  [(11, true), (14, true), (25, true), (26, true), (29, true), (36, true), (37, true)],
  [(11, true), (14, true), (23, true), (25, true), (26, true), (29, true), (37, true)],
  [(11, true), (25, true), (26, true), (36, true), (37, true)],
  [(11, true), (23, true), (25, true), (26, true), (37, true)],
  [(13, true), (22, true), (29, true), (36, true)],
  [(13, true), (14, true), (36, true)],
  [(16, true), (17, true), (18, true), (22, true), (29, true), (36, true)],
  [(16, true), (17, true), (18, true), (36, true)],
  [(16, true), (17, true), (18, true), (20, true), (23, true), (29, true), (36, true)],
  [(16, true), (17, true), (18, true), (20, true), (23, true), (36, true)],
  [(16, true), (17, true), (18, true), (20, true), (29, true), (41, true)],
  [(16, true), (17, true), (18, true), (20, true), (22, true), (41, true)],
  [(13, true), (20, true), (23, true), (29, true), (36, true)],
  [(13, true), (14, true), (20, true), (23, true), (36, true)],
  [(13, true), (20, true), (29, true)],
  [(13, true), (20, true), (22, true)],
  [(13, true), (14, true), (20, true)],
  [(11, true), (14, true), (20, true), (23, true), (29, true), (36, true)],
  [(11, true), (20, true), (23, true), (36, true)],
  [(11, true), (14, true), (20, true), (29, true), (41, true)],
  [(11, true), (20, true), (22, true), (41, true)],
  [(13, true), (20, true), (23, true), (29, true), (36, true)],
  [(13, true), (14, true), (20, true), (23, true), (36, true)],
  [(11, true), (14, true), (20, true), (23, true), (29, true), (36, true)],
  [(11, true), (20, true), (23, true), (36, true)],
  [(11, true), (14, true), (20, true), (29, true)],
  [(11, true), (20, true), (22, true)],
  [(11, true), (20, true)],
  [(16, true), (17, true), (18, true), (20, true), (23, true), (29, true), (36, true)],
  [(16, true), (17, true), (18, true), (20, true), (23, true), (36, true)],
  [(14, true), (20, true), (21, true), (31, true), (32, true)],
  [(14, true), (20, true), (23, true), (31, true), (32, true), (36, true), (44, true)],
  [(14, true), (20, true), (23, true), (31, true), (32, true), (36, true), (44, true)],
  [(14, true), (20, true), (21, true), (31, true)]]

def part16 : Array Clause := #[
  [(18, true), (20, true), (21, true), (31, true), (32, true), (45, true)],
  [(18, true), (20, true), (23, true), (31, true), (32, true), (36, true)],
  [(18, true), (20, true), (23, true), (31, true), (32, true), (36, true)],
  [(14, true), (20, true), (23, true), (28, true), (36, true)],
  [(14, true), (20, true), (21, true)],
  [(14, true), (20, true), (23, true), (28, true), (36, true)],
  [(14, true), (20, true), (28, true)],
  [(14, true), (20, true), (21, true), (32, true)],
  [(14, true), (21, true), (28, true), (36, true)],
  [(18, true), (21, true), (28, true), (36, true), (45, true)],
  [(21, true), (28, true), (36, true), (45, true)],
  [(18, true), (21, true), (31, true), (32, true), (36, true), (45, true)],
  [(18, true), (23, true), (31, true), (32, true)],
  [(17, true), (18, true), (24, true), (31, true), (36, true), (41, true)],
  [(17, true), (24, true), (31, true), (36, true), (41, true), (48, true)],
  [(18, true), (24, true), (31, true), (36, true), (41, true), (47, true)],
  [(24, true), (31, true), (36, true), (41, true), (47, true), (48, true)],
  [(17, true), (18, true), (24, true), (31, true), (36, true)],
  [(17, true), (18, true), (20, true), (23, true), (31, true), (36, true)],
  [(17, true), (18, true), (20, true), (23, true), (31, true), (36, true)],
  [(17, true), (18, true), (23, true), (24, true)],
  [(17, true), (18, true), (23, true), (31, true)],
  [(17, true), (18, true), (23, true), (24, true), (29, true)],
  [(17, true), (18, true), (24, true), (29, true), (36, true), (41, true)]]

def formula : CNF Nat := ⟨part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15 ++ part16⟩

private theorem holds_cons (a : Nat → Bool) {c : Clause} {cs : List Clause}
    (h : c.eval a = true) (hs : ∀ d ∈ cs, d.eval a = true) :
    ∀ d ∈ c :: cs, d.eval a = true := List.forall_mem_cons.mpr ⟨h, hs⟩

private theorem holds_nil (a : Nat → Bool) :
    ∀ d ∈ ([] : List Clause), d.eval a = true := by simp

def hints0 : List Clause := [
    [(12, true)],
    [(10, true)],
    [(10, false), (12, false), (20, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check0 : rup [(20, false)] hints0 = true := by rfl

def hints1 : List Clause := [
    [(15, true)],
    [(10, true)],
    [(10, false), (15, false), (23, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check1 : rup [(23, false)] hints1 = true := by rfl

def hints2 : List Clause := [
    [(15, true)],
    [(12, true)],
    [(12, false), (15, false), (36, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check2 : rup [(36, false)] hints2 = true := by rfl

def hints3 : List Clause := [
    [(20, false)],
    [(20, true), (21, true), (22, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check3 : rup [(21, true), (22, true)] hints3 = true := by rfl

def hints4 : List Clause := [
    [(20, false)],
    [(20, true), (28, true), (29, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check4 : rup [(28, true), (29, true)] hints4 = true := by rfl

def hints5 : List Clause := [
    [(20, false)],
    [(20, true), (27, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check5 : rup [(27, true)] hints5 = true := by rfl

def hints6 : List Clause := [
    [(23, false)],
    [(23, true), (26, true), (31, true), (32, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check6 : rup [(26, true), (31, true), (32, true)] hints6 = true := by rfl

def hints7 : List Clause := [
    [(23, false)],
    [(23, true), (31, true), (32, true), (33, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check7 : rup [(31, true), (32, true), (33, true)] hints7 = true := by rfl

def hints8 : List Clause := [
    [(23, false)],
    [(23, true), (30, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check8 : rup [(30, true)] hints8 = true := by rfl

def hints9 : List Clause := [
    [(36, false)],
    [(22, true), (29, true), (36, true), (41, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check9 : rup [(22, true), (29, true), (41, true)] hints9 = true := by rfl

def hints10 : List Clause := [
    [(36, false)],
    [(14, true), (36, true), (41, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check10 : rup [(14, true), (41, true)] hints10 = true := by rfl

def hints11 : List Clause := [
    [(23, false)],
    [(16, true), (17, true), (18, true), (23, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check11 : rup [(16, true), (17, true), (18, true)] hints11 = true := by rfl

def hints12 : List Clause := [
    [(23, false)],
    [(11, true), (23, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check12 : rup [(11, true)] hints12 = true := by rfl

def hints13 : List Clause := [
    [(36, false)],
    [(13, true), (14, true), (36, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check13 : rup [(13, true), (14, true)] hints13 = true := by rfl

def hints14 : List Clause := [
    [(20, false)],
    [(23, false)],
    [(36, false)],
    [(18, true), (20, true), (23, true), (31, true), (32, true), (36, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check14 : rup [(18, true), (31, true), (32, true)] hints14 = true := by rfl

def hints15 : List Clause := [
    [(20, false)],
    [(14, true), (20, true), (28, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check15 : rup [(14, true), (28, true)] hints15 = true := by rfl

def hints16 : List Clause := [
    [(20, false)],
    [(23, false)],
    [(36, false)],
    [(17, true), (18, true), (20, true), (23, true), (31, true), (36, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check16 : rup [(17, true), (18, true), (31, true)] hints16 = true := by rfl

def hints17 : List Clause := [
    [(16, true), (17, false)],
    [(16, true), (18, false)],
    [(16, true), (17, true), (18, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check17 : rup [(16, true)] hints17 = true := by rfl

def hints18 : List Clause := [
    [(444, false), (24, true), (25, false)],
    [(444, false), (24, false), (25, false), (445, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check18 : rup [(25, false), (444, false), (445, true)] hints18 = true := by rfl

def hints19 : List Clause := [
    [(30, true)],
    [(11, true)],
    [(15, true)],
    [(14, true), (41, true)],
    [(13, true), (14, true)],
    [(11, false), (13, false), (15, false), (28, false), (30, false), (41, false)],
    [(14, true), (28, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check19 : rup [(14, true)] hints19 = true := by rfl

def hints20 : List Clause := [
    [(14, true)],
    [(13, true), (14, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check20 : rup [(13, true)] hints20 = true := by rfl

def hints21 : List Clause := [
    [(13, true)],
    [(14, true)],
    [(13, false), (14, false), (437, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check21 : rup [(437, true)] hints21 = true := by rfl

def hints22 : List Clause := [
    [(450, false), (24, false), (26, false), (451, true)],
    [(450, false), (24, true), (26, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check22 : rup [(451, true), (26, false), (450, false)] hints22 = true := by rfl

def hints23 : List Clause := [
    [(16, true)],
    [(31, true), (32, true), (33, true)],
    [(26, true), (31, true), (32, true)],
    [(18, true), (31, true), (32, true)],
    [(451, false), (31, true), (33, false)],
    [(16, false), (18, false), (450, true)],
    [(451, true), (26, false), (450, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check23 : rup [(32, true), (31, true)] hints23 = true := by rfl

def hints24 : List Clause := [
    [(437, true)],
    [(437, false), (21, true), (22, false)],
    [(21, true), (22, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check24 : rup [(21, true)] hints24 = true := by rfl

def hints25 : List Clause := [
    [(12, true)],
    [(27, true)],
    [(21, true)],
    [(14, true)],
    [(16, true)],
    [(10, true)],
    [(13, true)],
    [(30, true)],
    [(11, true)],
    [(15, true)],
    [(11, false), (12, false), (16, false), (27, false), (31, false), (37, false)],
    [(37, true), (419, true)],
    [(10, false), (13, false), (16, false), (21, false), (24, false), (42, false)],
    [(42, true), (419, false), (420, true)],
    [(46, true), (420, false)],
    [(11, false), (14, false), (16, false), (29, false), (31, false), (46, false)],
    [(10, false), (14, false), (16, false), (22, false), (24, false), (46, false)],
    [(28, true), (29, true)],
    [(22, true), (29, true), (41, true)],
    [(11, false), (13, false), (15, false), (28, false), (30, false), (41, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check25 : rup [(24, false), (31, false)] hints25 = true := by rfl

def hints26 : List Clause := [
    [(27, true)],
    [(12, true)],
    [(13, true)],
    [(16, true)],
    [(14, true)],
    [(11, true)],
    [(11, false), (12, false), (16, false), (27, false), (31, false), (37, false)],
    [(24, false), (31, false)],
    [(24, true), (414, true)],
    [(414, false), (417, true)],
    [(37, true), (417, false), (418, true)],
    [(418, false), (420, true)],
    [(42, true), (418, false)],
    [(46, true), (420, false)],
    [(11, false), (13, false), (16, false), (28, false), (31, false), (42, false)],
    [(11, false), (14, false), (16, false), (29, false), (31, false), (46, false)],
    [(28, true), (29, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check26 : rup [(31, false)] hints26 = true := by rfl

def hints27 : List Clause := [
    [(31, false)],
    [(32, true), (31, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check27 : rup [(32, true)] hints27 = true := by rfl

def hints28 : List Clause := [
    [(32, true)],
    [(31, false)],
    [(445, false), (31, true), (32, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check28 : rup [(445, false)] hints28 = true := by rfl

def hints29 : List Clause := [
    [(31, false)],
    [(17, true), (18, false)],
    [(17, true), (18, true), (31, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check29 : rup [(17, true)] hints29 = true := by rfl

def hints30 : List Clause := [
    [(17, true)],
    [(16, true)],
    [(16, false), (17, false), (444, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check30 : rup [(444, true)] hints30 = true := by rfl

def hints31 : List Clause := [
    [(17, true)],
    [(12, true)],
    [(27, true)],
    [(11, true)],
    [(32, true)],
    [(11, false), (12, false), (17, false), (27, false), (32, false), (38, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check31 : rup [(38, false)] hints31 = true := by rfl

def hints32 : List Clause := [
    [(444, true)],
    [(445, false)],
    [(25, false), (444, false), (445, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check32 : rup [(25, false)] hints32 = true := by rfl

def hints33 : List Clause := [
    [(25, false)],
    [(25, true), (422, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check33 : rup [(422, true)] hints33 = true := by rfl

def hints34 : List Clause := [
    [(422, true)],
    [(422, false), (425, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check34 : rup [(425, true)] hints34 = true := by rfl

def hints35 : List Clause := [
    [(425, true)],
    [(38, false)],
    [(38, true), (425, false), (426, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check35 : rup [(426, true)] hints35 = true := by rfl

def hints36 : List Clause := [
    [(426, true)],
    [(426, false), (428, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check36 : rup [(428, true)] hints36 = true := by rfl

def hints37 : List Clause := [
    [(426, true)],
    [(43, true), (426, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check37 : rup [(43, true)] hints37 = true := by rfl

def hints38 : List Clause := [
    [(428, true)],
    [(47, true), (428, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check38 : rup [(47, true)] hints38 = true := by rfl

def hints39 : List Clause := [
    [(43, true)],
    [(11, true)],
    [(13, true)],
    [(32, true)],
    [(17, true)],
    [(11, false), (13, false), (17, false), (28, false), (32, false), (43, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check39 : rup [(28, false)] hints39 = true := by rfl

def hints40 : List Clause := [
    [(47, true)],
    [(11, true)],
    [(14, true)],
    [(32, true)],
    [(17, true)],
    [(11, false), (14, false), (17, false), (29, false), (32, false), (47, false)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check40 : rup [(29, false)] hints40 = true := by rfl

def hints41 : List Clause := [
    [(28, false)],
    [(29, false)],
    [(28, true), (29, true)]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem check41 : rup [] hints41 = true := by rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem formula_unsat : formula.Unsat := by
  intro a
  cases h : formula.eval a with
  | false => rfl
  | true =>
    exfalso
    have sat : ∀ c ∈ formula.clauses, c.eval a = true := Array.all_eq_true'.mp h
    have partSat11 (c : Clause) (hc : c ∈ part11) : c.eval a = true := by
      apply sat c
      simp [formula, hc]
    have partSat12 (c : Clause) (hc : c ∈ part12) : c.eval a = true := by
      apply sat c
      simp [formula, hc]
    have partSat13 (c : Clause) (hc : c ∈ part13) : c.eval a = true := by
      apply sat c
      simp [formula, hc]
    have partSat14 (c : Clause) (hc : c ∈ part14) : c.eval a = true := by
      apply sat c
      simp [formula, hc]
    have partSat15 (c : Clause) (hc : c ∈ part15) : c.eval a = true := by
      apply sat c
      simp [formula, hc]
    have partSat16 (c : Clause) (hc : c ∈ part16) : c.eval a = true := by
      apply sat c
      simp [formula, hc]
    have c724 : CNF.Clause.eval a [(24, true), (414, true)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 20) (by decide))
    have c725 : CNF.Clause.eval a [(414, false), (417, true)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 21) (by decide))
    have c731 : CNF.Clause.eval a [(37, true), (417, false), (418, true)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 27) (by decide))
    have c732 : CNF.Clause.eval a [(418, false), (420, true)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 28) (by decide))
    have c733 : CNF.Clause.eval a [(42, true), (418, false)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 29) (by decide))
    have c734 : CNF.Clause.eval a [(37, true), (419, true)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 30) (by decide))
    have c735 : CNF.Clause.eval a [(42, true), (419, false), (420, true)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 31) (by decide))
    have c736 : CNF.Clause.eval a [(46, true), (420, false)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 32) (by decide))
    have c742 : CNF.Clause.eval a [(25, true), (422, true)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 38) (by decide))
    have c743 : CNF.Clause.eval a [(422, false), (425, true)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 39) (by decide))
    have c749 : CNF.Clause.eval a [(38, true), (425, false), (426, true)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 45) (by decide))
    have c750 : CNF.Clause.eval a [(426, false), (428, true)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 46) (by decide))
    have c751 : CNF.Clause.eval a [(43, true), (426, false)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 47) (by decide))
    have c754 : CNF.Clause.eval a [(47, true), (428, false)] = true :=
      partSat11 _ (Array.getElem_mem (xs := part11) (i := 50) (by decide))
    have c773 : CNF.Clause.eval a [(10, false), (12, false), (20, false)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 5) (by decide))
    have c774 : CNF.Clause.eval a [(10, false), (15, false), (23, false)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 6) (by decide))
    have c775 : CNF.Clause.eval a [(12, false), (15, false), (36, false)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 7) (by decide))
    have c782 : CNF.Clause.eval a [(10, false), (13, false), (16, false), (21, false), (24, false), (42, false)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 14) (by decide))
    have c786 : CNF.Clause.eval a [(10, false), (14, false), (16, false), (22, false), (24, false), (46, false)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 18) (by decide))
    have c790 : CNF.Clause.eval a [(11, false), (12, false), (16, false), (27, false), (31, false), (37, false)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 22) (by decide))
    have c791 : CNF.Clause.eval a [(11, false), (12, false), (17, false), (27, false), (32, false), (38, false)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 23) (by decide))
    have c793 : CNF.Clause.eval a [(11, false), (13, false), (15, false), (28, false), (30, false), (41, false)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 25) (by decide))
    have c794 : CNF.Clause.eval a [(11, false), (13, false), (16, false), (28, false), (31, false), (42, false)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 26) (by decide))
    have c795 : CNF.Clause.eval a [(11, false), (13, false), (17, false), (28, false), (32, false), (43, false)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 27) (by decide))
    have c798 : CNF.Clause.eval a [(11, false), (14, false), (16, false), (29, false), (31, false), (46, false)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 30) (by decide))
    have c799 : CNF.Clause.eval a [(11, false), (14, false), (17, false), (29, false), (32, false), (47, false)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 31) (by decide))
    have c801 : CNF.Clause.eval a [(13, true), (14, false)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 33) (by decide))
    have c803 : CNF.Clause.eval a [(13, false), (14, false), (437, true)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 35) (by decide))
    have c804 : CNF.Clause.eval a [(437, false), (21, true), (22, false)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 36) (by decide))
    have c822 : CNF.Clause.eval a [(16, true), (17, false)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 54) (by decide))
    have c824 : CNF.Clause.eval a [(16, false), (17, false), (444, true)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 56) (by decide))
    have c825 : CNF.Clause.eval a [(444, false), (24, true), (25, false)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 57) (by decide))
    have c827 : CNF.Clause.eval a [(444, false), (24, false), (25, false), (445, true)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 59) (by decide))
    have c828 : CNF.Clause.eval a [(445, false), (31, true), (32, false)] = true :=
      partSat12 _ (Array.getElem_mem (xs := part12) (i := 60) (by decide))
    have c840 : CNF.Clause.eval a [(16, true), (18, false)] = true :=
      partSat13 _ (Array.getElem_mem (xs := part13) (i := 8) (by decide))
    have c842 : CNF.Clause.eval a [(16, false), (18, false), (450, true)] = true :=
      partSat13 _ (Array.getElem_mem (xs := part13) (i := 10) (by decide))
    have c843 : CNF.Clause.eval a [(450, false), (24, true), (26, false)] = true :=
      partSat13 _ (Array.getElem_mem (xs := part13) (i := 11) (by decide))
    have c845 : CNF.Clause.eval a [(450, false), (24, false), (26, false), (451, true)] = true :=
      partSat13 _ (Array.getElem_mem (xs := part13) (i := 13) (by decide))
    have c846 : CNF.Clause.eval a [(451, false), (31, true), (33, false)] = true :=
      partSat13 _ (Array.getElem_mem (xs := part13) (i := 14) (by decide))
    have c858 : CNF.Clause.eval a [(17, true), (18, false)] = true :=
      partSat13 _ (Array.getElem_mem (xs := part13) (i := 26) (by decide))
    have c877 : CNF.Clause.eval a [(10, true)] = true :=
      partSat13 _ (Array.getElem_mem (xs := part13) (i := 45) (by decide))
    have c881 : CNF.Clause.eval a [(12, true)] = true :=
      partSat13 _ (Array.getElem_mem (xs := part13) (i := 49) (by decide))
    have c889 : CNF.Clause.eval a [(15, true)] = true :=
      partSat13 _ (Array.getElem_mem (xs := part13) (i := 57) (by decide))
    have c890 : CNF.Clause.eval a [(20, true), (21, true), (22, true)] = true :=
      partSat13 _ (Array.getElem_mem (xs := part13) (i := 58) (by decide))
    have c896 : CNF.Clause.eval a [(20, true), (28, true), (29, true)] = true :=
      partSat14 _ (Array.getElem_mem (xs := part14) (i := 0) (by decide))
    have c897 : CNF.Clause.eval a [(20, true), (27, true)] = true :=
      partSat14 _ (Array.getElem_mem (xs := part14) (i := 1) (by decide))
    have c904 : CNF.Clause.eval a [(23, true), (26, true), (31, true), (32, true)] = true :=
      partSat14 _ (Array.getElem_mem (xs := part14) (i := 8) (by decide))
    have c912 : CNF.Clause.eval a [(23, true), (31, true), (32, true), (33, true)] = true :=
      partSat14 _ (Array.getElem_mem (xs := part14) (i := 16) (by decide))
    have c913 : CNF.Clause.eval a [(23, true), (30, true)] = true :=
      partSat14 _ (Array.getElem_mem (xs := part14) (i := 17) (by decide))
    have c946 : CNF.Clause.eval a [(22, true), (29, true), (36, true), (41, true)] = true :=
      partSat14 _ (Array.getElem_mem (xs := part14) (i := 50) (by decide))
    have c948 : CNF.Clause.eval a [(14, true), (36, true), (41, true)] = true :=
      partSat14 _ (Array.getElem_mem (xs := part14) (i := 52) (by decide))
    have c957 : CNF.Clause.eval a [(16, true), (17, true), (18, true), (23, true)] = true :=
      partSat14 _ (Array.getElem_mem (xs := part14) (i := 61) (by decide))
    have c964 : CNF.Clause.eval a [(11, true), (23, true)] = true :=
      partSat15 _ (Array.getElem_mem (xs := part15) (i := 4) (by decide))
    have c995 : CNF.Clause.eval a [(13, true), (14, true), (36, true)] = true :=
      partSat15 _ (Array.getElem_mem (xs := part15) (i := 35) (by decide))
    have c1025 : CNF.Clause.eval a [(18, true), (20, true), (23, true), (31, true), (32, true), (36, true)] = true :=
      partSat16 _ (Array.getElem_mem (xs := part16) (i := 1) (by decide))
    have c1030 : CNF.Clause.eval a [(14, true), (20, true), (28, true)] = true :=
      partSat16 _ (Array.getElem_mem (xs := part16) (i := 6) (by decide))
    have c1042 : CNF.Clause.eval a [(17, true), (18, true), (20, true), (23, true), (31, true), (36, true)] = true :=
      partSat16 _ (Array.getElem_mem (xs := part16) (i := 18) (by decide))
    have c1048 := rup_sound [(20, false)] hints0 check0 a (holds_cons a c881 (holds_cons a c877 (holds_cons a c773 (holds_nil a))))
    have c1049 := rup_sound [(23, false)] hints1 check1 a (holds_cons a c889 (holds_cons a c877 (holds_cons a c774 (holds_nil a))))
    have c1050 := rup_sound [(36, false)] hints2 check2 a (holds_cons a c889 (holds_cons a c881 (holds_cons a c775 (holds_nil a))))
    have c1051 := rup_sound [(21, true), (22, true)] hints3 check3 a (holds_cons a c1048 (holds_cons a c890 (holds_nil a)))
    have c1052 := rup_sound [(28, true), (29, true)] hints4 check4 a (holds_cons a c1048 (holds_cons a c896 (holds_nil a)))
    have c1053 := rup_sound [(27, true)] hints5 check5 a (holds_cons a c1048 (holds_cons a c897 (holds_nil a)))
    have c1054 := rup_sound [(26, true), (31, true), (32, true)] hints6 check6 a (holds_cons a c1049 (holds_cons a c904 (holds_nil a)))
    have c1055 := rup_sound [(31, true), (32, true), (33, true)] hints7 check7 a (holds_cons a c1049 (holds_cons a c912 (holds_nil a)))
    have c1056 := rup_sound [(30, true)] hints8 check8 a (holds_cons a c1049 (holds_cons a c913 (holds_nil a)))
    have c1057 := rup_sound [(22, true), (29, true), (41, true)] hints9 check9 a (holds_cons a c1050 (holds_cons a c946 (holds_nil a)))
    have c1058 := rup_sound [(14, true), (41, true)] hints10 check10 a (holds_cons a c1050 (holds_cons a c948 (holds_nil a)))
    have c1059 := rup_sound [(16, true), (17, true), (18, true)] hints11 check11 a (holds_cons a c1049 (holds_cons a c957 (holds_nil a)))
    have c1060 := rup_sound [(11, true)] hints12 check12 a (holds_cons a c1049 (holds_cons a c964 (holds_nil a)))
    have c1061 := rup_sound [(13, true), (14, true)] hints13 check13 a (holds_cons a c1050 (holds_cons a c995 (holds_nil a)))
    have c1062 := rup_sound [(18, true), (31, true), (32, true)] hints14 check14 a (holds_cons a c1048 (holds_cons a c1049 (holds_cons a c1050 (holds_cons a c1025 (holds_nil a)))))
    have c1063 := rup_sound [(14, true), (28, true)] hints15 check15 a (holds_cons a c1048 (holds_cons a c1030 (holds_nil a)))
    have c1064 := rup_sound [(17, true), (18, true), (31, true)] hints16 check16 a (holds_cons a c1048 (holds_cons a c1049 (holds_cons a c1050 (holds_cons a c1042 (holds_nil a)))))
    have c1065 := rup_sound [(16, true)] hints17 check17 a (holds_cons a c822 (holds_cons a c840 (holds_cons a c1059 (holds_nil a))))
    have c1066 := rup_sound [(25, false), (444, false), (445, true)] hints18 check18 a (holds_cons a c825 (holds_cons a c827 (holds_nil a)))
    have c1067 := rup_sound [(14, true)] hints19 check19 a (holds_cons a c1056 (holds_cons a c1060 (holds_cons a c889 (holds_cons a c1058 (holds_cons a c1061 (holds_cons a c793 (holds_cons a c1063 (holds_nil a))))))))
    have c1068 := rup_sound [(13, true)] hints20 check20 a (holds_cons a c1067 (holds_cons a c801 (holds_nil a)))
    have c1069 := rup_sound [(437, true)] hints21 check21 a (holds_cons a c1068 (holds_cons a c1067 (holds_cons a c803 (holds_nil a))))
    have c1070 := rup_sound [(451, true), (26, false), (450, false)] hints22 check22 a (holds_cons a c845 (holds_cons a c843 (holds_nil a)))
    have c1071 := rup_sound [(32, true), (31, true)] hints23 check23 a (holds_cons a c1065 (holds_cons a c1055 (holds_cons a c1054 (holds_cons a c1062 (holds_cons a c846 (holds_cons a c842 (holds_cons a c1070 (holds_nil a))))))))
    have c1072 := rup_sound [(21, true)] hints24 check24 a (holds_cons a c1069 (holds_cons a c804 (holds_cons a c1051 (holds_nil a))))
    have c1073 := rup_sound [(24, false), (31, false)] hints25 check25 a (holds_cons a c881 (holds_cons a c1053 (holds_cons a c1072 (holds_cons a c1067 (holds_cons a c1065 (holds_cons a c877 (holds_cons a c1068 (holds_cons a c1056 (holds_cons a c1060 (holds_cons a c889 (holds_cons a c790 (holds_cons a c734 (holds_cons a c782 (holds_cons a c735 (holds_cons a c736 (holds_cons a c798 (holds_cons a c786 (holds_cons a c1052 (holds_cons a c1057 (holds_cons a c793 (holds_nil a)))))))))))))))))))))
    have c1074 := rup_sound [(31, false)] hints26 check26 a (holds_cons a c1053 (holds_cons a c881 (holds_cons a c1068 (holds_cons a c1065 (holds_cons a c1067 (holds_cons a c1060 (holds_cons a c790 (holds_cons a c1073 (holds_cons a c724 (holds_cons a c725 (holds_cons a c731 (holds_cons a c732 (holds_cons a c733 (holds_cons a c736 (holds_cons a c794 (holds_cons a c798 (holds_cons a c1052 (holds_nil a))))))))))))))))))
    have c1075 := rup_sound [(32, true)] hints27 check27 a (holds_cons a c1074 (holds_cons a c1071 (holds_nil a)))
    have c1076 := rup_sound [(445, false)] hints28 check28 a (holds_cons a c1075 (holds_cons a c1074 (holds_cons a c828 (holds_nil a))))
    have c1077 := rup_sound [(17, true)] hints29 check29 a (holds_cons a c1074 (holds_cons a c858 (holds_cons a c1064 (holds_nil a))))
    have c1078 := rup_sound [(444, true)] hints30 check30 a (holds_cons a c1077 (holds_cons a c1065 (holds_cons a c824 (holds_nil a))))
    have c1079 := rup_sound [(38, false)] hints31 check31 a (holds_cons a c1077 (holds_cons a c881 (holds_cons a c1053 (holds_cons a c1060 (holds_cons a c1075 (holds_cons a c791 (holds_nil a)))))))
    have c1080 := rup_sound [(25, false)] hints32 check32 a (holds_cons a c1078 (holds_cons a c1076 (holds_cons a c1066 (holds_nil a))))
    have c1081 := rup_sound [(422, true)] hints33 check33 a (holds_cons a c1080 (holds_cons a c742 (holds_nil a)))
    have c1082 := rup_sound [(425, true)] hints34 check34 a (holds_cons a c1081 (holds_cons a c743 (holds_nil a)))
    have c1083 := rup_sound [(426, true)] hints35 check35 a (holds_cons a c1082 (holds_cons a c1079 (holds_cons a c749 (holds_nil a))))
    have c1084 := rup_sound [(428, true)] hints36 check36 a (holds_cons a c1083 (holds_cons a c750 (holds_nil a)))
    have c1085 := rup_sound [(43, true)] hints37 check37 a (holds_cons a c1083 (holds_cons a c751 (holds_nil a)))
    have c1086 := rup_sound [(47, true)] hints38 check38 a (holds_cons a c1084 (holds_cons a c754 (holds_nil a)))
    have c1087 := rup_sound [(28, false)] hints39 check39 a (holds_cons a c1085 (holds_cons a c1060 (holds_cons a c1068 (holds_cons a c1075 (holds_cons a c1077 (holds_cons a c795 (holds_nil a)))))))
    have c1088 := rup_sound [(29, false)] hints40 check40 a (holds_cons a c1086 (holds_cons a c1060 (holds_cons a c1067 (holds_cons a c1075 (holds_cons a c1077 (holds_cons a c799 (holds_nil a)))))))
    have c1089 := rup_sound [] hints41 check41 a (holds_cons a c1087 (holds_cons a c1088 (holds_cons a c1052 (holds_nil a))))
    exact Bool.false_ne_true c1089

end W868.FortyTwo

#print axioms W868.FortyTwo.formula_unsat
