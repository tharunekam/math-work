import NoTwoIncidenceCNF
import LocalRup

/-! A kernel-checkable normalized Q4 incidence certificate. Each learned
clause reduces only its own stated reasons. Earlier proof terms are opaque.
The original DIMACS clauses are related once to the geometric encoding. -/
namespace MathFleet.W58.NoTwoIncidenceQ4
open Std.Sat
open NoTwoIncidenceCNF LocalRup

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def c8 : Cl := [(32, false), (0, false)]
private def c9 : Cl := [(32, false), (8, false)]
private def c10 : Cl := [(32, false), (9, false)]
private def c11 : Cl := [(32, false), (1, false)]
private def c13 : Cl := [(2, false), (10, false), (11, true), (3, true)]
private def c14 : Cl := [(2, false), (10, true), (11, false), (3, true)]
private def c15 : Cl := [(2, true), (10, false), (11, false), (3, true)]
private def c16 : Cl := [(2, false), (10, true), (11, true), (3, false)]
private def c17 : Cl := [(2, true), (10, false), (11, true), (3, false)]
private def c18 : Cl := [(2, true), (10, true), (11, false), (3, false)]
private def c19 : Cl := [(2, false), (10, false), (11, false), (3, false)]
private def c24 : Cl := [(33, true), (2, true), (10, true), (11, true), (3, true)]
private def c25 : Cl := [(4, false), (12, false), (13, true), (5, true)]
private def c26 : Cl := [(4, false), (12, true), (13, false), (5, true)]
private def c27 : Cl := [(4, true), (12, false), (13, false), (5, true)]
private def c28 : Cl := [(4, false), (12, true), (13, true), (5, false)]
private def c29 : Cl := [(4, true), (12, false), (13, true), (5, false)]
private def c30 : Cl := [(4, true), (12, true), (13, false), (5, false)]
private def c31 : Cl := [(4, false), (12, false), (13, false), (5, false)]
private def c36 : Cl := [(34, true), (4, true), (12, true), (13, true), (5, true)]
private def c54 : Cl := [(0, true), (16, true), (17, false), (2, false)]
private def c60 : Cl := [(36, true), (0, true), (16, true), (17, true), (2, true)]
private def c63 : Cl := [(1, true), (18, false), (19, false), (3, true)]
private def c65 : Cl := [(1, true), (18, false), (19, true), (3, false)]
private def c66 : Cl := [(1, true), (18, true), (19, false), (3, false)]
private def c72 : Cl := [(37, true), (1, true), (18, true), (19, true), (3, true)]
private def c74 : Cl := [(4, false), (20, true), (21, false), (6, true)]
private def c76 : Cl := [(4, false), (20, true), (21, true), (6, false)]
private def c78 : Cl := [(4, true), (20, true), (21, false), (6, false)]
private def c84 : Cl := [(38, true), (4, true), (20, true), (21, true), (6, true)]
private def c102 : Cl := [(0, true), (24, true), (25, false), (4, false)]
private def c108 : Cl := [(40, true), (0, true), (24, true), (25, true), (4, true)]
private def c111 : Cl := [(1, true), (26, false), (27, false), (5, true)]
private def c113 : Cl := [(1, true), (26, false), (27, true), (5, false)]
private def c114 : Cl := [(1, true), (26, true), (27, false), (5, false)]
private def c120 : Cl := [(41, true), (1, true), (26, true), (27, true), (5, true)]
private def c122 : Cl := [(2, false), (28, true), (29, false), (6, true)]
private def c124 : Cl := [(2, false), (28, true), (29, true), (6, false)]
private def c126 : Cl := [(2, true), (28, true), (29, false), (6, false)]
private def c132 : Cl := [(42, true), (2, true), (28, true), (29, true), (6, true)]
private def c150 : Cl := [(8, true), (16, true), (18, false), (10, false)]
private def c156 : Cl := [(44, true), (8, true), (16, true), (18, true), (10, true)]
private def c159 : Cl := [(9, true), (17, false), (19, false), (11, true)]
private def c161 : Cl := [(9, true), (17, false), (19, true), (11, false)]
private def c162 : Cl := [(9, true), (17, true), (19, false), (11, false)]
private def c168 : Cl := [(45, true), (9, true), (17, true), (19, true), (11, true)]
private def c170 : Cl := [(12, false), (20, true), (22, false), (14, true)]
private def c172 : Cl := [(12, false), (20, true), (22, true), (14, false)]
private def c174 : Cl := [(12, true), (20, true), (22, false), (14, false)]
private def c180 : Cl := [(46, true), (12, true), (20, true), (22, true), (14, true)]
private def c198 : Cl := [(8, true), (24, true), (26, false), (12, false)]
private def c204 : Cl := [(48, true), (8, true), (24, true), (26, true), (12, true)]
private def c207 : Cl := [(9, true), (25, false), (27, false), (13, true)]
private def c209 : Cl := [(9, true), (25, false), (27, true), (13, false)]
private def c210 : Cl := [(9, true), (25, true), (27, false), (13, false)]
private def c216 : Cl := [(49, true), (9, true), (25, true), (27, true), (13, true)]
private def c218 : Cl := [(10, false), (28, true), (30, false), (14, true)]
private def c220 : Cl := [(10, false), (28, true), (30, true), (14, false)]
private def c222 : Cl := [(10, true), (28, true), (30, false), (14, false)]
private def c228 : Cl := [(50, true), (10, true), (28, true), (30, true), (14, true)]
private def c248 : Cl := [(52, false), (16, false)]
private def c249 : Cl := [(52, false), (24, false)]
private def c250 : Cl := [(52, false), (28, false)]
private def c251 : Cl := [(52, false), (20, false)]
private def c253 : Cl := [(17, false), (25, false), (29, true), (21, true)]
private def c254 : Cl := [(17, false), (25, true), (29, false), (21, true)]
private def c255 : Cl := [(17, true), (25, false), (29, false), (21, true)]
private def c256 : Cl := [(17, false), (25, true), (29, true), (21, false)]
private def c257 : Cl := [(17, true), (25, false), (29, true), (21, false)]
private def c258 : Cl := [(17, true), (25, true), (29, false), (21, false)]
private def c259 : Cl := [(17, false), (25, false), (29, false), (21, false)]
private def c264 : Cl := [(53, true), (17, true), (25, true), (29, true), (21, true)]
private def c266 : Cl := [(18, false), (26, true), (30, false), (22, true)]
private def c267 : Cl := [(18, true), (26, false), (30, false), (22, true)]
private def c268 : Cl := [(18, false), (26, true), (30, true), (22, false)]
private def c269 : Cl := [(18, true), (26, false), (30, true), (22, false)]
private def c292 : Cl := [(32, false), (36, false), (52, false)]
private def c295 : Cl := [(32, false), (40, false), (52, false)]
private def c297 : Cl := [(32, false), (44, false), (52, false)]
private def c298 : Cl := [(32, false), (48, false), (52, false)]
private def c317 : Cl := [(32, false), (45, false), (53, false)]
private def c318 : Cl := [(32, false), (49, false), (53, false)]
private def c329 : Cl := [(32, false), (37, false), (41, false)]
private def c351 : Cl := [(32, false), (37, false), (49, false)]
private def c353 : Cl := [(32, false), (41, false), (45, false)]
private def c375 : Cl := [(33, false), (42, false), (52, false)]
private def c452 : Cl := [(34, false), (38, false), (52, false)]
private def c457 : Cl := [(34, false), (46, false), (52, false)]
private def c544 : Cl := [(38, false), (50, false), (52, false)]
private def c546 : Cl := [(42, false), (46, false), (52, false)]
private def c609 : Cl := [(32, true)]
private def c610 : Cl := [(52, true)]
private def c611 : Cl := [(11, false), (17, false), (18, false)]
private def c612 : Cl := [(11, true), (17, false), (18, false), (21, false), (25, false)]
private def c613 : Cl := [(17, false), (18, false), (21, false), (25, false)]
private def c614 : Cl := [(11, false), (17, false), (18, true)]
private def c615 : Cl := [(13, false), (25, false), (26, false)]
private def c616 : Cl := [(18, true), (22, false), (26, false)]
private def c617 : Cl := [(13, true), (18, true), (22, true), (25, false), (26, false)]
private def c618 : Cl := [(18, true), (26, false), (13, true), (25, false)]
private def c619 : Cl := [(25, false), (26, false), (18, true)]
private def c620 : Cl := [(13, false), (25, false), (26, true)]
private def c621 : Cl := [(11, true), (13, true), (17, false), (18, true), (25, false), (26, true)]
private def c622 : Cl := [(25, false), (26, true), (11, true), (17, false), (18, true)]
private def c623 : Cl := [(25, false), (18, true), (11, true), (17, false)]
private def c624 : Cl := [(17, false), (18, true), (25, false)]
private def c625 : Cl := [(17, false), (21, false), (25, false)]
private def c626 : Cl := [(17, false), (21, true), (25, false), (26, false)]
private def c627 : Cl := [(17, false), (22, false), (25, false), (26, true)]
private def c628 : Cl := [(17, false), (21, true), (22, true), (25, false), (26, true)]
private def c629 : Cl := [(17, false), (25, false), (26, true), (21, true)]
private def c630 : Cl := [(17, false), (21, true), (25, false)]
private def c631 : Cl := [(17, false), (25, false)]
private def c632 : Cl := [(17, false), (21, false), (25, true)]
private def c633 : Cl := [(17, false), (18, false), (21, true), (25, true)]
private def c634 : Cl := [(17, false), (18, true), (21, true), (25, true), (26, false)]
private def c635 : Cl := [(13, false), (17, false), (18, true), (25, true), (26, true)]
private def c636 : Cl := [(13, true), (17, false), (18, true), (25, true), (26, true)]
private def c637 : Cl := [(17, false), (18, true), (25, true), (26, true)]
private def c638 : Cl := [(17, false), (18, true), (21, true), (25, true)]
private def c639 : Cl := [(17, false), (21, true), (25, true)]
private def c640 : Cl := [(17, false), (25, true)]
private def c641 : Cl := [(17, false)]
private def c642 : Cl := [(17, true), (21, false), (25, false)]
private def c643 : Cl := [(11, false), (17, true), (18, false)]
private def c644 : Cl := [(17, true), (21, true), (25, false), (26, false)]
private def c645 : Cl := [(11, true), (17, true), (18, false), (25, false), (26, true)]
private def c646 : Cl := [(17, true), (21, true), (25, false), (11, true), (18, false)]
private def c647 : Cl := [(17, true), (18, false), (21, true), (25, false)]
private def c648 : Cl := [(11, false), (17, true), (18, true), (25, false)]
private def c649 : Cl := [(11, true), (17, true), (18, true), (25, false)]
private def c650 : Cl := [(17, true), (18, true), (25, false)]
private def c651 : Cl := [(17, true), (21, true), (25, false)]
private def c652 : Cl := [(17, true), (25, false)]
private def c653 : Cl := [(17, true), (21, false), (25, true)]
private def c654 : Cl := [(17, true), (18, false), (21, true), (25, true)]
private def c655 : Cl := [(13, false), (25, true), (26, false)]
private def c656 : Cl := [(13, true), (17, true), (21, true), (25, true), (26, false)]
private def c657 : Cl := [(25, true), (26, false), (17, true), (21, true)]
private def c658 : Cl := [(11, false), (13, false), (17, true), (18, true), (25, true), (26, true)]
private def c659 : Cl := [(13, true), (17, true), (21, true), (25, true), (26, true)]
private def c660 : Cl := [(11, false), (17, true), (18, true), (25, true), (26, true), (21, true)]
private def c661 : Cl := [(25, true), (17, true), (21, true), (11, false), (18, true)]
private def c662 : Cl := [(11, true), (17, true), (18, true), (21, true), (25, true)]
private def c663 : Cl := [(25, true), (17, true), (21, true), (18, true)]
private def c664 : Cl := [(17, true), (21, true), (25, true)]
private def c665 : Cl := [(17, true), (25, true)]
private def c666 : Cl := [(17, true)]
private def c667 : Cl := []

private def base : Array Cl := #[
  [(0, false), (8, false), (9, true), (1, true)], [(0, false), (8, true), (9, false), (1, true)], [(0, true), (8, false), (9, false), (1, true)], [(0, false), (8, true), (9, true), (1, false)], [(0, true), (8, false), (9, true), (1, false)], [(0, true), (8, true), (9, false), (1, false)], [(0, false), (8, false), (9, false), (1, false)], c8,
  c9, c10, c11, [(32, true), (0, true), (8, true), (9, true), (1, true)], c13, c14, c15, c16,
  c17, c18, c19, [(33, false), (2, false)], [(33, false), (10, false)], [(33, false), (11, false)], [(33, false), (3, false)], c24,
  c25, c26, c27, c28, c29, c30, c31, [(34, false), (4, false)],
  [(34, false), (12, false)], [(34, false), (13, false)], [(34, false), (5, false)], c36, [(6, false), (14, false), (15, true), (7, true)], [(6, false), (14, true), (15, false), (7, true)], [(6, true), (14, false), (15, false), (7, true)], [(6, false), (14, true), (15, true), (7, false)],
  [(6, true), (14, false), (15, true), (7, false)], [(6, true), (14, true), (15, false), (7, false)], [(6, false), (14, false), (15, false), (7, false)], [(35, false), (6, false)], [(35, false), (14, false)], [(35, false), (15, false)], [(35, false), (7, false)], [(35, true), (6, true), (14, true), (15, true), (7, true)],
  [(0, false), (16, false), (17, true), (2, true)], [(0, false), (16, true), (17, false), (2, true)], [(0, true), (16, false), (17, false), (2, true)], [(0, false), (16, true), (17, true), (2, false)], [(0, true), (16, false), (17, true), (2, false)], c54, [(0, false), (16, false), (17, false), (2, false)], [(36, false), (0, false)],
  [(36, false), (16, false)], [(36, false), (17, false)], [(36, false), (2, false)], c60, [(1, false), (18, false), (19, true), (3, true)], [(1, false), (18, true), (19, false), (3, true)], c63, [(1, false), (18, true), (19, true), (3, false)],
  c65, c66, [(1, false), (18, false), (19, false), (3, false)], [(37, false), (1, false)], [(37, false), (18, false)], [(37, false), (19, false)], [(37, false), (3, false)], c72,
  [(4, false), (20, false), (21, true), (6, true)], c74, [(4, true), (20, false), (21, false), (6, true)], c76, [(4, true), (20, false), (21, true), (6, false)], c78, [(4, false), (20, false), (21, false), (6, false)], [(38, false), (4, false)],
  [(38, false), (20, false)], [(38, false), (21, false)], [(38, false), (6, false)], c84, [(5, false), (22, false), (23, true), (7, true)], [(5, false), (22, true), (23, false), (7, true)], [(5, true), (22, false), (23, false), (7, true)], [(5, false), (22, true), (23, true), (7, false)],
  [(5, true), (22, false), (23, true), (7, false)], [(5, true), (22, true), (23, false), (7, false)], [(5, false), (22, false), (23, false), (7, false)], [(39, false), (5, false)], [(39, false), (22, false)], [(39, false), (23, false)], [(39, false), (7, false)], [(39, true), (5, true), (22, true), (23, true), (7, true)],
  [(0, false), (24, false), (25, true), (4, true)], [(0, false), (24, true), (25, false), (4, true)], [(0, true), (24, false), (25, false), (4, true)], [(0, false), (24, true), (25, true), (4, false)], [(0, true), (24, false), (25, true), (4, false)], c102, [(0, false), (24, false), (25, false), (4, false)], [(40, false), (0, false)],
  [(40, false), (24, false)], [(40, false), (25, false)], [(40, false), (4, false)], c108, [(1, false), (26, false), (27, true), (5, true)], [(1, false), (26, true), (27, false), (5, true)], c111, [(1, false), (26, true), (27, true), (5, false)],
  c113, c114, [(1, false), (26, false), (27, false), (5, false)], [(41, false), (1, false)], [(41, false), (26, false)], [(41, false), (27, false)], [(41, false), (5, false)], c120,
  [(2, false), (28, false), (29, true), (6, true)], c122, [(2, true), (28, false), (29, false), (6, true)], c124, [(2, true), (28, false), (29, true), (6, false)], c126, [(2, false), (28, false), (29, false), (6, false)], [(42, false), (2, false)],
  [(42, false), (28, false)], [(42, false), (29, false)], [(42, false), (6, false)], c132, [(3, false), (30, false), (31, true), (7, true)], [(3, false), (30, true), (31, false), (7, true)], [(3, true), (30, false), (31, false), (7, true)], [(3, false), (30, true), (31, true), (7, false)],
  [(3, true), (30, false), (31, true), (7, false)], [(3, true), (30, true), (31, false), (7, false)], [(3, false), (30, false), (31, false), (7, false)], [(43, false), (3, false)], [(43, false), (30, false)], [(43, false), (31, false)], [(43, false), (7, false)], [(43, true), (3, true), (30, true), (31, true), (7, true)],
  [(8, false), (16, false), (18, true), (10, true)], [(8, false), (16, true), (18, false), (10, true)], [(8, true), (16, false), (18, false), (10, true)], [(8, false), (16, true), (18, true), (10, false)], [(8, true), (16, false), (18, true), (10, false)], c150, [(8, false), (16, false), (18, false), (10, false)], [(44, false), (8, false)],
  [(44, false), (16, false)], [(44, false), (18, false)], [(44, false), (10, false)], c156, [(9, false), (17, false), (19, true), (11, true)], [(9, false), (17, true), (19, false), (11, true)], c159, [(9, false), (17, true), (19, true), (11, false)],
  c161, c162, [(9, false), (17, false), (19, false), (11, false)], [(45, false), (9, false)], [(45, false), (17, false)], [(45, false), (19, false)], [(45, false), (11, false)], c168,
  [(12, false), (20, false), (22, true), (14, true)], c170, [(12, true), (20, false), (22, false), (14, true)], c172, [(12, true), (20, false), (22, true), (14, false)], c174, [(12, false), (20, false), (22, false), (14, false)], [(46, false), (12, false)],
  [(46, false), (20, false)], [(46, false), (22, false)], [(46, false), (14, false)], c180, [(13, false), (21, false), (23, true), (15, true)], [(13, false), (21, true), (23, false), (15, true)], [(13, true), (21, false), (23, false), (15, true)], [(13, false), (21, true), (23, true), (15, false)],
  [(13, true), (21, false), (23, true), (15, false)], [(13, true), (21, true), (23, false), (15, false)], [(13, false), (21, false), (23, false), (15, false)], [(47, false), (13, false)], [(47, false), (21, false)], [(47, false), (23, false)], [(47, false), (15, false)], [(47, true), (13, true), (21, true), (23, true), (15, true)],
  [(8, false), (24, false), (26, true), (12, true)], [(8, false), (24, true), (26, false), (12, true)], [(8, true), (24, false), (26, false), (12, true)], [(8, false), (24, true), (26, true), (12, false)], [(8, true), (24, false), (26, true), (12, false)], c198, [(8, false), (24, false), (26, false), (12, false)], [(48, false), (8, false)],
  [(48, false), (24, false)], [(48, false), (26, false)], [(48, false), (12, false)], c204, [(9, false), (25, false), (27, true), (13, true)], [(9, false), (25, true), (27, false), (13, true)], c207, [(9, false), (25, true), (27, true), (13, false)],
  c209, c210, [(9, false), (25, false), (27, false), (13, false)], [(49, false), (9, false)], [(49, false), (25, false)], [(49, false), (27, false)], [(49, false), (13, false)], c216,
  [(10, false), (28, false), (30, true), (14, true)], c218, [(10, true), (28, false), (30, false), (14, true)], c220, [(10, true), (28, false), (30, true), (14, false)], c222, [(10, false), (28, false), (30, false), (14, false)], [(50, false), (10, false)],
  [(50, false), (28, false)], [(50, false), (30, false)], [(50, false), (14, false)], c228, [(11, false), (29, false), (31, true), (15, true)], [(11, false), (29, true), (31, false), (15, true)], [(11, true), (29, false), (31, false), (15, true)], [(11, false), (29, true), (31, true), (15, false)],
  [(11, true), (29, false), (31, true), (15, false)], [(11, true), (29, true), (31, false), (15, false)], [(11, false), (29, false), (31, false), (15, false)], [(51, false), (11, false)], [(51, false), (29, false)], [(51, false), (31, false)], [(51, false), (15, false)], [(51, true), (11, true), (29, true), (31, true), (15, true)],
  [(16, false), (24, false), (28, true), (20, true)], [(16, false), (24, true), (28, false), (20, true)], [(16, true), (24, false), (28, false), (20, true)], [(16, false), (24, true), (28, true), (20, false)], [(16, true), (24, false), (28, true), (20, false)], [(16, true), (24, true), (28, false), (20, false)], [(16, false), (24, false), (28, false), (20, false)], c248,
  c249, c250, c251, [(52, true), (16, true), (24, true), (28, true), (20, true)], c253, c254, c255, c256,
  c257, c258, c259, [(53, false), (17, false)], [(53, false), (25, false)], [(53, false), (29, false)], [(53, false), (21, false)], c264,
  [(18, false), (26, false), (30, true), (22, true)], c266, c267, c268, c269, [(18, true), (26, true), (30, false), (22, false)], [(18, false), (26, false), (30, false), (22, false)], [(54, false), (18, false)],
  [(54, false), (26, false)], [(54, false), (30, false)], [(54, false), (22, false)], [(54, true), (18, true), (26, true), (30, true), (22, true)], [(19, false), (27, false), (31, true), (23, true)], [(19, false), (27, true), (31, false), (23, true)], [(19, true), (27, false), (31, false), (23, true)], [(19, false), (27, true), (31, true), (23, false)],
  [(19, true), (27, false), (31, true), (23, false)], [(19, true), (27, true), (31, false), (23, false)], [(19, false), (27, false), (31, false), (23, false)], [(55, false), (19, false)], [(55, false), (27, false)], [(55, false), (31, false)], [(55, false), (23, false)], [(55, true), (19, true), (27, true), (31, true), (23, true)],
  [(32, false), (36, false), (40, false)], [(32, false), (36, false), (44, false)], [(32, false), (36, false), (48, false)], c292, [(32, false), (40, false), (44, false)], [(32, false), (40, false), (48, false)], c295, [(32, false), (44, false), (48, false)],
  c297, c298, [(36, false), (40, false), (44, false)], [(36, false), (40, false), (48, false)], [(36, false), (40, false), (52, false)], [(36, false), (44, false), (48, false)], [(36, false), (44, false), (52, false)], [(36, false), (48, false), (52, false)],
  [(40, false), (44, false), (48, false)], [(40, false), (44, false), (52, false)], [(40, false), (48, false), (52, false)], [(44, false), (48, false), (52, false)], [(32, false), (36, false), (40, false)], [(32, false), (36, false), (45, false)], [(32, false), (36, false), (49, false)], [(32, false), (36, false), (53, false)],
  [(32, false), (40, false), (45, false)], [(32, false), (40, false), (49, false)], [(32, false), (40, false), (53, false)], [(32, false), (45, false), (49, false)], c317, c318, [(36, false), (40, false), (45, false)], [(36, false), (40, false), (49, false)],
  [(36, false), (40, false), (53, false)], [(36, false), (45, false), (49, false)], [(36, false), (45, false), (53, false)], [(36, false), (49, false), (53, false)], [(40, false), (45, false), (49, false)], [(40, false), (45, false), (53, false)], [(40, false), (49, false), (53, false)], [(45, false), (49, false), (53, false)],
  c329, [(32, false), (37, false), (44, false)], [(32, false), (37, false), (48, false)], [(32, false), (37, false), (54, false)], [(32, false), (41, false), (44, false)], [(32, false), (41, false), (48, false)], [(32, false), (41, false), (54, false)], [(32, false), (44, false), (48, false)],
  [(32, false), (44, false), (54, false)], [(32, false), (48, false), (54, false)], [(37, false), (41, false), (44, false)], [(37, false), (41, false), (48, false)], [(37, false), (41, false), (54, false)], [(37, false), (44, false), (48, false)], [(37, false), (44, false), (54, false)], [(37, false), (48, false), (54, false)],
  [(41, false), (44, false), (48, false)], [(41, false), (44, false), (54, false)], [(41, false), (48, false), (54, false)], [(44, false), (48, false), (54, false)], [(32, false), (37, false), (41, false)], [(32, false), (37, false), (45, false)], c351, [(32, false), (37, false), (55, false)],
  c353, [(32, false), (41, false), (49, false)], [(32, false), (41, false), (55, false)], [(32, false), (45, false), (49, false)], [(32, false), (45, false), (55, false)], [(32, false), (49, false), (55, false)], [(37, false), (41, false), (45, false)], [(37, false), (41, false), (49, false)],
  [(37, false), (41, false), (55, false)], [(37, false), (45, false), (49, false)], [(37, false), (45, false), (55, false)], [(37, false), (49, false), (55, false)], [(41, false), (45, false), (49, false)], [(41, false), (45, false), (55, false)], [(41, false), (49, false), (55, false)], [(45, false), (49, false), (55, false)],
  [(33, false), (36, false), (42, false)], [(33, false), (36, false), (44, false)], [(33, false), (36, false), (50, false)], [(33, false), (36, false), (52, false)], [(33, false), (42, false), (44, false)], [(33, false), (42, false), (50, false)], c375, [(33, false), (44, false), (50, false)],
  [(33, false), (44, false), (52, false)], [(33, false), (50, false), (52, false)], [(36, false), (42, false), (44, false)], [(36, false), (42, false), (50, false)], [(36, false), (42, false), (52, false)], [(36, false), (44, false), (50, false)], [(36, false), (44, false), (52, false)], [(36, false), (50, false), (52, false)],
  [(42, false), (44, false), (50, false)], [(42, false), (44, false), (52, false)], [(42, false), (50, false), (52, false)], [(44, false), (50, false), (52, false)], [(33, false), (36, false), (42, false)], [(33, false), (36, false), (45, false)], [(33, false), (36, false), (51, false)], [(33, false), (36, false), (53, false)],
  [(33, false), (42, false), (45, false)], [(33, false), (42, false), (51, false)], [(33, false), (42, false), (53, false)], [(33, false), (45, false), (51, false)], [(33, false), (45, false), (53, false)], [(33, false), (51, false), (53, false)], [(36, false), (42, false), (45, false)], [(36, false), (42, false), (51, false)],
  [(36, false), (42, false), (53, false)], [(36, false), (45, false), (51, false)], [(36, false), (45, false), (53, false)], [(36, false), (51, false), (53, false)], [(42, false), (45, false), (51, false)], [(42, false), (45, false), (53, false)], [(42, false), (51, false), (53, false)], [(45, false), (51, false), (53, false)],
  [(33, false), (37, false), (43, false)], [(33, false), (37, false), (44, false)], [(33, false), (37, false), (50, false)], [(33, false), (37, false), (54, false)], [(33, false), (43, false), (44, false)], [(33, false), (43, false), (50, false)], [(33, false), (43, false), (54, false)], [(33, false), (44, false), (50, false)],
  [(33, false), (44, false), (54, false)], [(33, false), (50, false), (54, false)], [(37, false), (43, false), (44, false)], [(37, false), (43, false), (50, false)], [(37, false), (43, false), (54, false)], [(37, false), (44, false), (50, false)], [(37, false), (44, false), (54, false)], [(37, false), (50, false), (54, false)],
  [(43, false), (44, false), (50, false)], [(43, false), (44, false), (54, false)], [(43, false), (50, false), (54, false)], [(44, false), (50, false), (54, false)], [(33, false), (37, false), (43, false)], [(33, false), (37, false), (45, false)], [(33, false), (37, false), (51, false)], [(33, false), (37, false), (55, false)],
  [(33, false), (43, false), (45, false)], [(33, false), (43, false), (51, false)], [(33, false), (43, false), (55, false)], [(33, false), (45, false), (51, false)], [(33, false), (45, false), (55, false)], [(33, false), (51, false), (55, false)], [(37, false), (43, false), (45, false)], [(37, false), (43, false), (51, false)],
  [(37, false), (43, false), (55, false)], [(37, false), (45, false), (51, false)], [(37, false), (45, false), (55, false)], [(37, false), (51, false), (55, false)], [(43, false), (45, false), (51, false)], [(43, false), (45, false), (55, false)], [(43, false), (51, false), (55, false)], [(45, false), (51, false), (55, false)],
  [(34, false), (38, false), (40, false)], [(34, false), (38, false), (46, false)], [(34, false), (38, false), (48, false)], c452, [(34, false), (40, false), (46, false)], [(34, false), (40, false), (48, false)], [(34, false), (40, false), (52, false)], [(34, false), (46, false), (48, false)],
  c457, [(34, false), (48, false), (52, false)], [(38, false), (40, false), (46, false)], [(38, false), (40, false), (48, false)], [(38, false), (40, false), (52, false)], [(38, false), (46, false), (48, false)], [(38, false), (46, false), (52, false)], [(38, false), (48, false), (52, false)],
  [(40, false), (46, false), (48, false)], [(40, false), (46, false), (52, false)], [(40, false), (48, false), (52, false)], [(46, false), (48, false), (52, false)], [(34, false), (38, false), (40, false)], [(34, false), (38, false), (47, false)], [(34, false), (38, false), (49, false)], [(34, false), (38, false), (53, false)],
  [(34, false), (40, false), (47, false)], [(34, false), (40, false), (49, false)], [(34, false), (40, false), (53, false)], [(34, false), (47, false), (49, false)], [(34, false), (47, false), (53, false)], [(34, false), (49, false), (53, false)], [(38, false), (40, false), (47, false)], [(38, false), (40, false), (49, false)],
  [(38, false), (40, false), (53, false)], [(38, false), (47, false), (49, false)], [(38, false), (47, false), (53, false)], [(38, false), (49, false), (53, false)], [(40, false), (47, false), (49, false)], [(40, false), (47, false), (53, false)], [(40, false), (49, false), (53, false)], [(47, false), (49, false), (53, false)],
  [(34, false), (39, false), (41, false)], [(34, false), (39, false), (46, false)], [(34, false), (39, false), (48, false)], [(34, false), (39, false), (54, false)], [(34, false), (41, false), (46, false)], [(34, false), (41, false), (48, false)], [(34, false), (41, false), (54, false)], [(34, false), (46, false), (48, false)],
  [(34, false), (46, false), (54, false)], [(34, false), (48, false), (54, false)], [(39, false), (41, false), (46, false)], [(39, false), (41, false), (48, false)], [(39, false), (41, false), (54, false)], [(39, false), (46, false), (48, false)], [(39, false), (46, false), (54, false)], [(39, false), (48, false), (54, false)],
  [(41, false), (46, false), (48, false)], [(41, false), (46, false), (54, false)], [(41, false), (48, false), (54, false)], [(46, false), (48, false), (54, false)], [(34, false), (39, false), (41, false)], [(34, false), (39, false), (47, false)], [(34, false), (39, false), (49, false)], [(34, false), (39, false), (55, false)],
  [(34, false), (41, false), (47, false)], [(34, false), (41, false), (49, false)], [(34, false), (41, false), (55, false)], [(34, false), (47, false), (49, false)], [(34, false), (47, false), (55, false)], [(34, false), (49, false), (55, false)], [(39, false), (41, false), (47, false)], [(39, false), (41, false), (49, false)],
  [(39, false), (41, false), (55, false)], [(39, false), (47, false), (49, false)], [(39, false), (47, false), (55, false)], [(39, false), (49, false), (55, false)], [(41, false), (47, false), (49, false)], [(41, false), (47, false), (55, false)], [(41, false), (49, false), (55, false)], [(47, false), (49, false), (55, false)],
  [(35, false), (38, false), (42, false)], [(35, false), (38, false), (46, false)], [(35, false), (38, false), (50, false)], [(35, false), (38, false), (52, false)], [(35, false), (42, false), (46, false)], [(35, false), (42, false), (50, false)], [(35, false), (42, false), (52, false)], [(35, false), (46, false), (50, false)],
  [(35, false), (46, false), (52, false)], [(35, false), (50, false), (52, false)], [(38, false), (42, false), (46, false)], [(38, false), (42, false), (50, false)], [(38, false), (42, false), (52, false)], [(38, false), (46, false), (50, false)], [(38, false), (46, false), (52, false)], c544,
  [(42, false), (46, false), (50, false)], c546, [(42, false), (50, false), (52, false)], [(46, false), (50, false), (52, false)], [(35, false), (38, false), (42, false)], [(35, false), (38, false), (47, false)], [(35, false), (38, false), (51, false)], [(35, false), (38, false), (53, false)],
  [(35, false), (42, false), (47, false)], [(35, false), (42, false), (51, false)], [(35, false), (42, false), (53, false)], [(35, false), (47, false), (51, false)], [(35, false), (47, false), (53, false)], [(35, false), (51, false), (53, false)], [(38, false), (42, false), (47, false)], [(38, false), (42, false), (51, false)],
  [(38, false), (42, false), (53, false)], [(38, false), (47, false), (51, false)], [(38, false), (47, false), (53, false)], [(38, false), (51, false), (53, false)], [(42, false), (47, false), (51, false)], [(42, false), (47, false), (53, false)], [(42, false), (51, false), (53, false)], [(47, false), (51, false), (53, false)],
  [(35, false), (39, false), (43, false)], [(35, false), (39, false), (46, false)], [(35, false), (39, false), (50, false)], [(35, false), (39, false), (54, false)], [(35, false), (43, false), (46, false)], [(35, false), (43, false), (50, false)], [(35, false), (43, false), (54, false)], [(35, false), (46, false), (50, false)],
  [(35, false), (46, false), (54, false)], [(35, false), (50, false), (54, false)], [(39, false), (43, false), (46, false)], [(39, false), (43, false), (50, false)], [(39, false), (43, false), (54, false)], [(39, false), (46, false), (50, false)], [(39, false), (46, false), (54, false)], [(39, false), (50, false), (54, false)],
  [(43, false), (46, false), (50, false)], [(43, false), (46, false), (54, false)], [(43, false), (50, false), (54, false)], [(46, false), (50, false), (54, false)], [(35, false), (39, false), (43, false)], [(35, false), (39, false), (47, false)], [(35, false), (39, false), (51, false)], [(35, false), (39, false), (55, false)],
  [(35, false), (43, false), (47, false)], [(35, false), (43, false), (51, false)], [(35, false), (43, false), (55, false)], [(35, false), (47, false), (51, false)], [(35, false), (47, false), (55, false)], [(35, false), (51, false), (55, false)], [(39, false), (43, false), (47, false)], [(39, false), (43, false), (51, false)],
  [(39, false), (43, false), (55, false)], [(39, false), (47, false), (51, false)], [(39, false), (47, false), (55, false)], [(39, false), (51, false), (55, false)], [(43, false), (47, false), (51, false)], [(43, false), (47, false), (55, false)], [(43, false), (51, false), (55, false)], [(47, false), (51, false), (55, false)],
  c609, c610]

private theorem source_eq : (cnf 4 [0, 20]).clauses = base := by decide +kernel

private def Input (v : Nat → Bool) : Prop := ∀ c ∈ base, Holds v c

private theorem original {v : Nat → Bool} (hv : (cnf 4 [0, 20]).eval v = true) : Input v := by
  intro c hc
  apply LocalRup.holds_of_cnf hv
  rwa [source_eq]

private theorem m8 : c8 ∈ base := by decide +kernel
private theorem m9 : c9 ∈ base := by decide +kernel
private theorem m10 : c10 ∈ base := by decide +kernel
private theorem m11 : c11 ∈ base := by decide +kernel
private theorem m13 : c13 ∈ base := by decide +kernel
private theorem m14 : c14 ∈ base := by decide +kernel
private theorem m15 : c15 ∈ base := by decide +kernel
private theorem m16 : c16 ∈ base := by decide +kernel
private theorem m17 : c17 ∈ base := by decide +kernel
private theorem m18 : c18 ∈ base := by decide +kernel
private theorem m19 : c19 ∈ base := by decide +kernel
private theorem m24 : c24 ∈ base := by decide +kernel
private theorem m25 : c25 ∈ base := by decide +kernel
private theorem m26 : c26 ∈ base := by decide +kernel
private theorem m27 : c27 ∈ base := by decide +kernel
private theorem m28 : c28 ∈ base := by decide +kernel
private theorem m29 : c29 ∈ base := by decide +kernel
private theorem m30 : c30 ∈ base := by decide +kernel
private theorem m31 : c31 ∈ base := by decide +kernel
private theorem m36 : c36 ∈ base := by decide +kernel
private theorem m54 : c54 ∈ base := by decide +kernel
private theorem m60 : c60 ∈ base := by decide +kernel
private theorem m63 : c63 ∈ base := by decide +kernel
private theorem m65 : c65 ∈ base := by decide +kernel
private theorem m66 : c66 ∈ base := by decide +kernel
private theorem m72 : c72 ∈ base := by decide +kernel
private theorem m74 : c74 ∈ base := by decide +kernel
private theorem m76 : c76 ∈ base := by decide +kernel
private theorem m78 : c78 ∈ base := by decide +kernel
private theorem m84 : c84 ∈ base := by decide +kernel
private theorem m102 : c102 ∈ base := by decide +kernel
private theorem m108 : c108 ∈ base := by decide +kernel
private theorem m111 : c111 ∈ base := by decide +kernel
private theorem m113 : c113 ∈ base := by decide +kernel
private theorem m114 : c114 ∈ base := by decide +kernel
private theorem m120 : c120 ∈ base := by decide +kernel
private theorem m122 : c122 ∈ base := by decide +kernel
private theorem m124 : c124 ∈ base := by decide +kernel
private theorem m126 : c126 ∈ base := by decide +kernel
private theorem m132 : c132 ∈ base := by decide +kernel
private theorem m150 : c150 ∈ base := by decide +kernel
private theorem m156 : c156 ∈ base := by decide +kernel
private theorem m159 : c159 ∈ base := by decide +kernel
private theorem m161 : c161 ∈ base := by decide +kernel
private theorem m162 : c162 ∈ base := by decide +kernel
private theorem m168 : c168 ∈ base := by decide +kernel
private theorem m170 : c170 ∈ base := by decide +kernel
private theorem m172 : c172 ∈ base := by decide +kernel
private theorem m174 : c174 ∈ base := by decide +kernel
private theorem m180 : c180 ∈ base := by decide +kernel
private theorem m198 : c198 ∈ base := by decide +kernel
private theorem m204 : c204 ∈ base := by decide +kernel
private theorem m207 : c207 ∈ base := by decide +kernel
private theorem m209 : c209 ∈ base := by decide +kernel
private theorem m210 : c210 ∈ base := by decide +kernel
private theorem m216 : c216 ∈ base := by decide +kernel
private theorem m218 : c218 ∈ base := by decide +kernel
private theorem m220 : c220 ∈ base := by decide +kernel
private theorem m222 : c222 ∈ base := by decide +kernel
private theorem m228 : c228 ∈ base := by decide +kernel
private theorem m248 : c248 ∈ base := by decide +kernel
private theorem m249 : c249 ∈ base := by decide +kernel
private theorem m250 : c250 ∈ base := by decide +kernel
private theorem m251 : c251 ∈ base := by decide +kernel
private theorem m253 : c253 ∈ base := by decide +kernel
private theorem m254 : c254 ∈ base := by decide +kernel
private theorem m255 : c255 ∈ base := by decide +kernel
private theorem m256 : c256 ∈ base := by decide +kernel
private theorem m257 : c257 ∈ base := by decide +kernel
private theorem m258 : c258 ∈ base := by decide +kernel
private theorem m259 : c259 ∈ base := by decide +kernel
private theorem m264 : c264 ∈ base := by decide +kernel
private theorem m266 : c266 ∈ base := by decide +kernel
private theorem m267 : c267 ∈ base := by decide +kernel
private theorem m268 : c268 ∈ base := by decide +kernel
private theorem m269 : c269 ∈ base := by decide +kernel
private theorem m292 : c292 ∈ base := by decide +kernel
private theorem m295 : c295 ∈ base := by decide +kernel
private theorem m297 : c297 ∈ base := by decide +kernel
private theorem m298 : c298 ∈ base := by decide +kernel
private theorem m317 : c317 ∈ base := by decide +kernel
private theorem m318 : c318 ∈ base := by decide +kernel
private theorem m329 : c329 ∈ base := by decide +kernel
private theorem m351 : c351 ∈ base := by decide +kernel
private theorem m353 : c353 ∈ base := by decide +kernel
private theorem m375 : c375 ∈ base := by decide +kernel
private theorem m452 : c452 ∈ base := by decide +kernel
private theorem m457 : c457 ∈ base := by decide +kernel
private theorem m544 : c544 ∈ base := by decide +kernel
private theorem m546 : c546 ∈ base := by decide +kernel
private theorem m609 : c609 ∈ base := by decide +kernel
private theorem m610 : c610 ∈ base := by decide +kernel

private theorem l611 (v : Nat → Bool) (h : Input v) : Holds v c611 :=
  LocalRup.entails v c611 [c609, c610, c8, c9, c10, c11, c161, c248, c54, c63, c150, c18] (by decide +kernel)
    ⟨h c609 m609, h c610 m610, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c161 m161, h c248 m248, h c54 m54, h c63 m63, h c150 m150, h c18 m18, trivial⟩

private theorem l612 (v : Nat → Bool) (h : Input v) : Holds v c612 :=
  LocalRup.entails v c612 [c259, c609, c610, c8, c9, c10, c11, c159, c248, c249, c250, c251, c54, c65, c102, c150, c24, c78, c132, c375] (by decide +kernel)
    ⟨h c259 m259, h c609 m609, h c610 m610, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c159 m159, h c248 m248, h c249 m249, h c250 m250, h c251 m251, h c54 m54, h c65 m65, h c102 m102, h c150 m150, h c24 m24, h c78 m78, h c132 m132, h c375 m375, trivial⟩

private theorem l613 (v : Nat → Bool) (h : Input v) : Holds v c613 :=
  LocalRup.entails v c613 [c611, c612] (by decide +kernel)
    ⟨l611 v h, l612 v h, trivial⟩

private theorem l614 (v : Nat → Bool) (h : Input v) : Holds v c614 :=
  LocalRup.entails v c614 [c609, c610, c8, c9, c10, c11, c161, c248, c297, c54, c66, c156, c15] (by decide +kernel)
    ⟨h c609 m609, h c610 m610, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c161 m161, h c248 m248, h c297 m297, h c54 m54, h c66 m66, h c156 m156, h c15 m15, trivial⟩

private theorem l615 (v : Nat → Bool) (h : Input v) : Holds v c615 :=
  LocalRup.entails v c615 [c609, c610, c8, c9, c10, c11, c209, c249, c102, c111, c198, c30] (by decide +kernel)
    ⟨h c609 m609, h c610 m610, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c209 m209, h c249 m249, h c102 m102, h c111 m111, h c198 m198, h c30 m30, trivial⟩

private theorem l616 (v : Nat → Bool) (h : Input v) : Holds v c616 :=
  LocalRup.entails v c616 [c269, c609, c610, c9, c248, c249, c250, c251, c297, c156, c198, c218, c174] (by decide +kernel)
    ⟨h c269 m269, h c609 m609, h c610 m610, h c9 m9, h c248 m248, h c249 m249, h c250 m250, h c251 m251, h c297 m297, h c156 m156, h c198 m198, h c218 m218, h c174 m174, trivial⟩

private theorem l617 (v : Nat → Bool) (h : Input v) : Holds v c617 :=
  LocalRup.entails v c617 [c267, c609, c610, c8, c9, c10, c11, c207, c248, c249, c250, c251, c297, c102, c113, c156, c198, c220, c36, c180, c457] (by decide +kernel)
    ⟨h c267 m267, h c609 m609, h c610 m610, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c207 m207, h c248 m248, h c249 m249, h c250 m250, h c251 m251, h c297 m297, h c102 m102, h c113 m113, h c156 m156, h c198 m198, h c220 m220, h c36 m36, h c180 m180, h c457 m457, trivial⟩

private theorem l618 (v : Nat → Bool) (h : Input v) : Holds v c618 :=
  LocalRup.entails v c618 [c616, c617] (by decide +kernel)
    ⟨l616 v h, l617 v h, trivial⟩

private theorem l619 (v : Nat → Bool) (h : Input v) : Holds v c619 :=
  LocalRup.entails v c619 [c615, c618] (by decide +kernel)
    ⟨l615 v h, l618 v h, trivial⟩

private theorem l620 (v : Nat → Bool) (h : Input v) : Holds v c620 :=
  LocalRup.entails v c620 [c609, c610, c8, c9, c10, c11, c209, c249, c298, c102, c114, c204, c27] (by decide +kernel)
    ⟨h c609 m609, h c610 m610, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c209 m209, h c249 m249, h c298 m298, h c102 m102, h c114 m114, h c204 m204, h c27 m27, trivial⟩

private theorem l621 (v : Nat → Bool) (h : Input v) : Holds v c621 :=
  LocalRup.entails v c621 [c609, c610, c8, c9, c10, c11, c159, c207, c248, c249, c297, c298, c54, c102, c156, c204, c17, c29, c72, c120, c329] (by decide +kernel)
    ⟨h c609 m609, h c610 m610, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c159 m159, h c207 m207, h c248 m248, h c249 m249, h c297 m297, h c298 m298, h c54 m54, h c102 m102, h c156 m156, h c204 m204, h c17 m17, h c29 m29, h c72 m72, h c120 m120, h c329 m329, trivial⟩

private theorem l622 (v : Nat → Bool) (h : Input v) : Holds v c622 :=
  LocalRup.entails v c622 [c620, c621] (by decide +kernel)
    ⟨l620 v h, l621 v h, trivial⟩

private theorem l623 (v : Nat → Bool) (h : Input v) : Holds v c623 :=
  LocalRup.entails v c623 [c619, c622] (by decide +kernel)
    ⟨l619 v h, l622 v h, trivial⟩

private theorem l624 (v : Nat → Bool) (h : Input v) : Holds v c624 :=
  LocalRup.entails v c624 [c614, c623] (by decide +kernel)
    ⟨l614 v h, l623 v h, trivial⟩

private theorem l625 (v : Nat → Bool) (h : Input v) : Holds v c625 :=
  LocalRup.entails v c625 [c613, c624] (by decide +kernel)
    ⟨l613 v h, l624 v h, trivial⟩

private theorem l626 (v : Nat → Bool) (h : Input v) : Holds v c626 :=
  LocalRup.entails v c626 [c253, c609, c610, c615, c8, c9, c10, c11, c207, c248, c249, c250, c251, c54, c102, c113, c126, c198, c36, c84, c452] (by decide +kernel)
    ⟨h c253 m253, h c609 m609, h c610 m610, l615 v h, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c207 m207, h c248 m248, h c249 m249, h c250 m250, h c251 m251, h c54 m54, h c102 m102, h c113 m113, h c126 m126, h c198 m198, h c36 m36, h c84 m84, h c452 m452, trivial⟩

private theorem l627 (v : Nat → Bool) (h : Input v) : Holds v c627 :=
  LocalRup.entails v c627 [c609, c610, c624, c9, c248, c249, c250, c251, c268, c298, c150, c204, c222, c170] (by decide +kernel)
    ⟨h c609 m609, h c610 m610, l624 v h, h c9 m9, h c248 m248, h c249 m249, h c250 m250, h c251 m251, h c268 m268, h c298 m298, h c150 m150, h c204 m204, h c222 m222, h c170 m170, trivial⟩

private theorem l628 (v : Nat → Bool) (h : Input v) : Holds v c628 :=
  LocalRup.entails v c628 [c253, c609, c610, c624, c8, c9, c248, c249, c250, c251, c266, c298, c54, c102, c126, c150, c204, c84, c172, c228, c544] (by decide +kernel)
    ⟨h c253 m253, h c609 m609, h c610 m610, l624 v h, h c8 m8, h c9 m9, h c248 m248, h c249 m249, h c250 m250, h c251 m251, h c266 m266, h c298 m298, h c54 m54, h c102 m102, h c126 m126, h c150 m150, h c204 m204, h c84 m84, h c172 m172, h c228 m228, h c544 m544, trivial⟩

private theorem l629 (v : Nat → Bool) (h : Input v) : Holds v c629 :=
  LocalRup.entails v c629 [c627, c628] (by decide +kernel)
    ⟨l627 v h, l628 v h, trivial⟩

private theorem l630 (v : Nat → Bool) (h : Input v) : Holds v c630 :=
  LocalRup.entails v c630 [c626, c629] (by decide +kernel)
    ⟨l626 v h, l629 v h, trivial⟩

private theorem l631 (v : Nat → Bool) (h : Input v) : Holds v c631 :=
  LocalRup.entails v c631 [c625, c630] (by decide +kernel)
    ⟨l625 v h, l630 v h, trivial⟩

private theorem l632 (v : Nat → Bool) (h : Input v) : Holds v c632 :=
  LocalRup.entails v c632 [c256, c609, c610, c8, c248, c249, c250, c251, c295, c54, c108, c126, c74] (by decide +kernel)
    ⟨h c256 m256, h c609 m609, h c610 m610, h c8 m8, h c248 m248, h c249 m249, h c250 m250, h c251 m251, h c295 m295, h c54 m54, h c108 m108, h c126 m126, h c74 m74, trivial⟩

private theorem l633 (v : Nat → Bool) (h : Input v) : Holds v c633 :=
  LocalRup.entails v c633 [c254, c609, c610, c611, c8, c9, c10, c11, c159, c248, c249, c250, c251, c295, c54, c65, c108, c150, c24, c76, c132, c375] (by decide +kernel)
    ⟨h c254 m254, h c609 m609, h c610 m610, l611 v h, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c159 m159, h c248 m248, h c249 m249, h c250 m250, h c251 m251, h c295 m295, h c54 m54, h c65 m65, h c108 m108, h c150 m150, h c24 m24, h c76 m76, h c132 m132, h c375 m375, trivial⟩

private theorem l634 (v : Nat → Bool) (h : Input v) : Holds v c634 :=
  LocalRup.entails v c634 [c254, c609, c610, c616, c8, c9, c248, c249, c250, c251, c267, c295, c297, c54, c108, c156, c198, c220, c76, c132, c180, c546] (by decide +kernel)
    ⟨h c254 m254, h c609 m609, h c610 m610, l616 v h, h c8 m8, h c9 m9, h c248 m248, h c249 m249, h c250 m250, h c251 m251, h c267 m267, h c295 m295, h c297 m297, h c54 m54, h c108 m108, h c156 m156, h c198 m198, h c220 m220, h c76 m76, h c132 m132, h c180 m180, h c546 m546, trivial⟩

private theorem l635 (v : Nat → Bool) (h : Input v) : Holds v c635 :=
  LocalRup.entails v c635 [c609, c610, c614, c8, c9, c10, c11, c159, c210, c248, c249, c295, c297, c298, c54, c108, c156, c204, c17, c31, c72, c120, c329] (by decide +kernel)
    ⟨h c609 m609, h c610 m610, l614 v h, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c159 m159, h c210 m210, h c248 m248, h c249 m249, h c295 m295, h c297 m297, h c298 m298, h c54 m54, h c108 m108, h c156 m156, h c204 m204, h c17 m17, h c31 m31, h c72 m72, h c120 m120, h c329 m329, trivial⟩

private theorem l636 (v : Nat → Bool) (h : Input v) : Holds v c636 :=
  LocalRup.entails v c636 [c609, c610, c614, c8, c9, c10, c11, c159, c248, c249, c295, c297, c298, c54, c108, c156, c204, c17, c25, c72, c114, c216, c351] (by decide +kernel)
    ⟨h c609 m609, h c610 m610, l614 v h, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c159 m159, h c248 m248, h c249 m249, h c295 m295, h c297 m297, h c298 m298, h c54 m54, h c108 m108, h c156 m156, h c204 m204, h c17 m17, h c25 m25, h c72 m72, h c114 m114, h c216 m216, h c351 m351, trivial⟩

private theorem l637 (v : Nat → Bool) (h : Input v) : Holds v c637 :=
  LocalRup.entails v c637 [c635, c636] (by decide +kernel)
    ⟨l635 v h, l636 v h, trivial⟩

private theorem l638 (v : Nat → Bool) (h : Input v) : Holds v c638 :=
  LocalRup.entails v c638 [c634, c637] (by decide +kernel)
    ⟨l634 v h, l637 v h, trivial⟩

private theorem l639 (v : Nat → Bool) (h : Input v) : Holds v c639 :=
  LocalRup.entails v c639 [c633, c638] (by decide +kernel)
    ⟨l633 v h, l638 v h, trivial⟩

private theorem l640 (v : Nat → Bool) (h : Input v) : Holds v c640 :=
  LocalRup.entails v c640 [c632, c639] (by decide +kernel)
    ⟨l632 v h, l639 v h, trivial⟩

private theorem l641 (v : Nat → Bool) (h : Input v) : Holds v c641 :=
  LocalRup.entails v c641 [c631, c640] (by decide +kernel)
    ⟨l631 v h, l640 v h, trivial⟩

private theorem l642 (v : Nat → Bool) (h : Input v) : Holds v c642 :=
  LocalRup.entails v c642 [c257, c609, c610, c8, c248, c249, c250, c251, c292, c60, c102, c122, c78] (by decide +kernel)
    ⟨h c257 m257, h c609 m609, h c610 m610, h c8 m8, h c248 m248, h c249 m249, h c250 m250, h c251 m251, h c292 m292, h c60 m60, h c102 m102, h c122 m122, h c78 m78, trivial⟩

private theorem l643 (v : Nat → Bool) (h : Input v) : Holds v c643 :=
  LocalRup.entails v c643 [c609, c610, c8, c9, c10, c11, c162, c248, c292, c60, c65, c150, c14] (by decide +kernel)
    ⟨h c609 m609, h c610 m610, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c162 m162, h c248 m248, h c292 m292, h c60 m60, h c65 m65, h c150 m150, h c14 m14, trivial⟩

private theorem l644 (v : Nat → Bool) (h : Input v) : Holds v c644 :=
  LocalRup.entails v c644 [c255, c609, c610, c615, c8, c9, c10, c11, c207, c248, c249, c250, c251, c292, c60, c102, c113, c124, c198, c36, c84, c452] (by decide +kernel)
    ⟨h c255 m255, h c609 m609, h c610 m610, l615 v h, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c207 m207, h c248 m248, h c249 m249, h c250 m250, h c251 m251, h c292 m292, h c60 m60, h c102 m102, h c113 m113, h c124 m124, h c198 m198, h c36 m36, h c84 m84, h c452 m452, trivial⟩

private theorem l645 (v : Nat → Bool) (h : Input v) : Holds v c645 :=
  LocalRup.entails v c645 [c609, c610, c620, c8, c9, c10, c11, c207, c248, c249, c292, c298, c60, c102, c150, c204, c16, c29, c63, c120, c168, c353] (by decide +kernel)
    ⟨h c609 m609, h c610 m610, l620 v h, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c207 m207, h c248 m248, h c249 m249, h c292 m292, h c298 m298, h c60 m60, h c102 m102, h c150 m150, h c204 m204, h c16 m16, h c29 m29, h c63 m63, h c120 m120, h c168 m168, h c353 m353, trivial⟩

private theorem l646 (v : Nat → Bool) (h : Input v) : Holds v c646 :=
  LocalRup.entails v c646 [c644, c645] (by decide +kernel)
    ⟨l644 v h, l645 v h, trivial⟩

private theorem l647 (v : Nat → Bool) (h : Input v) : Holds v c647 :=
  LocalRup.entails v c647 [c643, c646] (by decide +kernel)
    ⟨l643 v h, l646 v h, trivial⟩

private theorem l648 (v : Nat → Bool) (h : Input v) : Holds v c648 :=
  LocalRup.entails v c648 [c609, c610, c619, c620, c8, c9, c10, c11, c162, c207, c248, c249, c292, c297, c298, c60, c102, c156, c204, c19, c29, c72, c120, c329] (by decide +kernel)
    ⟨h c609 m609, h c610 m610, l619 v h, l620 v h, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c162 m162, h c207 m207, h c248 m248, h c249 m249, h c292 m292, h c297 m297, h c298 m298, h c60 m60, h c102 m102, h c156 m156, h c204 m204, h c19 m19, h c29 m29, h c72 m72, h c120 m120, h c329 m329, trivial⟩

private theorem l649 (v : Nat → Bool) (h : Input v) : Holds v c649 :=
  LocalRup.entails v c649 [c609, c610, c619, c620, c8, c9, c10, c11, c207, c248, c249, c292, c297, c298, c60, c102, c156, c204, c13, c29, c66, c120, c168, c353] (by decide +kernel)
    ⟨h c609 m609, h c610 m610, l619 v h, l620 v h, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c207 m207, h c248 m248, h c249 m249, h c292 m292, h c297 m297, h c298 m298, h c60 m60, h c102 m102, h c156 m156, h c204 m204, h c13 m13, h c29 m29, h c66 m66, h c120 m120, h c168 m168, h c353 m353, trivial⟩

private theorem l650 (v : Nat → Bool) (h : Input v) : Holds v c650 :=
  LocalRup.entails v c650 [c648, c649] (by decide +kernel)
    ⟨l648 v h, l649 v h, trivial⟩

private theorem l651 (v : Nat → Bool) (h : Input v) : Holds v c651 :=
  LocalRup.entails v c651 [c647, c650] (by decide +kernel)
    ⟨l647 v h, l650 v h, trivial⟩

private theorem l652 (v : Nat → Bool) (h : Input v) : Holds v c652 :=
  LocalRup.entails v c652 [c642, c651] (by decide +kernel)
    ⟨l642 v h, l651 v h, trivial⟩

private theorem l653 (v : Nat → Bool) (h : Input v) : Holds v c653 :=
  LocalRup.entails v c653 [c258, c609, c610, c8, c248, c249, c250, c251, c292, c295, c60, c108, c124, c74] (by decide +kernel)
    ⟨h c258 m258, h c609 m609, h c610 m610, h c8 m8, h c248 m248, h c249 m249, h c250 m250, h c251 m251, h c292 m292, h c295 m295, h c60 m60, h c108 m108, h c124 m124, h c74 m74, trivial⟩

private theorem l654 (v : Nat → Bool) (h : Input v) : Holds v c654 :=
  LocalRup.entails v c654 [c609, c610, c643, c8, c9, c10, c11, c248, c249, c250, c251, c292, c295, c60, c108, c150, c16, c63, c76, c122, c168, c264, c317] (by decide +kernel)
    ⟨h c609 m609, h c610 m610, l643 v h, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c248 m248, h c249 m249, h c250 m250, h c251 m251, h c292 m292, h c295 m295, h c60 m60, h c108 m108, h c150 m150, h c16 m16, h c63 m63, h c76 m76, h c122 m122, h c168 m168, h c264 m264, h c317 m317, trivial⟩

private theorem l655 (v : Nat → Bool) (h : Input v) : Holds v c655 :=
  LocalRup.entails v c655 [c609, c610, c8, c9, c10, c11, c210, c249, c295, c108, c113, c198, c26] (by decide +kernel)
    ⟨h c609 m609, h c610 m610, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c210 m210, h c249 m249, h c295 m295, h c108 m108, h c113 m113, h c198 m198, h c26 m26, trivial⟩

private theorem l656 (v : Nat → Bool) (h : Input v) : Holds v c656 :=
  LocalRup.entails v c656 [c609, c610, c8, c9, c10, c11, c248, c249, c250, c251, c292, c295, c60, c108, c198, c28, c76, c111, c122, c216, c264, c318] (by decide +kernel)
    ⟨h c609 m609, h c610 m610, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c248 m248, h c249 m249, h c250 m250, h c251 m251, h c292 m292, h c295 m295, h c60 m60, h c108 m108, h c198 m198, h c28 m28, h c76 m76, h c111 m111, h c122 m122, h c216 m216, h c264 m264, h c318 m318, trivial⟩

private theorem l657 (v : Nat → Bool) (h : Input v) : Holds v c657 :=
  LocalRup.entails v c657 [c655, c656] (by decide +kernel)
    ⟨l655 v h, l656 v h, trivial⟩

private theorem l658 (v : Nat → Bool) (h : Input v) : Holds v c658 :=
  LocalRup.entails v c658 [c609, c610, c8, c9, c10, c11, c162, c210, c248, c249, c292, c295, c297, c298, c60, c108, c156, c204, c19, c31, c72, c120, c329] (by decide +kernel)
    ⟨h c609 m609, h c610 m610, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c162 m162, h c210 m210, h c248 m248, h c249 m249, h c292 m292, h c295 m295, h c297 m297, h c298 m298, h c60 m60, h c108 m108, h c156 m156, h c204 m204, h c19 m19, h c31 m31, h c72 m72, h c120 m120, h c329 m329, trivial⟩

private theorem l659 (v : Nat → Bool) (h : Input v) : Holds v c659 :=
  LocalRup.entails v c659 [c609, c610, c8, c9, c10, c11, c248, c249, c250, c251, c292, c295, c298, c60, c108, c204, c25, c76, c114, c122, c216, c264, c318] (by decide +kernel)
    ⟨h c609 m609, h c610 m610, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c248 m248, h c249 m249, h c250 m250, h c251 m251, h c292 m292, h c295 m295, h c298 m298, h c60 m60, h c108 m108, h c204 m204, h c25 m25, h c76 m76, h c114 m114, h c122 m122, h c216 m216, h c264 m264, h c318 m318, trivial⟩

private theorem l660 (v : Nat → Bool) (h : Input v) : Holds v c660 :=
  LocalRup.entails v c660 [c658, c659] (by decide +kernel)
    ⟨l658 v h, l659 v h, trivial⟩

private theorem l661 (v : Nat → Bool) (h : Input v) : Holds v c661 :=
  LocalRup.entails v c661 [c657, c660] (by decide +kernel)
    ⟨l657 v h, l660 v h, trivial⟩

private theorem l662 (v : Nat → Bool) (h : Input v) : Holds v c662 :=
  LocalRup.entails v c662 [c609, c610, c8, c9, c10, c11, c248, c249, c250, c251, c292, c295, c297, c60, c108, c156, c13, c66, c76, c122, c168, c264, c317] (by decide +kernel)
    ⟨h c609 m609, h c610 m610, h c8 m8, h c9 m9, h c10 m10, h c11 m11, h c248 m248, h c249 m249, h c250 m250, h c251 m251, h c292 m292, h c295 m295, h c297 m297, h c60 m60, h c108 m108, h c156 m156, h c13 m13, h c66 m66, h c76 m76, h c122 m122, h c168 m168, h c264 m264, h c317 m317, trivial⟩

private theorem l663 (v : Nat → Bool) (h : Input v) : Holds v c663 :=
  LocalRup.entails v c663 [c661, c662] (by decide +kernel)
    ⟨l661 v h, l662 v h, trivial⟩

private theorem l664 (v : Nat → Bool) (h : Input v) : Holds v c664 :=
  LocalRup.entails v c664 [c654, c663] (by decide +kernel)
    ⟨l654 v h, l663 v h, trivial⟩

private theorem l665 (v : Nat → Bool) (h : Input v) : Holds v c665 :=
  LocalRup.entails v c665 [c653, c664] (by decide +kernel)
    ⟨l653 v h, l664 v h, trivial⟩

private theorem l666 (v : Nat → Bool) (h : Input v) : Holds v c666 :=
  LocalRup.entails v c666 [c652, c665] (by decide +kernel)
    ⟨l652 v h, l665 v h, trivial⟩

private theorem l667 (v : Nat → Bool) (h : Input v) : Holds v c667 :=
  LocalRup.entails v c667 [c641, c666] (by decide +kernel)
    ⟨l641 v h, l666 v h, trivial⟩

theorem q4_unsat : (cnf 4 [0, 20]).Unsat := by
  intro v
  apply eq_false_of_ne_true
  intro hv
  have h : Holds v [] := l667 v (original hv)
  obtain ⟨l, hl, _⟩ := h
  exact List.not_mem_nil hl

theorem q4_layout : layoutOK 4 [0, 20] = true := by decide +kernel
theorem q4_geometry : geometryOK 4 = true := by decide +kernel
theorem q4_first_face : squareAt 4 0 = ⟨0, 1, 0⟩ := by decide +kernel
theorem q4_second_face : squareAt 4 20 = ⟨2, 3, 0⟩ := by decide +kernel

theorem q4_geometric_exclusion (H : SimpleGraph (Cube 4))
    (ha : GraphAllowed H) (hi : GraphIncidenceAtMostTwo H)
    (h0 : graphEmpty H 0 = true) (h20 : graphEmpty H 20 = true) : False := by
  apply graph_impossible_of_unsat H [0, 20] q4_layout q4_geometry
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> decide +kernel) q4_unsat ha hi
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact h0
  · exact h20

theorem normalized_q4 (H : SimpleGraph (Cube 4))
    (ha : GraphAllowed H) (hi : GraphIncidenceAtMostTwo H)
    (hfirst : squareEmpty H ⟨0, 1, 0⟩ = true)
    (hsecond : squareEmpty H ⟨2, 3, 0⟩ = true) : False := by
  apply q4_geometric_exclusion H ha hi
  · rw [graphEmpty_eq_squareEmpty, q4_first_face]
    exact hfirst
  · rw [graphEmpty_eq_squareEmpty, q4_second_face]
    exact hsecond

#print axioms q4_unsat
#print axioms q4_geometric_exclusion
#print axioms normalized_q4

end MathFleet.W58.NoTwoIncidenceQ4
