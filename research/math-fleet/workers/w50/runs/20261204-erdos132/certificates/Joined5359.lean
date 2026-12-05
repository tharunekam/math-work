module
public import TriangleOutcomes
public import ReducedExcluded
public section
namespace Erdos132.Coverage.JoinReplay.R5359
open Erdos132.Coverage Erdos132.Coverage.Catalogue
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ReducedExcluded
open Erdos132.Coverage.TriangleOutcomes
set_option maxRecDepth 16384
set_option maxHeartbeats 0
abbrev Parent := 354550784
theorem parent_code : codes (5359 : Id) = Parent := by decide
@[expose] def profiles : List Profile := [148, 749, 909, 1870, 1959, 1975, 2297, 2825, 2999, 3249, 3442, 3483, 3487, 3617, 3743, 3862]
@[expose] def adjacency (p : Profile) : List Edge := match p.val with
  | 148 => [⟨749, 0⟩, ⟨909, 2⟩, ⟨2297, 0⟩, ⟨2825, 3⟩, ⟨3249, 2⟩, ⟨3617, 3⟩]
  | 749 => [⟨148, 0⟩, ⟨909, 1⟩, ⟨1959, 2⟩, ⟨2297, 1⟩, ⟨3442, 2⟩, ⟨3862, 1⟩]
  | 909 => [⟨148, 2⟩, ⟨749, 1⟩, ⟨2825, 1⟩, ⟨3483, 2⟩, ⟨3617, 2⟩, ⟨3862, 3⟩]
  | 1870 => [⟨2297, 2⟩]
  | 1959 => [⟨749, 2⟩, ⟨3249, 2⟩, ⟨3483, 3⟩]
  | 2297 => [⟨148, 0⟩, ⟨749, 1⟩, ⟨1870, 2⟩, ⟨3249, 1⟩, ⟨3483, 2⟩, ⟨3862, 1⟩]
  | 2825 => [⟨148, 3⟩, ⟨909, 1⟩, ⟨3249, 2⟩, ⟨3617, 1⟩, ⟨3862, 0⟩]
  | 3249 => [⟨148, 2⟩, ⟨1959, 2⟩, ⟨2297, 1⟩, ⟨2825, 2⟩, ⟨3617, 1⟩, ⟨3862, 3⟩]
  | 3442 => [⟨749, 2⟩]
  | 3483 => [⟨909, 2⟩, ⟨1959, 3⟩, ⟨2297, 2⟩]
  | 3617 => [⟨148, 3⟩, ⟨909, 2⟩, ⟨2825, 1⟩, ⟨3249, 1⟩, ⟨3862, 0⟩]
  | 3862 => [⟨749, 1⟩, ⟨909, 3⟩, ⟨2297, 1⟩, ⟨2825, 0⟩, ⟨3249, 3⟩, ⟨3617, 0⟩]
  | _ => []
@[expose] def t0 : Triple := ⟨148, 749, 909, 0, 2, 1⟩
theorem word0 : check Parent excluded t0 202752560929904020 = true := by decide
@[expose] def t1 : Triple := ⟨148, 749, 2297, 0, 0, 1⟩
theorem word1 : check Parent excluded t1 202772291439236500 = true := by decide
@[expose] def t2 : Triple := ⟨148, 909, 749, 2, 0, 1⟩
theorem word2 : check Parent excluded t2 202756683846849940 = true := by decide
@[expose] def t3 : Triple := ⟨148, 909, 2825, 2, 3, 1⟩
theorem word3 : check Parent excluded t3 202700828552140180 = true := by decide
@[expose] def t4 : Triple := ⟨148, 909, 3617, 2, 3, 2⟩
theorem word4 : check Parent excluded t4 797137714978817273 = true := by decide
@[expose] def t5 : Triple := ⟨148, 2297, 749, 0, 0, 1⟩
theorem word5 : check Parent excluded t5 202773321979729300 = true := by decide
@[expose] def t6 : Triple := ⟨148, 2297, 3249, 0, 2, 1⟩
theorem word6 : check Parent excluded t6 202733873795634580 = true := by decide
@[expose] def t7 : Triple := ⟨148, 2825, 909, 3, 2, 1⟩
theorem word7 : check Parent excluded t7 202702888878151060 = true := by decide
@[expose] def t8 : Triple := ⟨148, 2825, 3249, 3, 2, 2⟩
theorem word8 : check Parent excluded t8 797137650806031609 = true := by decide
@[expose] def t9 : Triple := ⟨148, 2825, 3617, 3, 3, 1⟩
theorem word9 : check Parent excluded t9 202716023928329620 = true := by decide
@[expose] def t10 : Triple := ⟨148, 3249, 2297, 2, 0, 1⟩
theorem word10 : check Parent excluded t10 202739027253073300 = true := by decide
@[expose] def t11 : Triple := ⟨148, 3249, 2825, 2, 3, 2⟩
theorem word11 : check Parent excluded t11 797137715230541049 = true := by decide
@[expose] def t12 : Triple := ⟨148, 3249, 3617, 2, 3, 1⟩
theorem word12 : check Parent excluded t12 202683171958363540 = true := by decide
@[expose] def t13 : Triple := ⟨148, 3617, 909, 3, 2, 2⟩
theorem word13 : check Parent excluded t13 797137650554307833 = true := by decide
@[expose] def t14 : Triple := ⟨148, 3617, 2825, 3, 3, 1⟩
theorem word14 : check Parent excluded t14 202717054468822420 = true := by decide
@[expose] def t15 : Triple := ⟨148, 3617, 3249, 3, 2, 1⟩
theorem word15 : check Parent excluded t15 202684201743881620 = true := by decide
@[expose] def t16 : Triple := ⟨749, 148, 909, 0, 1, 2⟩
theorem word16 : check Parent excluded t16 202752629649315220 = true := by decide
@[expose] def t17 : Triple := ⟨749, 148, 2297, 0, 1, 0⟩
theorem word17 : check Parent excluded t17 202789883625215380 = true := by decide
@[expose] def t18 : Triple := ⟨749, 909, 148, 1, 0, 2⟩
theorem word18 : check Parent excluded t18 202752698367743380 = true := by decide
@[expose] def t19 : Triple := ⟨749, 909, 3862, 1, 1, 3⟩
theorem word19 : check Parent excluded t19 540432399814820422 = true := by decide
@[expose] def t20 : Triple := ⟨749, 2297, 148, 1, 0, 0⟩
theorem word20 : check Parent excluded t20 202807475810211220 = true := by decide
@[expose] def t21 : Triple := ⟨749, 2297, 3862, 1, 1, 1⟩
theorem word21 : check Parent excluded t21 540432532759447364 = true := by decide
@[expose] def t22 : Triple := ⟨749, 3862, 909, 1, 1, 3⟩
theorem word22 : check Parent excluded t22 540432403841352262 = true := by decide
@[expose] def t23 : Triple := ⟨749, 3862, 2297, 1, 1, 1⟩
theorem word23 : check Parent excluded t23 540432464308406084 = true := by decide
@[expose] def t24 : Triple := ⟨909, 148, 749, 2, 1, 0⟩
theorem word24 : check Parent excluded t24 202757783358412180 = true := by decide
@[expose] def t25 : Triple := ⟨909, 148, 2825, 2, 1, 3⟩
theorem word25 : check Parent excluded t25 202700828820510100 = true := by decide
@[expose] def t26 : Triple := ⟨909, 148, 3617, 2, 2, 3⟩
theorem word26 : check Parent excluded t26 797137710684898553 = true := by decide
@[expose] def t27 : Triple := ⟨909, 749, 148, 1, 2, 0⟩
theorem word27 : check Parent excluded t27 202758882868991380 = true := by decide
@[expose] def t28 : Triple := ⟨909, 749, 3862, 1, 3, 1⟩
theorem word28 : check Parent excluded t28 540432464239329862 = true := by decide
@[expose] def t29 : Triple := ⟨909, 2825, 148, 1, 2, 3⟩
theorem word29 : check Parent excluded t29 202700829087896980 = true := by decide
@[expose] def t30 : Triple := ⟨909, 2825, 3617, 1, 2, 1⟩
theorem word30 : check Parent excluded t30 891712756387414083 = true := by decide
@[expose] def t31 : Triple := ⟨909, 2825, 3862, 1, 3, 0⟩
theorem word31 : check Parent excluded t31 608866045780039057 = true := by decide
@[expose] def t32 : Triple := ⟨909, 3617, 148, 2, 2, 3⟩
theorem word32 : check Parent excluded t32 797137641966470393 = true := by decide
@[expose] def t33 : Triple := ⟨909, 3617, 2825, 2, 1, 1⟩
theorem word33 : check Parent excluded t33 891712760682315843 = true := by decide
@[expose] def t34 : Triple := ⟨909, 3617, 3862, 2, 3, 0⟩
theorem word34 : check Parent excluded t34 121597404813595763 = true := by decide
@[expose] def t35 : Triple := ⟨909, 3862, 749, 3, 1, 1⟩
theorem word35 : check Parent excluded t35 540432532690371142 = true := by decide
@[expose] def t36 : Triple := ⟨909, 3862, 2825, 3, 1, 0⟩
theorem word36 : check Parent excluded t36 608866114498467217 = true := by decide
@[expose] def t37 : Triple := ⟨909, 3862, 3617, 3, 2, 0⟩
theorem word37 : check Parent excluded t37 121597404829324403 = true := by decide
@[expose] def t38 : Triple := ⟨2297, 148, 749, 0, 1, 0⟩
theorem word38 : check Parent excluded t38 202790914165708180 = true := by decide
@[expose] def t39 : Triple := ⟨2297, 148, 3249, 0, 1, 2⟩
theorem word39 : check Parent excluded t39 202733942515045780 = true := by decide
@[expose] def t40 : Triple := ⟨2297, 749, 148, 1, 0, 0⟩
theorem word40 : check Parent excluded t40 202808506350704020 = true := by decide
@[expose] def t41 : Triple := ⟨2297, 749, 3862, 1, 1, 1⟩
theorem word41 : check Parent excluded t41 540432536785979204 = true := by decide
@[expose] def t42 : Triple := ⟨2297, 3249, 148, 1, 0, 2⟩
theorem word42 : check Parent excluded t42 202734011233473940 = true := by decide
@[expose] def t43 : Triple := ⟨2297, 3249, 3862, 1, 1, 3⟩
theorem word43 : check Parent excluded t43 540432399815868998 = true := by decide
@[expose] def t44 : Triple := ⟨2297, 3862, 749, 1, 1, 1⟩
theorem word44 : check Parent excluded t44 540432472361469764 = true := by decide
@[expose] def t45 : Triple := ⟨2297, 3862, 3249, 1, 1, 3⟩
theorem word45 : check Parent excluded t45 540432403842400838 = true := by decide
@[expose] def t46 : Triple := ⟨2825, 148, 909, 3, 1, 2⟩
theorem word46 : check Parent excluded t46 202702888894862740 = true := by decide
@[expose] def t47 : Triple := ⟨2825, 148, 3249, 3, 2, 2⟩
theorem word47 : check Parent excluded t47 797137582087603449 = true := by decide
@[expose] def t48 : Triple := ⟨2825, 148, 3617, 3, 1, 3⟩
theorem word48 : check Parent excluded t48 202716028223231380 = true := by decide
@[expose] def t49 : Triple := ⟨2825, 909, 148, 1, 3, 2⟩
theorem word49 : check Parent excluded t49 202702888910591380 = true := by decide
@[expose] def t50 : Triple := ⟨2825, 909, 3617, 1, 1, 2⟩
theorem word50 : check Parent excluded t50 891712752109224003 = true := by decide
@[expose] def t51 : Triple := ⟨2825, 909, 3862, 1, 0, 3⟩
theorem word51 : check Parent excluded t51 608865977077339537 = true := by decide
@[expose] def t52 : Triple := ⟨2825, 3249, 148, 2, 3, 2⟩
theorem word52 : check Parent excluded t52 797137577793684729 = true := by decide
@[expose] def t53 : Triple := ⟨2825, 3249, 3617, 2, 1, 1⟩
theorem word53 : check Parent excluded t53 891712760697978947 = true := by decide
@[expose] def t54 : Triple := ⟨2825, 3249, 3862, 2, 0, 3⟩
theorem word54 : check Parent excluded t54 121597400501916787 = true := by decide
@[expose] def t55 : Triple := ⟨2825, 3617, 148, 1, 3, 3⟩
theorem word55 : check Parent excluded t55 202716032517150100 = true := by decide
@[expose] def t56 : Triple := ⟨2825, 3617, 909, 1, 1, 2⟩
theorem word56 : check Parent excluded t56 891712752125935683 = true := by decide
@[expose] def t57 : Triple := ⟨2825, 3617, 3249, 1, 2, 1⟩
theorem word57 : check Parent excluded t57 891712756419788867 = true := by decide
@[expose] def t58 : Triple := ⟨2825, 3617, 3862, 1, 0, 0⟩
theorem word58 : check Parent excluded t58 203508712249496980 = true := by decide
@[expose] def t59 : Triple := ⟨2825, 3862, 909, 0, 1, 3⟩
theorem word59 : check Parent excluded t59 608865977093068177 = true := by decide
@[expose] def t60 : Triple := ⟨2825, 3862, 3249, 0, 2, 3⟩
theorem word60 : check Parent excluded t60 121597400500933747 = true := by decide
@[expose] def t61 : Triple := ⟨2825, 3862, 3617, 0, 1, 0⟩
theorem word61 : check Parent excluded t61 203508708222965140 = true := by decide
@[expose] def t62 : Triple := ⟨3249, 148, 2297, 2, 1, 0⟩
theorem word62 : check Parent excluded t62 202740126764635540 = true := by decide
@[expose] def t63 : Triple := ⟨3249, 148, 2825, 2, 2, 3⟩
theorem word63 : check Parent excluded t63 797137710936622329 = true := by decide
@[expose] def t64 : Triple := ⟨3249, 148, 3617, 2, 1, 3⟩
theorem word64 : check Parent excluded t64 202683172226733460 = true := by decide
@[expose] def t65 : Triple := ⟨3249, 2297, 148, 1, 2, 0⟩
theorem word65 : check Parent excluded t65 202741226275214740 = true := by decide
@[expose] def t66 : Triple := ⟨3249, 2297, 3862, 1, 3, 1⟩
theorem word66 : check Parent excluded t66 540432464240378438 = true := by decide
@[expose] def t67 : Triple := ⟨3249, 2825, 148, 2, 2, 3⟩
theorem word67 : check Parent excluded t67 797137642218194169 = true := by decide
@[expose] def t68 : Triple := ⟨3249, 2825, 3617, 2, 1, 1⟩
theorem word68 : check Parent excluded t68 891712760681267267 = true := by decide
@[expose] def t69 : Triple := ⟨3249, 2825, 3862, 2, 3, 0⟩
theorem word69 : check Parent excluded t69 121597400518628467 = true := by decide
@[expose] def t70 : Triple := ⟨3249, 3617, 148, 1, 2, 3⟩
theorem word70 : check Parent excluded t70 202683172494120340 = true := by decide
@[expose] def t71 : Triple := ⟨3249, 3617, 2825, 1, 2, 1⟩
theorem word71 : check Parent excluded t71 891712756386365507 = true := by decide
@[expose] def t72 : Triple := ⟨3249, 3617, 3862, 1, 3, 0⟩
theorem word72 : check Parent excluded t72 608848457620592017 = true := by decide
@[expose] def t73 : Triple := ⟨3249, 3862, 2297, 3, 1, 1⟩
theorem word73 : check Parent excluded t73 540432532691419718 = true := by decide
@[expose] def t74 : Triple := ⟨3249, 3862, 2825, 3, 2, 0⟩
theorem word74 : check Parent excluded t74 121597400534357107 = true := by decide
@[expose] def t75 : Triple := ⟨3249, 3862, 3617, 3, 1, 0⟩
theorem word75 : check Parent excluded t75 608848526339020177 = true := by decide
@[expose] def t76 : Triple := ⟨3617, 148, 909, 3, 2, 2⟩
theorem word76 : check Parent excluded t76 797137581835879673 = true := by decide
@[expose] def t77 : Triple := ⟨3617, 148, 2825, 3, 1, 3⟩
theorem word77 : check Parent excluded t77 202717058763724180 = true := by decide
@[expose] def t78 : Triple := ⟨3617, 148, 3249, 3, 1, 2⟩
theorem word78 : check Parent excluded t78 202684201760593300 = true := by decide
@[expose] def t79 : Triple := ⟨3617, 909, 148, 2, 3, 2⟩
theorem word79 : check Parent excluded t79 797137577541960953 = true := by decide
@[expose] def t80 : Triple := ⟨3617, 909, 2825, 2, 1, 1⟩
theorem word80 : check Parent excluded t80 891712760699027523 = true := by decide
@[expose] def t81 : Triple := ⟨3617, 909, 3862, 2, 0, 3⟩
theorem word81 : check Parent excluded t81 121597404796884083 = true := by decide
@[expose] def t82 : Triple := ⟨3617, 2825, 148, 1, 3, 3⟩
theorem word82 : check Parent excluded t82 202717063057642900 = true := by decide
@[expose] def t83 : Triple := ⟨3617, 2825, 909, 1, 2, 1⟩
theorem word83 : check Parent excluded t83 891712756420837443 = true := by decide
@[expose] def t84 : Triple := ⟨3617, 2825, 3249, 1, 1, 2⟩
theorem word84 : check Parent excluded t84 891712752124887107 = true := by decide
@[expose] def t85 : Triple := ⟨3617, 2825, 3862, 1, 0, 0⟩
theorem word85 : check Parent excluded t85 203508711997838740 = true := by decide
@[expose] def t86 : Triple := ⟨3617, 3249, 148, 1, 3, 2⟩
theorem word86 : check Parent excluded t86 202684201776321940 = true := by decide
@[expose] def t87 : Triple := ⟨3617, 3249, 2825, 1, 1, 2⟩
theorem word87 : check Parent excluded t87 891712752108175427 = true := by decide
@[expose] def t88 : Triple := ⟨3617, 3249, 3862, 1, 0, 3⟩
theorem word88 : check Parent excluded t88 608848388917892497 = true := by decide
@[expose] def t89 : Triple := ⟨3617, 3862, 909, 0, 2, 3⟩
theorem word89 : check Parent excluded t89 121597404795901043 = true := by decide
@[expose] def t90 : Triple := ⟨3617, 3862, 2825, 0, 1, 0⟩
theorem word90 : check Parent excluded t90 203508707719648660 = true := by decide
@[expose] def t91 : Triple := ⟨3617, 3862, 3249, 0, 1, 3⟩
theorem word91 : check Parent excluded t91 608848388933621137 = true := by decide
@[expose] def t92 : Triple := ⟨3862, 749, 909, 1, 3, 1⟩
theorem word92 : check Parent excluded t92 540432472292393542 = true := by decide
@[expose] def t93 : Triple := ⟨3862, 749, 2297, 1, 1, 1⟩
theorem word93 : check Parent excluded t93 540432399883896644 = true := by decide
@[expose] def t94 : Triple := ⟨3862, 909, 749, 3, 1, 1⟩
theorem word94 : check Parent excluded t94 540432536716902982 = true := by decide
@[expose] def t95 : Triple := ⟨3862, 909, 2825, 3, 0, 1⟩
theorem word95 : check Parent excluded t95 608866114514195857 = true := by decide
@[expose] def t96 : Triple := ⟨3862, 909, 3617, 3, 0, 2⟩
theorem word96 : check Parent excluded t96 121597404828341363 = true := by decide
@[expose] def t97 : Triple := ⟨3862, 2297, 749, 1, 1, 1⟩
theorem word97 : check Parent excluded t97 540432403910428484 = true := by decide
@[expose] def t98 : Triple := ⟨3862, 2297, 3249, 1, 3, 1⟩
theorem word98 : check Parent excluded t98 540432472293442118 = true := by decide
@[expose] def t99 : Triple := ⟨3862, 2825, 909, 0, 3, 1⟩
theorem word99 : check Parent excluded t99 608866045811496337 = true := by decide
@[expose] def t100 : Triple := ⟨3862, 2825, 3249, 0, 3, 2⟩
theorem word100 : check Parent excluded t100 121597400516662387 = true := by decide
@[expose] def t101 : Triple := ⟨3862, 2825, 3617, 0, 0, 1⟩
theorem word101 : check Parent excluded t101 203508703944775060 = true := by decide
@[expose] def t102 : Triple := ⟨3862, 3249, 2297, 3, 1, 1⟩
theorem word102 : check Parent excluded t102 540432536717951558 = true := by decide
@[expose] def t103 : Triple := ⟨3862, 3249, 2825, 3, 0, 2⟩
theorem word103 : check Parent excluded t103 121597400533374067 = true := by decide
@[expose] def t104 : Triple := ⟨3862, 3249, 3617, 3, 0, 1⟩
theorem word104 : check Parent excluded t104 608848526354748817 = true := by decide
@[expose] def t105 : Triple := ⟨3862, 3617, 909, 0, 3, 2⟩
theorem word105 : check Parent excluded t105 121597404811629683 = true := by decide
@[expose] def t106 : Triple := ⟨3862, 3617, 2825, 0, 0, 1⟩
theorem word106 : check Parent excluded t106 203508703693116820 = true := by decide
@[expose] def t107 : Triple := ⟨3862, 3617, 3249, 0, 3, 1⟩
theorem word107 : check Parent excluded t107 608848457652049297 = true := by decide
@[expose] def listed : List Triple := [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, t37, t38, t39, t40, t41, t42, t43, t44, t45, t46, t47, t48, t49, t50, t51, t52, t53, t54, t55, t56, t57, t58, t59, t60, t61, t62, t63, t64, t65, t66, t67, t68, t69, t70, t71, t72, t73, t74, t75, t76, t77, t78, t79, t80, t81, t82, t83, t84, t85, t86, t87, t88, t89, t90, t91, t92, t93, t94, t95, t96, t97, t98, t99, t100, t101, t102, t103, t104, t105, t106, t107]
@[expose] def words : List Nat := [202752560929904020, 202772291439236500, 202756683846849940, 202700828552140180, 797137714978817273, 202773321979729300, 202733873795634580, 202702888878151060, 797137650806031609, 202716023928329620, 202739027253073300, 797137715230541049, 202683171958363540, 797137650554307833, 202717054468822420, 202684201743881620, 202752629649315220, 202789883625215380, 202752698367743380, 540432399814820422, 202807475810211220, 540432532759447364, 540432403841352262, 540432464308406084, 202757783358412180, 202700828820510100, 797137710684898553, 202758882868991380, 540432464239329862, 202700829087896980, 891712756387414083, 608866045780039057, 797137641966470393, 891712760682315843, 121597404813595763, 540432532690371142, 608866114498467217, 121597404829324403, 202790914165708180, 202733942515045780, 202808506350704020, 540432536785979204, 202734011233473940, 540432399815868998, 540432472361469764, 540432403842400838, 202702888894862740, 797137582087603449, 202716028223231380, 202702888910591380, 891712752109224003, 608865977077339537, 797137577793684729, 891712760697978947, 121597400501916787, 202716032517150100, 891712752125935683, 891712756419788867, 203508712249496980, 608865977093068177, 121597400500933747, 203508708222965140, 202740126764635540, 797137710936622329, 202683172226733460, 202741226275214740, 540432464240378438, 797137642218194169, 891712760681267267, 121597400518628467, 202683172494120340, 891712756386365507, 608848457620592017, 540432532691419718, 121597400534357107, 608848526339020177, 797137581835879673, 202717058763724180, 202684201760593300, 797137577541960953, 891712760699027523, 121597404796884083, 202717063057642900, 891712756420837443, 891712752124887107, 203508711997838740, 202684201776321940, 891712752108175427, 608848388917892497, 121597404795901043, 203508707719648660, 608848388933621137, 540432472292393542, 540432399883896644, 540432536716902982, 608866114514195857, 121597404828341363, 540432403910428484, 540432472293442118, 608866045811496337, 121597400516662387, 203508703944775060, 540432536717951558, 121597400533374067, 608848526354748817, 121597404811629683, 203508703693116820, 608848457652049297]
theorem full_join : triangles profiles adjacency = listed := by rfl
theorem checked : verifyList (check Parent excluded) (triangles profiles adjacency) words = true := by
  rw [full_join]
  exact Bool.and_eq_true_iff.mpr ⟨word0, Bool.and_eq_true_iff.mpr ⟨word1, Bool.and_eq_true_iff.mpr ⟨word2, Bool.and_eq_true_iff.mpr ⟨word3, Bool.and_eq_true_iff.mpr ⟨word4, Bool.and_eq_true_iff.mpr ⟨word5, Bool.and_eq_true_iff.mpr ⟨word6, Bool.and_eq_true_iff.mpr ⟨word7, Bool.and_eq_true_iff.mpr ⟨word8, Bool.and_eq_true_iff.mpr ⟨word9, Bool.and_eq_true_iff.mpr ⟨word10, Bool.and_eq_true_iff.mpr ⟨word11, Bool.and_eq_true_iff.mpr ⟨word12, Bool.and_eq_true_iff.mpr ⟨word13, Bool.and_eq_true_iff.mpr ⟨word14, Bool.and_eq_true_iff.mpr ⟨word15, Bool.and_eq_true_iff.mpr ⟨word16, Bool.and_eq_true_iff.mpr ⟨word17, Bool.and_eq_true_iff.mpr ⟨word18, Bool.and_eq_true_iff.mpr ⟨word19, Bool.and_eq_true_iff.mpr ⟨word20, Bool.and_eq_true_iff.mpr ⟨word21, Bool.and_eq_true_iff.mpr ⟨word22, Bool.and_eq_true_iff.mpr ⟨word23, Bool.and_eq_true_iff.mpr ⟨word24, Bool.and_eq_true_iff.mpr ⟨word25, Bool.and_eq_true_iff.mpr ⟨word26, Bool.and_eq_true_iff.mpr ⟨word27, Bool.and_eq_true_iff.mpr ⟨word28, Bool.and_eq_true_iff.mpr ⟨word29, Bool.and_eq_true_iff.mpr ⟨word30, Bool.and_eq_true_iff.mpr ⟨word31, Bool.and_eq_true_iff.mpr ⟨word32, Bool.and_eq_true_iff.mpr ⟨word33, Bool.and_eq_true_iff.mpr ⟨word34, Bool.and_eq_true_iff.mpr ⟨word35, Bool.and_eq_true_iff.mpr ⟨word36, Bool.and_eq_true_iff.mpr ⟨word37, Bool.and_eq_true_iff.mpr ⟨word38, Bool.and_eq_true_iff.mpr ⟨word39, Bool.and_eq_true_iff.mpr ⟨word40, Bool.and_eq_true_iff.mpr ⟨word41, Bool.and_eq_true_iff.mpr ⟨word42, Bool.and_eq_true_iff.mpr ⟨word43, Bool.and_eq_true_iff.mpr ⟨word44, Bool.and_eq_true_iff.mpr ⟨word45, Bool.and_eq_true_iff.mpr ⟨word46, Bool.and_eq_true_iff.mpr ⟨word47, Bool.and_eq_true_iff.mpr ⟨word48, Bool.and_eq_true_iff.mpr ⟨word49, Bool.and_eq_true_iff.mpr ⟨word50, Bool.and_eq_true_iff.mpr ⟨word51, Bool.and_eq_true_iff.mpr ⟨word52, Bool.and_eq_true_iff.mpr ⟨word53, Bool.and_eq_true_iff.mpr ⟨word54, Bool.and_eq_true_iff.mpr ⟨word55, Bool.and_eq_true_iff.mpr ⟨word56, Bool.and_eq_true_iff.mpr ⟨word57, Bool.and_eq_true_iff.mpr ⟨word58, Bool.and_eq_true_iff.mpr ⟨word59, Bool.and_eq_true_iff.mpr ⟨word60, Bool.and_eq_true_iff.mpr ⟨word61, Bool.and_eq_true_iff.mpr ⟨word62, Bool.and_eq_true_iff.mpr ⟨word63, Bool.and_eq_true_iff.mpr ⟨word64, Bool.and_eq_true_iff.mpr ⟨word65, Bool.and_eq_true_iff.mpr ⟨word66, Bool.and_eq_true_iff.mpr ⟨word67, Bool.and_eq_true_iff.mpr ⟨word68, Bool.and_eq_true_iff.mpr ⟨word69, Bool.and_eq_true_iff.mpr ⟨word70, Bool.and_eq_true_iff.mpr ⟨word71, Bool.and_eq_true_iff.mpr ⟨word72, Bool.and_eq_true_iff.mpr ⟨word73, Bool.and_eq_true_iff.mpr ⟨word74, Bool.and_eq_true_iff.mpr ⟨word75, Bool.and_eq_true_iff.mpr ⟨word76, Bool.and_eq_true_iff.mpr ⟨word77, Bool.and_eq_true_iff.mpr ⟨word78, Bool.and_eq_true_iff.mpr ⟨word79, Bool.and_eq_true_iff.mpr ⟨word80, Bool.and_eq_true_iff.mpr ⟨word81, Bool.and_eq_true_iff.mpr ⟨word82, Bool.and_eq_true_iff.mpr ⟨word83, Bool.and_eq_true_iff.mpr ⟨word84, Bool.and_eq_true_iff.mpr ⟨word85, Bool.and_eq_true_iff.mpr ⟨word86, Bool.and_eq_true_iff.mpr ⟨word87, Bool.and_eq_true_iff.mpr ⟨word88, Bool.and_eq_true_iff.mpr ⟨word89, Bool.and_eq_true_iff.mpr ⟨word90, Bool.and_eq_true_iff.mpr ⟨word91, Bool.and_eq_true_iff.mpr ⟨word92, Bool.and_eq_true_iff.mpr ⟨word93, Bool.and_eq_true_iff.mpr ⟨word94, Bool.and_eq_true_iff.mpr ⟨word95, Bool.and_eq_true_iff.mpr ⟨word96, Bool.and_eq_true_iff.mpr ⟨word97, Bool.and_eq_true_iff.mpr ⟨word98, Bool.and_eq_true_iff.mpr ⟨word99, Bool.and_eq_true_iff.mpr ⟨word100, Bool.and_eq_true_iff.mpr ⟨word101, Bool.and_eq_true_iff.mpr ⟨word102, Bool.and_eq_true_iff.mpr ⟨word103, Bool.and_eq_true_iff.mpr ⟨word104, Bool.and_eq_true_iff.mpr ⟨word105, Bool.and_eq_true_iff.mpr ⟨word106, Bool.and_eq_true_iff.mpr ⟨word107, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Erdos132.Coverage.JoinReplay.R5359
#print axioms Erdos132.Coverage.JoinReplay.R5359.checked
