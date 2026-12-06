import AnchorAssembly
import IndexedGroup0
import IndexedGroup1
import IndexedGroup2
import IndexedGroup3
import IndexedGroup4
import IndexedGroup5
import IndexedGroup6
import IndexedGroup7

namespace W854.IndexedAssembly
open W854.MeisselAssembly CompactRank10425Wheel

private abbrev R (r : ℕ × ℕ × ℕ × ℕ) : Prop := semiprimePart WheelTableA10425.fast WheelTableA10425.prime r.1 r.2.1 0 (r.2.2.1+1) = r.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private def Good (rs : List (ℕ × ℕ × ℕ × ℕ)) : Prop := ∀ r ∈ rs, R r
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem prepend (r : ℕ × ℕ × ℕ × ℕ) {t : List (ℕ × ℕ × ℕ × ℕ)} (h : R r) (hs : Good t) : Good (r :: t) := by
  intro q hq
  rcases List.mem_cons.mp hq with eq | mem
  · subst q
    exact h
  · exact hs q mem
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem empty : Good [] := by simp [Good]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem allRows : Good semiprimeRows :=
  (prepend (33629361,322,5799,1186705) W854.IndexedGroup0.v33629361 (prepend (36764144,332,6063,1299026) W854.IndexedGroup0.v36764144 (prepend (39826983,341,6310,1407498) W854.IndexedGroup0.v39826983 (prepend (51187403,371,7154,1787581) W854.IndexedGroup0.v51187403 (prepend (102819660,468,10140,3433582) W854.IndexedGroup0.v102819660 (prepend (109391712,478,10459,3674696) W854.IndexedGroup0.v109391712 (prepend (115796436,487,10760,3868708) W854.IndexedGroup0.v115796436 (prepend (118537034,491,10887,3947681) W854.IndexedGroup0.v118537034 (prepend (122010216,495,11045,4074669) W854.IndexedGroup1.v122010216 (prepend (128023152,503,11314,4249849) W854.IndexedGroup1.v128023152 (prepend (132752131,510,11521,4399130) W854.IndexedGroup1.v132752131 (prepend (139423848,518,11807,4641586) W854.IndexedGroup1.v139423848 (prepend (144796056,525,12033,4788926) W854.IndexedGroup1.v144796056 (prepend (149950950,531,12245,4975531) W854.IndexedGroup1.v149950950 (prepend (154883688,537,12445,5154720) W854.IndexedGroup1.v154883688 (prepend (159591588,542,12632,5300397) W854.IndexedGroup1.v159591588 (prepend (168357858,552,12975,5591950) W854.IndexedGroup2.v168357858 (prepend (172424328,556,13131,5739267) W854.IndexedGroup2.v172424328 (prepend (176289900,560,13277,5852306) W854.IndexedGroup2.v176289900 (prepend (179957220,564,13414,5957414) W854.IndexedGroup2.v179957220 (prepend (183436296,568,13543,6083393) W854.IndexedGroup2.v183436296 (prepend (186720288,571,13664,6145706) W854.IndexedGroup2.v186720288 (prepend (189831444,574,13777,6257556) W854.IndexedGroup2.v189831444 (prepend (195537822,580,13983,6433865) W854.IndexedGroup2.v195537822 (prepend (198152034,582,14076,6527947) W854.IndexedGroup3.v198152034 (prepend (249968470,629,15810,8123044) W854.IndexedGroup3.v249968470 (prepend (264129227,641,16252,8555069) W854.IndexedGroup3.v264129227 (prepend (278020431,652,16673,8973232) W854.IndexedGroup3.v278020431 (prepend (291614703,663,17076,9340340) W854.IndexedGroup3.v291614703 (prepend (304876969,673,17460,9765788) W854.IndexedGroup3.v304876969 (prepend (317792219,682,17826,10177278) W854.IndexedGroup3.v317792219 (prepend (330342688,691,18175,10535412) W854.IndexedGroup3.v330342688 (prepend (342505158,699,18506,10957672) W854.IndexedGroup4.v342505158 (prepend (354277140,707,18822,11325655) W854.IndexedGroup4.v354277140 (prepend (365648279,715,19121,11678689) W854.IndexedGroup4.v365648279 (prepend (376611773,722,19406,12016030) W854.IndexedGroup4.v376611773 (prepend (387169636,728,19676,12338155) W854.IndexedGroup4.v387169636 (prepend (397326352,735,19933,12645566) W854.IndexedGroup4.v397326352 (prepend (407074454,741,20176,12937161) W854.IndexedGroup4.v407074454 (prepend (416426311,746,20406,13214315) W854.IndexedGroup4.v416426311 (prepend (425382132,752,20624,13476571) W854.IndexedGroup5.v425382132 (prepend (433951892,757,20831,13724799) W854.IndexedGroup5.v433951892 (prepend (442136883,761,21027,13958251) W854.IndexedGroup5.v442136883 (prepend (449957074,766,21212,14226355) W854.IndexedGroup5.v449957074 (prepend (457419172,770,21387,14433954) W854.IndexedGroup5.v457419172 (prepend (464532012,774,21553,14628674) W854.IndexedGroup5.v464532012 (prepend (471306557,778,21709,14860205) W854.IndexedGroup5.v471306557 (prepend (477756544,781,21857,15081155) W854.IndexedGroup5.v477756544 (prepend (483887331,785,21997,15291153) W854.IndexedGroup6.v483887331 (prepend (489716949,788,22129,15440369) W854.IndexedGroup6.v489716949 (prepend (495253264,791,22254,15629760) W854.IndexedGroup6.v495253264 (prepend (500510450,793,22372,15809687) W854.IndexedGroup6.v500510450 (prepend (505498615,796,22483,15980920) W854.IndexedGroup6.v505498615 (prepend (510218937,799,22588,16090733) W854.IndexedGroup6.v510218937 (prepend (514690397,801,22686,16243918) W854.IndexedGroup6.v514690397 (prepend (518919911,803,22779,16388436) W854.IndexedGroup6.v518919911 (prepend (522929443,805,22867,16525681) W854.IndexedGroup7.v522929443 (prepend (526723610,807,22950,16655671) W854.IndexedGroup7.v526723610 (prepend (530314458,809,23028,16725408) W854.IndexedGroup7.v530314458 (prepend (533714679,811,23102,16788484) W854.IndexedGroup7.v533714679 (prepend (536927180,812,23171,16897754) W854.IndexedGroup7.v536927180 (prepend (539968529,814,23237,17001485) W854.IndexedGroup7.v539968529 (prepend (542842602,815,23298,17099740) W854.IndexedGroup7.v542842602 (prepend (545554662,817,23357,17192402) W854.IndexedGroup7.v545554662 empty))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem allPairs : SemiprimeAnchors := by
  intro x y z s h
  exact allRows (x,y,z,s) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem exactAnchors : W854.Hybrid.AnchorCounts := all64 allPairs
end W854.IndexedAssembly

#print axioms W854.IndexedAssembly.exactAnchors
