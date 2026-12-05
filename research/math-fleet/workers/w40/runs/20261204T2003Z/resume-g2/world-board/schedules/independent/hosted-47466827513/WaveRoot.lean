import BoundaryInitial
import BoundaryFinal
import RowAudit
import WaveTransfer0
import WaveTransfer1
import WaveTransfer2
import WaveTransfer3
import WaveTransfer4
import WaveTransfer5
import WaveTransfer6
import WaveTransfer7
import WaveTransfer8
import WaveTransfer9
import WaveTransfer10
import WaveTransfer11
import WaveTransfer12
import WaveTransfer13
import WaveTransfer14
import WaveTransfer15
import WaveTransfer16
import WaveTransfer17
import WaveTransfer18
import WaveTransfer19
import WaveTransfer20
import WaveTransfer21
namespace W40BoundPairs
set_option maxRecDepth 131072
set_option maxHeartbeats 10000000
open W40PackedBoard W40SharedWorlds W40Joint W40Coloring W40Reflection W40PairData W40FullPairs
def Passed := ∀ (i : Nat), i < 1899 → ∀ {h : Coloring}, Holds h (cube (left (record i))) →
  Holds (mirror h) (cube (right (record i))) → Target h

theorem pair_target {i : Nat} (lower : i<1899) (passed : Passed) {h : Coloring}
    (a : Holds h (cube (left (record i)))) (b : Holds (mirror h) (cube (right (record i)))) : Target h :=
  passed i lower a b

private theorem maskBit {width bit : Nat} (inside : bit < width) :
    ((1 <<< width)-1 : Nat).testBit bit = true := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using inside

theorem solved : Passed := by
  intro i lo h a b pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro no
  let v := fun n => W40Rules.atomValue h (W40GuardedRows.decode n)
  have rules : ∀ j, modelsClause v (read j) := tableModels audited pk no (W40Rules.fixedUnits_hold c1 c2 c3 c4)
  have mem : regionAt i ∈ members := List.mem_map.mpr ⟨i,List.mem_range.mpr lo,rfl⟩
  have assignment : holds v (regionAt i) := W40SharedGeometry.compatible _ a b
  obtain ⟨world,_,inside,fit⟩ := select_world members mem assignment 0
  have initial := W40BoundarySource.good v world fit
  have next0 := WaveTransfer0.transfer rules initial
  have next1 := WaveTransfer1.transfer rules next0
  have next2 := WaveTransfer2.transfer rules next1
  have next3 := WaveTransfer3.transfer rules next2
  have next4 := WaveTransfer4.transfer rules next3
  have next5 := WaveTransfer5.transfer rules next4
  have next6 := WaveTransfer6.transfer rules next5
  have next7 := WaveTransfer7.transfer rules next6
  have next8 := WaveTransfer8.transfer rules next7
  have next9 := WaveTransfer9.transfer rules next8
  have next10 := WaveTransfer10.transfer rules next9
  have next11 := WaveTransfer11.transfer rules next10
  have next12 := WaveTransfer12.transfer rules next11
  have next13 := WaveTransfer13.transfer rules next12
  have next14 := WaveTransfer14.transfer rules next13
  have next15 := WaveTransfer15.transfer rules next14
  have next16 := WaveTransfer16.transfer rules next15
  have next17 := WaveTransfer17.transfer rules next16
  have next18 := WaveTransfer18.transfer rules next17
  have next19 := WaveTransfer19.transfer rules next18
  have next20 := WaveTransfer20.transfer rules next19
  have next21 := WaveTransfer21.transfer rules next20
  have clear := conflicts_clear next21 1040
  rw [W40BoundarySink.conflicts.down] at clear
  have bound : world < 17329 := by simpa only [Nat.zero_add,W40TrieGlobalInitial.width] using inside
  have bit := maskBit bound
  simp only [bit] at clear
  exact Bool.noConfusion clear
end W40BoundPairs
#print axioms W40BoundPairs.solved

namespace W40BoundCover
open W40Coloring W40Reflection W40PairData W40FullPairs

private def tip : Plan := .leaf false
set_option maxRecDepth 16384 in
def tree : Plan := (.split (12,13,14) (.split (10,11,12) (.split (0,1,2) (.split (13,14,15) (.split (7,8,10) (.split (0,1,3) tip (.split (8,10,12) tip (.split (1,3,4) tip tip))) (.split (3,4,7) tip tip)) (.split (11,13,14) (.split (8,9,11) (.split (7,8,10) (.split (9,11,12) tip (.split (2,3,4) (.split (6,8,10) tip tip) tip)) (.split (2,3,4) tip tip)) tip) (.split (2,3,4) (.split (6,8,11) tip (.split (5,7,8) tip tip)) (.split (1,2,3) tip tip)))) (.split (5,7,8) (.split (13,14,15) (.split (1,2,3) tip tip) (.split (10,11,15) (.split (11,13,14) (.split (8,9,11) (.split (5,8,10) tip tip) tip) (.split (7,8,10) tip (.split (1,2,3) tip tip))) tip)) (.split (8,9,12) (.split (5,6,9) (.split (11,13,14) (.split (9,11,13) tip (.split (1,2,3) tip tip)) (.split (13,14,15) tip (.split (7,8,10) tip tip))) (.split (1,2,5) (.split (4,5,6) tip (.split (13,14,15) tip tip)) (.split (7,8,10) (.split (13,14,15) tip tip) tip))) tip))) (.split (0,1,2) (.split (13,14,15) (.split (2,3,4) tip tip) (.split (8,9,12) (.split (1,2,6) tip (.split (9,10,11) (.split (2,3,4) (.split (8,11,12) tip (.split (9,10,13) tip tip)) (.split (3,4,5) (.split (1,2,3) tip (.split (4,6,7) tip tip)) tip)) (.split (2,3,4) (.split (7,8,10) (.split (8,10,11) tip tip) tip) (.split (7,8,10) tip tip)))) tip)) (.split (8,9,12) (.split (9,10,11) (.split (13,14,15) (.split (1,2,3) tip tip) (.split (7,8,11) (.split (6,9,10) (.split (1,2,3) tip tip) (.split (9,10,13) tip tip)) (.split (8,11,12) (.split (6,9,11) tip (.split (1,2,3) tip tip)) tip))) (.split (11,12,13) (.split (7,8,10) (.split (1,2,3) (.split (3,4,5) tip tip) tip) tip) (.split (7,8,10) tip tip))) tip))) (.split (6,9,11) (.split (13,14,15) (.split (8,9,12) (.split (11,12,13) (.split (11,13,14) (.split (0,1,2) (.split (3,4,5) tip tip) (.split (1,2,4) (.split (10,12,13) tip tip) tip)) (.split (0,1,2) (.split (7,8,11) (.split (2,3,4) (.split (1,2,4) tip (.split (12,14,15) tip tip)) (.split (1,2,3) tip tip)) (.split (1,2,3) tip (.split (3,5,6) tip (.split (0,1,3) tip tip)))) (.split (7,8,11) (.split (1,2,3) (.split (8,10,11) (.split (8,11,13) tip tip) tip) tip) (.split (7,8,10) tip (.split (6,9,10) tip tip))))) (.split (7,8,10) (.split (8,10,11) tip (.split (8,10,12) tip (.split (1,2,3) tip tip))) (.split (9,10,11) tip tip))) tip) (.split (0,1,2) (.split (9,12,13) (.split (2,3,4) (.split (11,13,14) tip tip) (.split (1,2,3) tip tip)) tip) (.split (9,10,12) tip (.split (6,9,12) (.split (7,8,10) (.split (2,3,4) tip tip) tip) (.split (5,6,9) tip tip))))) (.split (13,14,15) (.split (0,1,2) (.split (8,9,11) (.split (9,11,12) (.split (6,10,11) tip (.split (2,3,4) (.split (9,11,14) tip tip) tip)) (.split (5,7,8) (.split (5,7,9) (.split (12,14,15) tip tip) (.split (2,3,4) tip tip)) (.split (9,10,11) tip tip))) (.split (2,3,4) tip tip)) (.split (1,2,3) (.split (11,12,13) (.split (8,9,11) (.split (2,3,6) tip (.split (5,7,8) (.split (1,3,4) tip (.split (1,2,4) tip tip)) (.split (5,6,9) (.split (11,13,14) tip tip) tip))) tip) (.split (6,10,11) tip (.split (6,9,10) tip (.split (4,7,8) tip tip)))) (.split (2,3,5) (.split (7,9,10) (.split (3,6,9) tip tip) tip) tip))) (.split (9,10,12) tip (.split (0,1,2) (.split (11,12,13) (.split (9,11,13) tip (.split (7,8,10) tip tip)) tip) (.split (2,4,6) tip (.split (8,9,11) (.split (4,7,8) (.split (6,9,10) tip tip) tip) tip)))))))
set_option maxRecDepth 16384 in
theorem emptyTree : Needed Target tree [] := ⟨⟨⟨⟨⟨⟨True.intro,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩,⟨True.intro,True.intro⟩⟩,⟨⟨⟨⟨True.intro,⟨⟨True.intro,True.intro⟩,True.intro⟩⟩,⟨True.intro,True.intro⟩⟩,True.intro⟩,⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,⟨True.intro,True.intro⟩⟩⟩⟩,⟨⟨⟨True.intro,True.intro⟩,⟨⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩,True.intro⟩⟩,⟨⟨⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩,⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,⟨⟨True.intro,True.intro⟩,True.intro⟩⟩⟩,True.intro⟩⟩⟩,⟨⟨⟨True.intro,True.intro⟩,⟨⟨True.intro,⟨⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,True.intro⟩⟩,⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,⟨True.intro,True.intro⟩⟩⟩⟩,True.intro⟩⟩,⟨⟨⟨⟨True.intro,True.intro⟩,⟨⟨⟨True.intro,True.intro⟩,⟨True.intro,True.intro⟩⟩,⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,True.intro⟩⟩⟩,⟨⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,True.intro⟩,⟨True.intro,True.intro⟩⟩⟩,True.intro⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨True.intro,True.intro⟩,⟨⟨True.intro,True.intro⟩,True.intro⟩⟩,⟨⟨⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,⟨True.intro,True.intro⟩⟩,⟨True.intro,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩⟩,⟨⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,True.intro⟩,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩⟩⟩,⟨⟨True.intro,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩,⟨True.intro,True.intro⟩⟩⟩,True.intro⟩,⟨⟨⟨⟨True.intro,True.intro⟩,⟨True.intro,True.intro⟩⟩,True.intro⟩,⟨True.intro,⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,⟨True.intro,True.intro⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨True.intro,⟨⟨True.intro,True.intro⟩,True.intro⟩⟩,⟨⟨⟨True.intro,True.intro⟩,⟨True.intro,True.intro⟩⟩,⟨True.intro,True.intro⟩⟩⟩,⟨True.intro,True.intro⟩⟩,⟨⟨⟨⟨True.intro,⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,⟨⟨True.intro,True.intro⟩,True.intro⟩⟩⟩,True.intro⟩,⟨True.intro,⟨True.intro,⟨True.intro,True.intro⟩⟩⟩⟩,⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,True.intro⟩⟩⟩,⟨True.intro,⟨⟨⟨True.intro,⟨True.intro,True.intro⟩⟩,True.intro⟩,⟨True.intro,⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,True.intro⟩⟩⟩⟩⟩⟩⟩
def routes : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xc36190b8541a0b0481c09e6f27539dcae471b81bedd6e36db2d66ab51a4d067b399acb64b215cac55aa14e9f4f26d2e964aa49228f472311489441bcdc6d32180b457229086e341889c461a07800,0,0,0,0,0,0,0,0xc9649219047639168ac421b0c85c2a0b0480c01fefd7e3edf4dd6e36db2d666b2590c5623057cb75b27d3c994c25d2c9246a29128841200fe7e32188c2572a950843d1e0e86e31148a0461a0b844,0,0,0x3138941e07027fbe5f0f3793b1d6e973b99cae471b89c2d56a34da0cf6732d8ec65f2f568ae562ad50a752a6d2a9147a390e803f9f8de6e369a4b4512491468270d088,0,0,0,0,0,0,0,0,0xc9e4d239147e3d1a8cc4e250f7f3e5f0f77b3b1d4e67137d7cbd5d2e168ae562ad007f3f1f4f46f371b4d048138c2,0,0,0,0x30b854220d03813cdd4e772b91c0dd6db59aad46934196c9572b156a74fa7936974b255228f472311489441bcda6430168ae45210dc6831138ea,0x321904522101803f5f8fb7d3c18ac460add329841188aa541e8f074291411c,0xc0600fe7ebf1f6fa62b1182be4ca6104803f9f8c4552a0f4783a14936,0,0,0,0,0,0,0,0x189c49fef97c3b1d6e9733898ec65f2f568ae562ad4a87401fcfc6f371b4d2512494e,0,0,0x60f03813cde4eb73b95c8e370b55a8d36833d9ccb572b156a853a95369548a3d1c6f371b4b4451a16b,0,0,0x19348e451f8f46a33138943dfcf97c3ddecec75399c4de5f2e970b4572b156803f9f8fa7a379b8da682418e,0,0,0x1904522101803f9f8fb7d3c182be5b2653082401fcfc622a9507a3c1d1b3,0,0xc864114883f9f6fa7831588c15f2d9329841200fe7e31154a83d1e1cc,0x643208a441fcfb7d3c18ac460af96c994c209007f3f188aa541e9e4,0,0,0,0,0x64f2691c8a3f1e8d466271287bf9f2f87bbd9d8ea73389bebe5eae970b4572b156803f9f8fa7a379b8da68241fb,0,0,0xc1a0702793a9cee57238dbcd56a349a0cf6732d5cac5429d369147a38dc5a22a22,0,0,0x61b0c85c2a110582371accd4fa7924643023e,0x2c84622912882ba4d,0,0,0,0,0,0,0,0x592c846a2912882ba53,0,0,0xc9649219045a2b1080c01fafc7dbe98ac460add6c994c208c4552a25a,0x603007fbf5f8fb7d31588c15f2653082401fcfc622aa72,0,0x627127fbe5f0ec75ba5cce263b197cbd5a2b958ab52a1d007f3f1bcdc6d34a85,0,0,0xc1e070279bc9cee57238dc2d56a34da0cf6732d5cac55aa14ea54da55228f471bcdc6d2d2a0,0,0,0,0,0,0x2ea7338968ae562acde6e342c0,0x17f3ddecbe5d200fe7e3d2ca,0xc86291080c01fcfd7dbe9e0c15f2d9329841200fe7e312d3,0,0xc9e47228fc7a351989c4a1eec75399c4de5eae168ae562acfa6d342e7,0,0,0,0x186c32170a82c11badc6db65accd4fa792e96492ff,0x2c964231148944310,0,0,0,0x186c32170a834160903813cde4ea73b8dbedb6b355a8d26833996c9642b9569f4da592a9248a3d1c8a44a20de6e36b16,0xc1a070272b91c0df6eb71b2d56a349a0cf66b2d92c85429d36974aa49228f47231146f3733f,0x18340e04f3793a9cee36fb75b8d96ab51a4d067b3596c9642b9569b4ba55249147a39188a37b5f,0,0,0,0,0,0,0,0,0,0,0xc7638dd6e3659a9749380,0,0,0xc36190b8541608db6b27d3c9649388,0x192c923b1c8b455fedd6e3659ac96431588c15f2dd6c994c25d248d45209007f3f394,0xc96491d8e45a2aff6eb71b2cd64b218ac460af96eb64ca612e9246a2904803fbb1,0xc96491d8e45a2b017fbf5f8dd6e3659ac9643057cb75b2653097492351482403cd,0,0x64b2490c822d158840600ff7ebf1f6fa62b1182be5bad93298413e9,0,0,0,0,0x2c964235148944400,0xc4e24f97c3b1d6e9733898ec65a2b958ab52c06,0x62712763add2e67131d8cbd5a2b958ab52c16,0x627127fbe5f0ec75ba5cce263b197cbd5a2b958ab52c25,0,0x5d6e6712d15cac55c38,0xbfd8ec65f43f,0x307813cde4eb73b95c8e370b4da0cf6732d5cac55aa14ea54da55228f47443,0x30781bcde4eb73b95c8e370b55a8d067b3996ae562ad50a752a6d2a9147c5d,0,0x30781c09e6f275b9dcae471b85aad469b419ece65ab156a853a95369548c77,0x19347e3d1a89c4a1efe7cbe1eef6763797cba5c491,0,0,0x183c0e04f3793adcee36ab51a6d067b3996ae562ad4a9b4aca2,0xc8e451f8f466271287be5f0ec75399c4de5c2d15cac55cb7,0xbf9eef675399c4be5d2d15cac55ccb,0x643148840600fe7ebedf4f060af96c994c4d7,0x3218a44203007f3f5f6fa783057cb64cce6,0,0x30679bc9d4e57238dc0df6ab51a4d067b3996ae562ad50a74dcf4,0,0,0x32791c8a3f1e8d4661eec75399c4de5eae168ae5650a,0x32791c8a3f1e8d466271287ba9ccbd5c2d15cac55d1c,0,0,0,0,0,0x3038133996c96452e,0,0x18340e04f27539dcae471b79aad4693419ece65ab958a853d34,0x30681c09cae46f355a8d26833d9ccb54549,0,0,0x6170a8441a06f37539dbadb6b355a8d065b255cac55d57,0x6170a8441a06f37539dcae470359aad46832d92ae5656a,0,0x185c2a110679ba9cee572381badb6b349a0c95757d,0,0,0,0,0,0x6170a84375b6d664d8e,0,0x64b248b44200ff7ebf1f6fa62b117cb75b595,0x3259245a21007fbf5f8fb7d31588be5bda4,0xc36190b8541608db6b5b2,0,0x31d8e375b8d966dba,0,0,0xc36190b8536dacc9645c0,0x3259247639168ac05fefd7e375b8d966b2590c15f5c8,0,0,0x301803fdfafc7dbe98ac460dda,0,0,0x64b2490c822d158840600fd7e3edf4c5625e4,0x3259248641168ac4203007ebf1f6fa62df3,0x2c964601,0x2c964603,0x627127fbe5f0ec74e05,0x313893fdf2f8763add2e67160c,0,0x60f03813cde4eb73b95c8e370b419ece65e16,0,0x5fcf77b625,0xc1e070272b91c2d56a34da0cf67628,0x60f0381395c8e16ab51a6d067e34,0x1833cde4ea72b91c6e06fb55a8d26863f,0,0x60cf3793a9cae47037daad46964c,0x30381657,0x30681c09cae471b81bed56a659,0x18340e04e57238dc0df6ae63,0x193c9a47228fc7a351989c4a1ef97c3b1d4e26fe6c,0,0,0x5fcf77b67d,0,0x647228fc7a33138943df2f8763a9cce26fe80,0x5fcf77b68f,0x2fe7bbd9d4e671692,0x182c11cae470698,0x30d8642e15066fe9d,0x1833c9d4e771ea3,0x303816a8,0x6170a846aa,0xc1a06e5726ad,0xc1a0702793a9cee5726b1,0x60d03813c9d4e772eb9,0,0xc0de6ea73ec0,0,0,0x30b854220cf3756c4,0x1816ca,0x30d8642e1505826cb,0,0,0,0,0,0x306816d1,0x60d0279ed3,0,0,0x31d8e6d6,0x31d8e6d8,0x30d8642e1505826da,0x30d8642e1505826e0,0x192c9243208b4562101803f5f8fb7d6e6,0xc9649219045a2b1080c01fafc7def3,0x649219045a2b1080c01fefd7e6ff,0x32590c822d158840600ff7ef0a,0x31d8e714,0x3259245a2b017ff16,0x192c9243208b45621018071c,0x180f25,0x30381726,0x181f28,0x64d1f8f46a271287f29,0x64d1f8f46a271287f30,0x183737,0,0,0,0x64f2691c8a3f1e8d466271287f38,0x64f2691c8a3f1e8d466271287f43,0xc9e4d1f8f46a271287f4e,0xc9e4d1f8f46a271287f56,0,0,0,0,0,0,0,0,0x192c9243208b75e,0,0,0,0,0,0,0,0,0,0x6492190763,0x32590f66,0,0,0x32592768,0x192f6a,0,0]
def nodes0 : List Nat := [58,98,152,153,60,61,146,260,261,205]
def nodes1 : List Nat := [150,151,55,100,158,159,96,97,72,73]
def nodes2 : List Nat := [228,229,167,168,224,225,69,174,234,235]
def nodes3 : List Nat := [180,242,243,172,230,231,226,227,171,39]
def nodes4 : List Nat := [40,41,66,214,266,267,264,284,285,217]
def nodes5 : List Nat := [268,269,219,220,221,35,104,105,210,211]
def nodes6 : List Nat := [212,213,208,262,263,155,222,223,165,109]
def nodes7 : List Nat := [110,111,15,182,183,248,249,189,272,288]
def nodes8 : List Nat := [289,276,277,240,278,292,293,286,287,271]
def nodes9 : List Nat := [233,236,274,275,128,190,254,255,126,127]
def nodes10 : List Nat := [23,136,137,140,141,49,52,206,207,149]
def nodes11 : List Nat := [142,143,130,250,251,193,252,253,256,257]
def nodes12 : List Nat := [196,197,84,85,184,282,294,295,290,291]
def nodes13 : List Nat := [281,125,122,186,246,247,198,199,135,81]
def nodes14 : List Nat := [26,138,200,201,87,90,258,259,203,145]
def nodes := (((nodes0 ++ (nodes1 ++ nodes2)) ++ ((nodes3 ++ nodes4) ++ (nodes5 ++ nodes6))) ++ (((nodes7 ++ nodes8) ++ (nodes9 ++ nodes10)) ++ ((nodes11 ++ nodes12) ++ (nodes13 ++ nodes14))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def paths : PLift (dropped tree [] = nodes.map cube) := ⟨by decide +kernel⟩

def loc (a b : Nat) : Nat :=
  let lo := min a b
  let hi := max a b
  let r := (routes[lo]?).getD 0
  r%2048+(unpack 9 (r>>>11)).idxOf hi

def matched (n m : Nat) : Bool :=
  let i := loc n m
  let e := record i
  decide (i < 1899) && ((left e == n && right e == m) || (left e == m && right e == n))

def ruled (n m : Nat) : Bool := incompatible (cube n) (cube m) || matched n m

theorem matched_target {n m : Nat} (ok : matched n m = true) (passes : W40BoundPairs.Passed) {h : Coloring}
    (p : Holds h (cube n)) (q : Holds (mirror h) (cube m)) : Target h := by
  obtain ⟨lo,sg⟩ := Bool.and_eq_true_iff.mp ok
  have valid : loc n m < 1899 := of_decide_eq_true lo
  rcases Bool.or_eq_true_iff.mp sg with dir | rev
  · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp dir
    have l : left (record (loc n m)) = n := eq_of_beq hl
    have r : right (record (loc n m)) = m := eq_of_beq hr
    exact W40BoundPairs.pair_target valid passes (l.symm ▸ p) (r.symm ▸ q)
  · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp rev
    have l : left (record (loc n m)) = m := eq_of_beq hl
    have r : right (record (loc n m)) = n := eq_of_beq hr
    apply target_mirror h
    apply W40BoundPairs.pair_target valid passes (l.symm ▸ q)
    rw [r,mirror_twice]
    exact p

def symbols : Array Nat := #[36,7135,37,7134,38,6623,39,6622,138,5503,139,5502,582,6589,583,6588,584,6077,585,6076,586,5565,587,5564,588,5053,589,5052,616,6045,617,6044,652,4989,653,4988,1128,6043,1129,6042,1130,5531,1131,5530,1132,5019,1133,5018,1164,4987,1165,4986,1166,4475,1167,4474,1196,4955,1197,4954,1674,5497,1675,5496,1676,4985,1677,4984,1678,4473,1679,4472,1708,4953,1709,4952,1710,4441,1711,4440,1742,4409,1743,4408,1746,3385,1747,3384,2220,4951,2221,4950,2222,4439,2223,4438,2226,3415,2227,3414,2254,4407,2255,4406,2258,3383,2259,3382,2288,3863,2289,3862,2290,3351,2291,3350,2768,3893,2769,3892,2770,3381,2771,3380,2800,3861,2801,3860,2802,3349,2803,3348,2804,2837,2805,2836]
def directMasks : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x800008000000000002001,0,0,0,0,0,0,0,0x200000800000000000000008002,0,0,0x800000002000000000000008008,0,0,0,0,0,0,0,0,0x80000800000000000200c,0,0,0,0x10000000000800002000000000002001,0x8000004000002006,0x8000001000002006,0,0,0,0,0,0,0,0x20000000000000080000000800c,0,0,0x200000002000000000000008009,0,0,0x8000000000200000000002200c,0,0,0x20000000000000002000000000002046,0,0x80000000000000402000000000002006,0x80000000000000102000000000002006,0,0,0,0,0x20000800000000400200c,0,0,0x40000000000000002000000000002809,0,0,0x40000000000000002000000000006003,0x40000000000000002000000000003003,0,0,0,0,0,0,0,0x800000000000000010000009003,0,0,0x880000000000000004000008006,0x880000000000000001000008006,0,0x80000000800000000800000800c,0,0,0x800000008000004000000008009,0,0,0,0,0,0x200000100008600c,0x200000100008300c,0x20000000000020002000000000002016,0,0x2000000000000200000400008200c,0,0,0,0x20200008000000000006003,0x20200008000000000003003,0,0,0,0x80000000080200008000002000002001,0x20000000080200008000008000002001,0x80000000080200008000008000002001,0,0,0,0,0,0,0,0,0,0,0x80200000000000000800000c003,0,0,0x88000000000000000200000c003,0x80000200020200000000008000008002,0x80000200080200000000008000008002,0x20000200200200000000008000008002,0,0x822000000020000000000008006,0,0,0,0,0x800800000000000000040000009003,0x20000000000000020400002800c,0x20000000000000020400008800c,0x80000000800000200200000800c,0,0x20000000000000020100000c00c,0x20000000000000020100000900c,0x4000200008008000000000000008009,0x1000200008008000000000000008009,0,0x880000008000001000000008009,0x2000002000000002200000000002200c,0,0,0x80000200002008000000000000008009,0x8000002000000000200000400002200c,0x8000002000000000200000100002200c,0x20000000000080002000000040002016,0x20000000000080002000000010002016,0,0x8000020200808000000000002009,0,0,0x4008000000000000200000400008200c,0x1008000000000000200000400008200c,0,0,0,0,0,0x20000000080200008000002000003001,0,0x40000080000000002000000000022209,0x60000000000000002000000000082209,0,0,0x91000000000200002000000000102001,0x11000000040200002000000000402001,0,0x14000000000200002002000000022001,0,0,0,0,0,0x14000000000200002000000000082003,0,0x200000200004000002000028006,0x200000200001000002000028006,0x82000000000000040200000c003,0,0x200080800000000000000800000c003,0,0,0x200000200000000002000038003,0x20000200800220000000008000008002,0,0,0x828000000020000001000008006,0,0,0x10000820020000080000000000008006,0x10000820080000080000000000008006,0x200800004000000000040000009003,0x200800001000000000040000009003,0x2000080000000800000800200000800c,0x8000080000000800000800200000800c,0,0x1820000008000001000000008009,0,0x2000002000000008200000100002200c,0x20000200002008000000004000008009,0x20000200002008000000001000008009,0x8200020200208000000000002009,0,0x2002000020200008000000000006009,0x2002000020200008000000000003009,0x8002000020200008200000000002009,0x8002000020200008800000000002009,0x2020020800000400100200c,0,0,0x2020000900000100100200c,0,0x8000000008020000800000400100200c,0x2000000008020000800000100100200c,0x8000000008020000800000100100200c,0x2000000008020000c000002000006001,0x20000000080200009000002000006001,0xc0000000000000002000000000086209,0xc0000000000000002000000000083209,0x31000000000200002000000000102003,0x31000000000200002000000000102009,0x2040000020000000002000000000022209,0x8040000020000000002000000000022209,0x11000000010200002000000000402003,0x11000000010200002000000000402009,0,0x2200000200000000002000089003,0x14000000000200002008000000026001,0x14000000000200002008000000023001,0x20008200000200000000002000088003,0,0,0,0x820000020000000000200008c006,0,0x34000000000200002000000000082009,0x94000000000200002000000000082009,0,0,0x800480800000000000000800000c003,0x800180800000000000000800000c003,0x200000200000000022000068003,0x200000200000000082000068003,0x828000000020000004200008006,0x828000000020000004800008006,0x440000820000000080000000000008026,0x440000820000000080000000000008086,0x2000020080028000000000800000c002,0x20000200800280000000008000009002,0x140000820000000080000004000008006,0x140000820000000080000001000008006,0x2004820000008000001000000008009,0x8004820000008000001000000008009,0x22000002000000008200000400002200c,0x82000002000000008200000400002200c,0x8800020200208000000000006009,0x8800020200208000000000003009,0x2020000c00000100100600c,0,0x2020080820000400100200c,0x2020080880000400100200c,0x2000000028020000800000400100200c,0x2000000088020000800000400100200c,0,0x220080020000000000200008c003,0x22000002000000000060000c8006,0,0x82008200000200000000002000088003,0x88008200000200000000002000088003,0x220000020000000000300008c006,0x2200000200000000003000089006,0x8200000204000000002000089006,0,0,0x1100082000000000000010200000c003,0x4000082000000000000010204000c003,0,0x4002020000c00000100100300c,0x1002020000c00000100100300c,0x220020020000002000200008c003,0x220020020000008000200008c003,0x2200000200000000006000098026,0x2200000200000000006000098086,0x1400082000000000000010200002c003,0x1400082000000000000010200008c003,0x8200000201000000002000089046,0x8200000201000000002000089016,0x4000082000000000000010201004c003,0x4000082000000000000010201001c003]
def evenBits : Nat := 0x5555555555555555555555555555555555
def direct (n : Nat) := (directMasks[n]?).getD 0
def reversed (n : Nat) :=
  let d := direct n
  ((d &&& evenBits) <<< 1) ||| ((d >>> 1) &&& evenBits)
def token (i : Nat) := W40PairData.label ((symbols[i]?).getD 0)
def opposite (k : W40Reflection.Label) : W40Reflection.Label := (turn k.1,!k.2)

def genuine (n : Nat) :=
  decide (reversed n < 2^symbols.size) &&
    (List.range symbols.size).all fun i =>
      (!((direct n).testBit i) || (cube n).contains (token i)) &&
      (!((reversed n).testBit i) || (cube n).contains (opposite (token i)))

def fast (n m : Nat) : Bool := (reversed n &&& direct m) != 0 || matched n m

theorem fast_sound {n m : Nat} (gn : genuine n = true) (gm : genuine m = true)
    (ok : fast n m = true) : ruled n m = true := by
  obtain ⟨bn,pn⟩ := Bool.and_eq_true_iff.mp gn
  obtain ⟨_,pm⟩ := Bool.and_eq_true_iff.mp gm
  rcases Bool.or_eq_true_iff.mp ok with yes | yes
  · apply Bool.or_eq_true_iff.mpr (Or.inl ?_)
    have nz : reversed n &&& direct m ≠ 0 := by simpa using yes
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero nz
    rw [Nat.testBit_and] at hi
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hi
    have bound := of_decide_eq_true bn
    have ib : i < symbols.size := by
      apply Nat.lt_of_not_ge
      intro le
      have p := Nat.pow_le_pow_right (by decide : 0 < 2) le
      have q := Nat.ge_two_pow_of_testBit ha
      omega
    have a := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pn i (List.mem_range.mpr ib))).2
    have b := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pm i (List.mem_range.mpr ib))).1
    simp only [ha,Bool.not_true,Bool.false_or] at a
    simp only [hb,Bool.not_true,Bool.false_or] at b
    exact List.any_eq_true.mpr ⟨token i,List.contains_iff_mem.mp b,a⟩
  · exact Bool.or_eq_true_iff.mpr (Or.inr yes)

def rowFast (n : Nat) := nodes.all (fast n)
private theorem joinAll {p : Nat → Bool} {a b : List Nat} (x : a.all p = true) (y : b.all p = true) : (a++b).all p = true := by rw [List.all_append,x,y]; rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g0 : PLift (nodes0.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f0 : PLift (nodes0.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g1 : PLift (nodes1.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f1 : PLift (nodes1.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g2 : PLift (nodes2.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f2 : PLift (nodes2.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g3 : PLift (nodes3.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f3 : PLift (nodes3.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g4 : PLift (nodes4.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f4 : PLift (nodes4.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g5 : PLift (nodes5.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f5 : PLift (nodes5.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g6 : PLift (nodes6.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f6 : PLift (nodes6.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g7 : PLift (nodes7.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f7 : PLift (nodes7.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g8 : PLift (nodes8.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f8 : PLift (nodes8.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g9 : PLift (nodes9.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f9 : PLift (nodes9.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g10 : PLift (nodes10.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f10 : PLift (nodes10.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g11 : PLift (nodes11.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f11 : PLift (nodes11.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g12 : PLift (nodes12.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f12 : PLift (nodes12.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g13 : PLift (nodes13.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f13 : PLift (nodes13.all rowFast = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def g14 : PLift (nodes14.all genuine = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def f14 : PLift (nodes14.all rowFast = true) := ⟨by decide +kernel⟩
theorem gAll : nodes.all genuine = true := (joinAll (joinAll (joinAll g0.down (joinAll g1.down g2.down)) (joinAll (joinAll g3.down g4.down) (joinAll g5.down g6.down))) (joinAll (joinAll (joinAll g7.down g8.down) (joinAll g9.down g10.down)) (joinAll (joinAll g11.down g12.down) (joinAll g13.down g14.down))))
theorem fAll : nodes.all rowFast = true := (joinAll (joinAll (joinAll f0.down (joinAll f1.down f2.down)) (joinAll (joinAll f3.down f4.down) (joinAll f5.down f6.down))) (joinAll (joinAll (joinAll f7.down f8.down) (joinAll f9.down f10.down)) (joinAll (joinAll f11.down f12.down) (joinAll f13.down f14.down))))
theorem all_ruled : (nodes.all fun n => nodes.all (ruled n)) = true := by
  apply List.all_eq_true.mpr
  intro n hn
  apply List.all_eq_true.mpr
  intro m hm
  exact fast_sound (List.all_eq_true.mp gAll n hn) (List.all_eq_true.mp gAll m hm)
    (List.all_eq_true.mp (List.all_eq_true.mp fAll n hn) m hm)
theorem cover (passes : W40BoundPairs.Passed) (h : Coloring) : Target h := by
  have emptyHolds (g : Coloring) : Holds g [] := by intro e he; cases he
  rcases classify h Target tree [] emptyTree (emptyHolds h) with yes | ⟨p,hp,sp⟩
  · exact yes
  rcases classify (mirror h) Target tree [] emptyTree (emptyHolds _) with yes | ⟨q,hq,sq⟩
  · exact target_mirror h yes
  rw [paths.down] at hp hq
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hp
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hq
  have r := List.all_eq_true.mp (List.all_eq_true.mp all_ruled n hn) m hm
  rcases Bool.or_eq_true_iff.mp r with bad | good
  · exact False.elim (exclude sp sq bad)
  · exact matched_target good passes sp sq

end W40BoundCover

theorem W40BoundCover.solved : ∀ h : W40Coloring.Coloring, W40Reflection.Target h := W40BoundCover.cover W40BoundPairs.solved
#print axioms W40BoundCover.solved
