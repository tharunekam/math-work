module
prelude
public import MarkedJoinGroup0
public import MarkedJoinGroup1
public import MarkedJoinGroup2
public import MarkedJoinGroup3
public import MarkedJoinGroup4
public import MarkedJoinGroup5
public import MarkedJoinGroup6
public import MarkedJoinGroup7
public import MarkedJoinGroup8
public import MarkedJoinGroup9
public import MarkedJoinGroup10
public import MarkedJoinGroup11
public import MarkedJoinGroup12
public import MarkedJoinGroup13
public import MarkedJoinGroup14
public import MarkedJoinGroup15
public import MarkedJoinGroup16
public section
namespace Erdos132.DenseProjection.MarkedJoin
set_option maxRecDepth 40000
set_option maxHeartbeats 0
@[expose] def allPieces : List Piece := [piece0,piece1,piece2,piece3,piece4,piece5,piece6,piece7,piece8,piece9,piece10,piece11,piece12,piece13,piece14,piece15,piece16,piece17,piece18,piece19,piece20,piece21,piece22,piece23,piece24,piece25,piece26,piece27,piece28,piece29,piece30,piece31,piece32,piece33,piece34,piece35,piece36,piece37,piece38,piece39,piece40,piece41,piece42,piece43,piece44,piece45,piece46,piece47,piece48,piece49,piece50,piece51,piece52,piece53,piece54,piece55,piece56,piece57,piece58,piece59,piece60,piece61,piece62,piece63,piece64,piece65,piece66,piece67,piece68,piece69,piece70,piece71,piece72,piece73,piece74,piece75,piece76,piece77,piece78,piece79,piece80,piece81,piece82,piece83,piece84,piece85,piece86,piece87,piece88,piece89,piece90,piece91,piece92,piece93,piece94,piece95,piece96,piece97,piece98,piece99,piece100,piece101,piece102,piece103,piece104,piece105,piece106,piece107,piece108,piece109,piece110,piece111,piece112,piece113,piece114,piece115,piece116,piece117,piece118,piece119,piece120,piece121,piece122,piece123,piece124,piece125,piece126,piece127,piece128,piece129,piece130,piece131,piece132,piece133,piece134,piece135,piece136,piece137,piece138,piece139,piece140,piece141,piece142,piece143,piece144,piece145,piece146,piece147,piece148,piece149,piece150,piece151,piece152,piece153,piece154,piece155,piece156,piece157,piece158,piece159,piece160,piece161,piece162,piece163,piece164,piece165,piece166,piece167,piece168,piece169,piece170,piece171,piece172,piece173,piece174,piece175,piece176,piece177,piece178,piece179,piece180,piece181,piece182,piece183,piece184,piece185,piece186,piece187,piece188,piece189,piece190,piece191,piece192,piece193,piece194,piece195,piece196,piece197]
private theorem all_checked : allPieces.all (check terminalBank)=true := by
  unfold allPieces
  simp only [List.all_cons,List.all_nil,piece0_checked,piece1_checked,piece2_checked,piece3_checked,piece4_checked,piece5_checked,piece6_checked,piece7_checked,piece8_checked,piece9_checked,piece10_checked,piece11_checked,piece12_checked,piece13_checked,piece14_checked,piece15_checked,piece16_checked,piece17_checked,piece18_checked,piece19_checked,piece20_checked,piece21_checked,piece22_checked,piece23_checked,piece24_checked,piece25_checked,piece26_checked,piece27_checked,piece28_checked,piece29_checked,piece30_checked,piece31_checked,piece32_checked,piece33_checked,piece34_checked,piece35_checked,piece36_checked,piece37_checked,piece38_checked,piece39_checked,piece40_checked,piece41_checked,piece42_checked,piece43_checked,piece44_checked,piece45_checked,piece46_checked,piece47_checked,piece48_checked,piece49_checked,piece50_checked,piece51_checked,piece52_checked,piece53_checked,piece54_checked,piece55_checked,piece56_checked,piece57_checked,piece58_checked,piece59_checked,piece60_checked,piece61_checked,piece62_checked,piece63_checked,piece64_checked,piece65_checked,piece66_checked,piece67_checked,piece68_checked,piece69_checked,piece70_checked,piece71_checked,piece72_checked,piece73_checked,piece74_checked,piece75_checked,piece76_checked,piece77_checked,piece78_checked,piece79_checked,piece80_checked,piece81_checked,piece82_checked,piece83_checked,piece84_checked,piece85_checked,piece86_checked,piece87_checked,piece88_checked,piece89_checked,piece90_checked,piece91_checked,piece92_checked,piece93_checked,piece94_checked,piece95_checked,piece96_checked,piece97_checked,piece98_checked,piece99_checked,piece100_checked,piece101_checked,piece102_checked,piece103_checked,piece104_checked,piece105_checked,piece106_checked,piece107_checked,piece108_checked,piece109_checked,piece110_checked,piece111_checked,piece112_checked,piece113_checked,piece114_checked,piece115_checked,piece116_checked,piece117_checked,piece118_checked,piece119_checked,piece120_checked,piece121_checked,piece122_checked,piece123_checked,piece124_checked,piece125_checked,piece126_checked,piece127_checked,piece128_checked,piece129_checked,piece130_checked,piece131_checked,piece132_checked,piece133_checked,piece134_checked,piece135_checked,piece136_checked,piece137_checked,piece138_checked,piece139_checked,piece140_checked,piece141_checked,piece142_checked,piece143_checked,piece144_checked,piece145_checked,piece146_checked,piece147_checked,piece148_checked,piece149_checked,piece150_checked,piece151_checked,piece152_checked,piece153_checked,piece154_checked,piece155_checked,piece156_checked,piece157_checked,piece158_checked,piece159_checked,piece160_checked,piece161_checked,piece162_checked,piece163_checked,piece164_checked,piece165_checked,piece166_checked,piece167_checked,piece168_checked,piece169_checked,piece170_checked,piece171_checked,piece172_checked,piece173_checked,piece174_checked,piece175_checked,piece176_checked,piece177_checked,piece178_checked,piece179_checked,piece180_checked,piece181_checked,piece182_checked,piece183_checked,piece184_checked,piece185_checked,piece186_checked,piece187_checked,piece188_checked,piece189_checked,piece190_checked,piece191_checked,piece192_checked,piece193_checked,piece194_checked,piece195_checked,piece196_checked,piece197_checked,Bool.true_and]

theorem exhaustive_join (s : Piece) (chart : s∈allPieces)
    (x y c : Nat) (hx : x∈s.leftRows) (hy : y∈s.rightRows) (hc : c∈lastColours s)
    (frequencies : balanced (full s x y c)) : pack (full s x y c)∈terminalBank :=
  in_bank (List.all_eq_true.mp all_checked s chart) x y c hx hy hc frequencies
end Erdos132.DenseProjection.MarkedJoin
#print axioms Erdos132.DenseProjection.MarkedJoin.exhaustive_join
