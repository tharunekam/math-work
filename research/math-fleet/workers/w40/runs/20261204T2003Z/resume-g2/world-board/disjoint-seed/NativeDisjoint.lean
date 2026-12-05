import Carry
import Intervals
open W40PackedBoard W40WaveTape
def groups : List (Nat × Nat) := [(0,2),(2,2),(4,2),(6,2),(8,2),(10,2),(12,2),(14,2),(16,2),(18,3),(21,2),(23,2),(25,2),(27,3),(30,3),(33,2),(35,2),(37,3),(40,2),(42,2),(44,3),(47,1),(48,3),(51,3),(54,2),(56,2),(58,2),(60,2),(62,2),(64,2),(66,2),(68,2),(70,2),(72,2),(74,2),(76,3),(79,2),(81,2),(83,2),(85,2),(87,3),(90,2),(92,2),(94,2),(96,2),(98,2),(100,2),(102,2),(104,2),(106,3),(109,2),(111,2),(113,3),(116,2),(118,2),(120,2),(122,2),(124,2),(126,2),(128,3),(131,2),(133,2),(135,1),(136,2),(138,2),(140,2),(142,2),(144,2),(146,1),(147,1),(148,1),(149,3),(152,2),(154,1),(155,2),(157,2),(159,2),(161,2),(163,2),(165,2),(167,2),(169,2),(171,2),(173,2),(175,1),(176,2),(178,2),(180,3),(183,2),(185,2),(187,2),(189,2),(191,3),(194,2),(196,2),(198,2),(200,2),(202,2),(204,2),(206,3),(209,2),(211,3),(214,2),(216,2),(218,2),(220,3),(223,2),(225,3),(228,2),(230,2),(232,2),(234,2),(236,2),(238,3),(241,3),(244,2),(246,2),(248,2),(250,2),(252,2),(254,1),(255,2),(257,2),(259,2),(261,2),(263,2),(265,2),(267,2),(269,2),(271,3),(274,2),(276,2),(278,3),(281,2),(283,2),(285,2),(287,2),(289,2),(291,2),(293,2),(295,2),(297,2),(299,2),(301,2),(303,3),(306,2),(308,2),(310,2),(312,3),(315,2),(317,2),(319,2),(321,2),(323,2),(325,1),(326,2),(328,2),(330,2),(332,1),(333,2),(335,2),(337,2),(339,2),(341,2),(343,3),(346,2),(348,2),(350,2),(352,2),(354,2),(356,2),(358,2),(360,3),(363,2),(365,2),(367,2),(369,2),(371,3),(374,2),(376,2),(378,2),(380,2),(382,2),(384,2),(386,2),(388,2),(390,2),(392,2),(394,2),(396,2),(398,2),(400,2),(402,2),(404,2),(406,2),(408,2),(410,2),(412,2),(414,2),(416,2),(418,2),(420,2),(422,2),(424,2),(426,2),(428,2),(430,2),(432,2),(434,2),(436,2),(438,2),(440,2),(442,2),(444,2),(446,2),(448,2),(450,2),(452,2),(454,2),(456,2),(458,2),(460,2),(462,2),(464,2),(466,2),(468,2),(470,2),(472,2),(474,2),(476,2),(478,2),(480,2),(482,1),(483,2),(485,2),(487,2),(489,2),(491,2),(493,2),(495,2),(497,2),(499,3),(502,1),(503,2),(505,2),(507,2),(509,2),(511,2),(513,2),(515,2),(517,2),(519,3),(522,2),(524,2),(526,2),(528,2),(530,2),(532,2),(534,4),(538,11)]
namespace W40NativeDisjoint
open W40PackedBoard W40SharedWorlds W40Joint W40TrieSeed
def part (i n base : Nat) : Board := populate (slice i n) base ⟨17329,.empty⟩
def combine (a b : Board) : Board := ⟨17329,W40SeedUnion.join a.bits b.bits⟩
def bDisjoint0x32 : Board := part 0 32 0
def bDisjoint32x32 : Board := part 32 32 55
def bDisjoint64x32 : Board := part 64 32 184
def bDisjoint96x32 : Board := part 96 32 296
def bDisjoint128x32 : Board := part 128 32 572
def bDisjoint160x32 : Board := part 160 32 672
def bDisjoint192x32 : Board := part 192 32 755
def bDisjoint224x32 : Board := part 224 32 899
def bDisjoint256x32 : Board := part 256 32 944
def bDisjoint288x32 : Board := part 288 32 984
def bDisjoint320x32 : Board := part 320 32 1440
def bDisjoint352x32 : Board := part 352 32 1847
def bDisjoint384x32 : Board := part 384 32 1998
def bDisjoint416x32 : Board := part 416 32 2156
def bDisjoint448x32 : Board := part 448 32 2506
def bDisjoint480x32 : Board := part 480 32 2869
def bDisjoint512x32 : Board := part 512 32 3092
def bDisjoint544x32 : Board := part 544 32 3170
def bDisjoint576x32 : Board := part 576 32 3592
def bDisjoint608x32 : Board := part 608 32 4035
def bDisjoint640x32 : Board := part 640 32 4426
def bDisjoint672x32 : Board := part 672 32 4596
def bDisjoint704x32 : Board := part 704 32 4785
def bDisjoint736x32 : Board := part 736 32 5265
def bDisjoint768x32 : Board := part 768 32 5362
def bDisjoint800x32 : Board := part 800 32 5676
def bDisjoint832x32 : Board := part 832 32 5962
def bDisjoint864x32 : Board := part 864 32 6224
def bDisjoint896x32 : Board := part 896 32 6407
def bDisjoint928x32 : Board := part 928 32 6613
def bDisjoint960x32 : Board := part 960 32 6891
def bDisjoint992x32 : Board := part 992 32 7095
def bDisjoint1024x32 : Board := part 1024 32 7215
def bDisjoint1056x32 : Board := part 1056 32 7691
def bDisjoint1088x32 : Board := part 1088 32 8062
def bDisjoint1120x32 : Board := part 1120 32 8468
def bDisjoint1152x32 : Board := part 1152 32 8662
def bDisjoint1184x32 : Board := part 1184 32 8888
def bDisjoint1216x32 : Board := part 1216 32 9116
def bDisjoint1248x32 : Board := part 1248 32 9679
def bDisjoint1280x32 : Board := part 1280 32 9850
def bDisjoint1312x32 : Board := part 1312 32 10090
def bDisjoint1344x32 : Board := part 1344 32 10542
def bDisjoint1376x32 : Board := part 1376 32 10801
def bDisjoint1408x32 : Board := part 1408 32 11102
def bDisjoint1440x32 : Board := part 1440 32 11348
def bDisjoint1472x32 : Board := part 1472 32 11873
def bDisjoint1504x32 : Board := part 1504 32 12064
def bDisjoint1536x32 : Board := part 1536 32 12280
def bDisjoint1568x32 : Board := part 1568 32 12690
def bDisjoint1600x32 : Board := part 1600 32 13005
def bDisjoint1632x32 : Board := part 1632 32 13421
def bDisjoint1664x32 : Board := part 1664 32 13785
def bDisjoint1696x32 : Board := part 1696 32 14398
def bDisjoint1728x32 : Board := part 1728 32 14944
def bDisjoint1760x32 : Board := part 1760 32 15316
def bDisjoint1792x32 : Board := part 1792 32 15710
def bDisjoint1824x32 : Board := part 1824 32 16157
def bDisjoint1856x32 : Board := part 1856 32 16707
def bDisjoint1888x11 : Board := part 1888 11 17173
def bJoined0x64 : Board := combine bDisjoint0x32 bDisjoint32x32
def bJoined64x64 : Board := combine bDisjoint64x32 bDisjoint96x32
def bJoined128x64 : Board := combine bDisjoint128x32 bDisjoint160x32
def bJoined192x64 : Board := combine bDisjoint192x32 bDisjoint224x32
def bJoined256x64 : Board := combine bDisjoint256x32 bDisjoint288x32
def bJoined320x64 : Board := combine bDisjoint320x32 bDisjoint352x32
def bJoined384x64 : Board := combine bDisjoint384x32 bDisjoint416x32
def bJoined448x64 : Board := combine bDisjoint448x32 bDisjoint480x32
def bJoined512x64 : Board := combine bDisjoint512x32 bDisjoint544x32
def bJoined576x64 : Board := combine bDisjoint576x32 bDisjoint608x32
def bJoined640x64 : Board := combine bDisjoint640x32 bDisjoint672x32
def bJoined704x64 : Board := combine bDisjoint704x32 bDisjoint736x32
def bJoined768x64 : Board := combine bDisjoint768x32 bDisjoint800x32
def bJoined832x64 : Board := combine bDisjoint832x32 bDisjoint864x32
def bJoined896x64 : Board := combine bDisjoint896x32 bDisjoint928x32
def bJoined960x64 : Board := combine bDisjoint960x32 bDisjoint992x32
def bJoined1024x64 : Board := combine bDisjoint1024x32 bDisjoint1056x32
def bJoined1088x64 : Board := combine bDisjoint1088x32 bDisjoint1120x32
def bJoined1152x64 : Board := combine bDisjoint1152x32 bDisjoint1184x32
def bJoined1216x64 : Board := combine bDisjoint1216x32 bDisjoint1248x32
def bJoined1280x64 : Board := combine bDisjoint1280x32 bDisjoint1312x32
def bJoined1344x64 : Board := combine bDisjoint1344x32 bDisjoint1376x32
def bJoined1408x64 : Board := combine bDisjoint1408x32 bDisjoint1440x32
def bJoined1472x64 : Board := combine bDisjoint1472x32 bDisjoint1504x32
def bJoined1536x64 : Board := combine bDisjoint1536x32 bDisjoint1568x32
def bJoined1600x64 : Board := combine bDisjoint1600x32 bDisjoint1632x32
def bJoined1664x64 : Board := combine bDisjoint1664x32 bDisjoint1696x32
def bJoined1728x64 : Board := combine bDisjoint1728x32 bDisjoint1760x32
def bJoined1792x64 : Board := combine bDisjoint1792x32 bDisjoint1824x32
def bJoined1856x43 : Board := combine bDisjoint1856x32 bDisjoint1888x11
def bJoined0x128 : Board := combine bJoined0x64 bJoined64x64
def bJoined128x128 : Board := combine bJoined128x64 bJoined192x64
def bJoined256x128 : Board := combine bJoined256x64 bJoined320x64
def bJoined384x128 : Board := combine bJoined384x64 bJoined448x64
def bJoined512x128 : Board := combine bJoined512x64 bJoined576x64
def bJoined640x128 : Board := combine bJoined640x64 bJoined704x64
def bJoined768x128 : Board := combine bJoined768x64 bJoined832x64
def bJoined896x128 : Board := combine bJoined896x64 bJoined960x64
def bJoined1024x128 : Board := combine bJoined1024x64 bJoined1088x64
def bJoined1152x128 : Board := combine bJoined1152x64 bJoined1216x64
def bJoined1280x128 : Board := combine bJoined1280x64 bJoined1344x64
def bJoined1408x128 : Board := combine bJoined1408x64 bJoined1472x64
def bJoined1536x128 : Board := combine bJoined1536x64 bJoined1600x64
def bJoined1664x128 : Board := combine bJoined1664x64 bJoined1728x64
def bJoined1792x107 : Board := combine bJoined1792x64 bJoined1856x43
def bJoined0x256 : Board := combine bJoined0x128 bJoined128x128
def bJoined256x256 : Board := combine bJoined256x128 bJoined384x128
def bJoined512x256 : Board := combine bJoined512x128 bJoined640x128
def bJoined768x256 : Board := combine bJoined768x128 bJoined896x128
def bJoined1024x256 : Board := combine bJoined1024x128 bJoined1152x128
def bJoined1280x256 : Board := combine bJoined1280x128 bJoined1408x128
def bJoined1536x256 : Board := combine bJoined1536x128 bJoined1664x128
def bJoined0x512 : Board := combine bJoined0x256 bJoined256x256
def bJoined512x512 : Board := combine bJoined512x256 bJoined768x256
def bJoined1024x512 : Board := combine bJoined1024x256 bJoined1280x256
def bJoined1536x363 : Board := combine bJoined1536x256 bJoined1792x107
def bJoined0x1024 : Board := combine bJoined0x512 bJoined512x512
def bJoined1024x875 : Board := combine bJoined1024x512 bJoined1536x363
def bJoined0x1899 : Board := combine bJoined0x1024 bJoined1024x875
end W40NativeDisjoint

def main : IO Unit := do
  let mut visits := 0
  let mut b := W40NativeDisjoint.bJoined0x1899
  let original := W40WaveTape.initial.val
  unless (List.range 2080).all (fun k => W40MaskTrie.get b.bits k == W40MaskTrie.get original.bits k) do
    throw (IO.userError "at least one exact signed-literal column differs from the original")
  IO.println "All 2,080 signed-literal columns equal the original normalized seed."
  for (p,k) in groups do
    let rows := W40RiceTape.span p k
    visits := visits + rows.length
    b := sweep (rows.map W40Joint.read) W40WaveTape.mask b
  unless visits == 52664 && (conflicts b 1040 &&& W40WaveTape.mask) == W40WaveTape.mask do
    throw (IO.userError "geometric proof replay failed")
  IO.println s!"All 17329 original geometric worlds closed in {visits} visits and {groups.length} stages."
