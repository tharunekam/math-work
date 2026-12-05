import HallNineGuard

namespace MO515077.HallNine

open MeetInMiddle

private theorem i4v1001 : Guard color4 ⟨1,0,0,1⟩ 0 := Guard.seed rfl

private theorem i4v0810 : Guard color4 ⟨0,8,1,0⟩ 0 := Guard.seed rfl

private theorem i4v8008 : Guard color4 ⟨8,0,0,8⟩ 0 := Guard.seed rfl

private theorem i4v0180 : Guard color4 ⟨0,1,8,0⟩ 0 := Guard.seed rfl

private theorem i4v0188 : Guard color4 ⟨0,1,8,8⟩ 0 := Guard.seed rfl

private theorem i4v0181 : Guard color4 ⟨0,1,8,1⟩ 0 := Guard.seed rfl

private theorem i4c0180_1 : Guard color4 ⟨0,1,8,0⟩ 1 :=
  Guard.branch color4 ⟨0,1,8,0⟩ 0 i4v0180 i4v1001 i4v8008 i4v0188 i4v0181

private theorem i4v0811 : Guard color4 ⟨0,8,1,1⟩ 0 := Guard.seed rfl

private theorem i4v0818 : Guard color4 ⟨0,8,1,8⟩ 0 := Guard.seed rfl

private theorem i4c0810_1 : Guard color4 ⟨0,8,1,0⟩ 1 :=
  Guard.branch color4 ⟨0,8,1,0⟩ 0 i4v0810 i4v8008 i4v1001 i4v0811 i4v0818

private theorem i4v8808 : Guard color4 ⟨8,8,0,8⟩ 0 := Guard.seed rfl

private theorem i4v8180 : Guard color4 ⟨8,1,8,0⟩ 0 := Guard.seed rfl

private theorem i4v1810 : Guard color4 ⟨1,8,1,0⟩ 0 := Guard.seed rfl

private theorem i4v8708 : Guard color4 ⟨8,7,0,8⟩ 0 := Guard.seed rfl

private theorem i4c8808_1 : Guard color4 ⟨8,8,0,8⟩ 1 :=
  Guard.branch color4 ⟨8,8,0,8⟩ 0 i4v8808 i4v8180 i4v1810 i4v8708 i4v8008

private theorem i4v8108 : Guard color4 ⟨8,1,0,8⟩ 0 := Guard.seed rfl

private theorem i4v1180 : Guard color4 ⟨1,1,8,0⟩ 0 := Guard.seed rfl

private theorem i4v8810 : Guard color4 ⟨8,8,1,0⟩ 0 := Guard.seed rfl

private theorem i4v8208 : Guard color4 ⟨8,2,0,8⟩ 0 := Guard.seed rfl

private theorem i4c8108_1 : Guard color4 ⟨8,1,0,8⟩ 1 :=
  Guard.branch color4 ⟨8,1,0,8⟩ 0 i4v8108 i4v1180 i4v8810 i4v8008 i4v8208

private theorem i4c8008_2 : Guard color4 ⟨8,0,0,8⟩ 2 :=
  Guard.branch color4 ⟨8,0,0,8⟩ 1 i4v8008 i4c0180_1 i4c0810_1 i4c8808_1 i4c8108_1

private theorem i4v1101 : Guard color4 ⟨1,1,0,1⟩ 0 := Guard.seed rfl

private theorem i4v1201 : Guard color4 ⟨1,2,0,1⟩ 0 := Guard.seed rfl

private theorem i4c1101_1 : Guard color4 ⟨1,1,0,1⟩ 1 :=
  Guard.branch color4 ⟨1,1,0,1⟩ 0 i4v1101 i4v1810 i4v8180 i4v1201 i4v1001

private theorem i4v1801 : Guard color4 ⟨1,8,0,1⟩ 0 := Guard.seed rfl

private theorem i4v1701 : Guard color4 ⟨1,7,0,1⟩ 0 := Guard.seed rfl

private theorem i4c1801_1 : Guard color4 ⟨1,8,0,1⟩ 1 :=
  Guard.branch color4 ⟨1,8,0,1⟩ 0 i4v1801 i4v8810 i4v1180 i4v1001 i4v1701

private theorem i4c1001_2 : Guard color4 ⟨1,0,0,1⟩ 2 :=
  Guard.branch color4 ⟨1,0,0,1⟩ 1 i4v1001 i4c0810_1 i4c0180_1 i4c1101_1 i4c1801_1

private theorem i4v8018 : Guard color4 ⟨8,0,1,8⟩ 0 := Guard.seed rfl

private theorem i4v8117 : Guard color4 ⟨8,1,1,7⟩ 0 := Guard.seed rfl

private theorem i4c8018_1 : Guard color4 ⟨8,0,1,8⟩ 1 :=
  Guard.branch color4 ⟨8,0,1,8⟩ 0 i4v8018 i4v0188 i4v0811 i4v8810 i4v8117

private theorem i4v1081 : Guard color4 ⟨1,0,8,1⟩ 0 := Guard.seed rfl

private theorem i4v1882 : Guard color4 ⟨1,8,8,2⟩ 0 := Guard.seed rfl

private theorem i4c1081_1 : Guard color4 ⟨1,0,8,1⟩ 1 :=
  Guard.branch color4 ⟨1,0,8,1⟩ 0 i4v1081 i4v0811 i4v0188 i4v1180 i4v1882

private theorem i4v0812 : Guard color4 ⟨0,8,1,2⟩ 0 := Guard.seed rfl

private theorem i4v8028 : Guard color4 ⟨8,0,2,8⟩ 0 := Guard.seed rfl

private theorem i4v1071 : Guard color4 ⟨1,0,7,1⟩ 0 := Guard.seed rfl

private theorem i4v0813 : Guard color4 ⟨0,8,1,3⟩ 0 := Guard.seed rfl

private theorem i4c0812_1 : Guard color4 ⟨0,8,1,2⟩ 1 :=
  Guard.branch color4 ⟨0,8,1,2⟩ 0 i4v0812 i4v8028 i4v1071 i4v0813 i4v0811

private theorem i4c0811_2 : Guard color4 ⟨0,8,1,1⟩ 2 :=
  Guard.branch color4 ⟨0,8,1,1⟩ 1 i4v0811 i4c8018_1 i4c1081_1 i4c0812_1 i4c0810_1

private theorem i4v8088 : Guard color4 ⟨8,0,8,8⟩ 0 := Guard.seed rfl

private theorem i4v8887 : Guard color4 ⟨8,8,8,7⟩ 0 := Guard.seed rfl

private theorem i4c8088_1 : Guard color4 ⟨8,0,8,8⟩ 1 :=
  Guard.branch color4 ⟨8,0,8,8⟩ 0 i4v8088 i4v0181 i4v0818 i4v8887 i4v8180

private theorem i4v1011 : Guard color4 ⟨1,0,1,1⟩ 0 := Guard.seed rfl

private theorem i4v1112 : Guard color4 ⟨1,1,1,2⟩ 0 := Guard.seed rfl

private theorem i4c1011_1 : Guard color4 ⟨1,0,1,1⟩ 1 :=
  Guard.branch color4 ⟨1,0,1,1⟩ 0 i4v1011 i4v0818 i4v0181 i4v1112 i4v1810

private theorem i4v0817 : Guard color4 ⟨0,8,1,7⟩ 0 := Guard.seed rfl

private theorem i4v8078 : Guard color4 ⟨8,0,7,8⟩ 0 := Guard.seed rfl

private theorem i4v1021 : Guard color4 ⟨1,0,2,1⟩ 0 := Guard.seed rfl

private theorem i4v0816 : Guard color4 ⟨0,8,1,6⟩ 0 := Guard.seed rfl

private theorem i4c0817_1 : Guard color4 ⟨0,8,1,7⟩ 1 :=
  Guard.branch color4 ⟨0,8,1,7⟩ 0 i4v0817 i4v8078 i4v1021 i4v0818 i4v0816

private theorem i4c0818_2 : Guard color4 ⟨0,8,1,8⟩ 2 :=
  Guard.branch color4 ⟨0,8,1,8⟩ 1 i4v0818 i4c8088_1 i4c1011_1 i4c0810_1 i4c0817_1

private theorem i4c0810_3 : Guard color4 ⟨0,8,1,0⟩ 3 :=
  Guard.branch color4 ⟨0,8,1,0⟩ 2 i4v0810 i4c8008_2 i4c1001_2 i4c0811_2 i4c0818_2

private theorem i4v0187 : Guard color4 ⟨0,1,8,7⟩ 0 := Guard.seed rfl

private theorem i4v0186 : Guard color4 ⟨0,1,8,6⟩ 0 := Guard.seed rfl

private theorem i4c0187_1 : Guard color4 ⟨0,1,8,7⟩ 1 :=
  Guard.branch color4 ⟨0,1,8,7⟩ 0 i4v0187 i4v1071 i4v8028 i4v0186 i4v0188

private theorem i4c0188_2 : Guard color4 ⟨0,1,8,8⟩ 2 :=
  Guard.branch color4 ⟨0,1,8,8⟩ 1 i4v0188 i4c1081_1 i4c8018_1 i4c0187_1 i4c0180_1

private theorem i4v0182 : Guard color4 ⟨0,1,8,2⟩ 0 := Guard.seed rfl

private theorem i4v0183 : Guard color4 ⟨0,1,8,3⟩ 0 := Guard.seed rfl

private theorem i4c0182_1 : Guard color4 ⟨0,1,8,2⟩ 1 :=
  Guard.branch color4 ⟨0,1,8,2⟩ 0 i4v0182 i4v1021 i4v8078 i4v0181 i4v0183

private theorem i4c0181_2 : Guard color4 ⟨0,1,8,1⟩ 2 :=
  Guard.branch color4 ⟨0,1,8,1⟩ 1 i4v0181 i4c1011_1 i4c8088_1 i4c0180_1 i4c0182_1

private theorem i4c0180_3 : Guard color4 ⟨0,1,8,0⟩ 3 :=
  Guard.branch color4 ⟨0,1,8,0⟩ 2 i4v0180 i4c1001_2 i4c8008_2 i4c0188_2 i4c0181_2

private theorem i4v1718 : Guard color4 ⟨1,7,1,8⟩ 0 := Guard.seed rfl

private theorem i4v7888 : Guard color4 ⟨7,8,8,8⟩ 0 := Guard.seed rfl

private theorem i4v2111 : Guard color4 ⟨2,1,1,1⟩ 0 := Guard.seed rfl

private theorem i4v1617 : Guard color4 ⟨1,6,1,7⟩ 0 := Guard.seed rfl

private theorem i4c1718_1 : Guard color4 ⟨1,7,1,8⟩ 1 :=
  Guard.branch color4 ⟨1,7,1,8⟩ 0 i4v1718 i4v7888 i4v2111 i4v1810 i4v1617

private theorem i4c1810_2 : Guard color4 ⟨1,8,1,0⟩ 2 :=
  Guard.branch color4 ⟨1,8,1,0⟩ 1 i4v1810 i4c8808_1 i4c1101_1 i4c1011_1 i4c1718_1

private theorem i4v8281 : Guard color4 ⟨8,2,8,1⟩ 0 := Guard.seed rfl

private theorem i4v8382 : Guard color4 ⟨8,3,8,2⟩ 0 := Guard.seed rfl

private theorem i4c8281_1 : Guard color4 ⟨8,2,8,1⟩ 1 :=
  Guard.branch color4 ⟨8,2,8,1⟩ 0 i4v8281 i4v2111 i4v7888 i4v8180 i4v8382

private theorem i4c8180_2 : Guard color4 ⟨8,1,8,0⟩ 2 :=
  Guard.branch color4 ⟨8,1,8,0⟩ 1 i4v8180 i4c1101_1 i4c8808_1 i4c8088_1 i4c8281_1

private theorem i4v2810 : Guard color4 ⟨2,8,1,0⟩ 0 := Guard.seed rfl

private theorem i4v2618 : Guard color4 ⟨2,6,1,8⟩ 0 := Guard.seed rfl

private theorem i4c2810_1 : Guard color4 ⟨2,8,1,0⟩ 1 :=
  Guard.branch color4 ⟨2,8,1,0⟩ 0 i4v2810 i4v8708 i4v1201 i4v2111 i4v2618

private theorem i4v7180 : Guard color4 ⟨7,1,8,0⟩ 0 := Guard.seed rfl

private theorem i4v7381 : Guard color4 ⟨7,3,8,1⟩ 0 := Guard.seed rfl

private theorem i4c7180_1 : Guard color4 ⟨7,1,8,0⟩ 1 :=
  Guard.branch color4 ⟨7,1,8,0⟩ 0 i4v7180 i4v1201 i4v8708 i4v7888 i4v7381

private theorem i4v1301 : Guard color4 ⟨1,3,0,1⟩ 0 := Guard.seed rfl

private theorem i4v3810 : Guard color4 ⟨3,8,1,0⟩ 0 := Guard.seed rfl

private theorem i4v6180 : Guard color4 ⟨6,1,8,0⟩ 0 := Guard.seed rfl

private theorem i4v1401 : Guard color4 ⟨1,4,0,1⟩ 0 := Guard.seed rfl

private theorem i4c1301_1 : Guard color4 ⟨1,3,0,1⟩ 1 :=
  Guard.branch color4 ⟨1,3,0,1⟩ 0 i4v1301 i4v3810 i4v6180 i4v1401 i4v1201

private theorem i4c1201_2 : Guard color4 ⟨1,2,0,1⟩ 2 :=
  Guard.branch color4 ⟨1,2,0,1⟩ 1 i4v1201 i4c2810_1 i4c7180_1 i4c1301_1 i4c1101_1

private theorem i4c1101_3 : Guard color4 ⟨1,1,0,1⟩ 3 :=
  Guard.branch color4 ⟨1,1,0,1⟩ 2 i4v1101 i4c1810_2 i4c8180_2 i4c1201_2 i4c1001_2

private theorem i4v8711 : Guard color4 ⟨8,7,1,1⟩ 0 := Guard.seed rfl

private theorem i4v7118 : Guard color4 ⟨7,1,1,8⟩ 0 := Guard.seed rfl

private theorem i4v2881 : Guard color4 ⟨2,8,8,1⟩ 0 := Guard.seed rfl

private theorem i4v8612 : Guard color4 ⟨8,6,1,2⟩ 0 := Guard.seed rfl

private theorem i4c8711_1 : Guard color4 ⟨8,7,1,1⟩ 1 :=
  Guard.branch color4 ⟨8,7,1,1⟩ 0 i4v8711 i4v7118 i4v2881 i4v8612 i4v8810

private theorem i4c8810_2 : Guard color4 ⟨8,8,1,0⟩ 2 :=
  Guard.branch color4 ⟨8,8,1,0⟩ 1 i4v8810 i4c8108_1 i4c1801_1 i4c8711_1 i4c8018_1

private theorem i4v1288 : Guard color4 ⟨1,2,8,8⟩ 0 := Guard.seed rfl

private theorem i4v1387 : Guard color4 ⟨1,3,8,7⟩ 0 := Guard.seed rfl

private theorem i4c1288_1 : Guard color4 ⟨1,2,8,8⟩ 1 :=
  Guard.branch color4 ⟨1,2,8,8⟩ 0 i4v1288 i4v2881 i4v7118 i4v1387 i4v1180

private theorem i4c1180_2 : Guard color4 ⟨1,1,8,0⟩ 2 :=
  Guard.branch color4 ⟨1,1,8,0⟩ 1 i4v1180 i4c1801_1 i4c8108_1 i4c1288_1 i4c1081_1

private theorem i4v7810 : Guard color4 ⟨7,8,1,0⟩ 0 := Guard.seed rfl

private theorem i4v7611 : Guard color4 ⟨7,6,1,1⟩ 0 := Guard.seed rfl

private theorem i4c7810_1 : Guard color4 ⟨7,8,1,0⟩ 1 :=
  Guard.branch color4 ⟨7,8,1,0⟩ 0 i4v7810 i4v8208 i4v1701 i4v7611 i4v7118

private theorem i4v2180 : Guard color4 ⟨2,1,8,0⟩ 0 := Guard.seed rfl

private theorem i4v2388 : Guard color4 ⟨2,3,8,8⟩ 0 := Guard.seed rfl

private theorem i4c2180_1 : Guard color4 ⟨2,1,8,0⟩ 1 :=
  Guard.branch color4 ⟨2,1,8,0⟩ 0 i4v2180 i4v1701 i4v8208 i4v2388 i4v2881

private theorem i4v1601 : Guard color4 ⟨1,6,0,1⟩ 0 := Guard.seed rfl

private theorem i4v6810 : Guard color4 ⟨6,8,1,0⟩ 0 := Guard.seed rfl

private theorem i4v3180 : Guard color4 ⟨3,1,8,0⟩ 0 := Guard.seed rfl

private theorem i4v1501 : Guard color4 ⟨1,5,0,1⟩ 0 := Guard.seed rfl

private theorem i4c1601_1 : Guard color4 ⟨1,6,0,1⟩ 1 :=
  Guard.branch color4 ⟨1,6,0,1⟩ 0 i4v1601 i4v6810 i4v3180 i4v1701 i4v1501

private theorem i4c1701_2 : Guard color4 ⟨1,7,0,1⟩ 2 :=
  Guard.branch color4 ⟨1,7,0,1⟩ 1 i4v1701 i4c7810_1 i4c2180_1 i4c1801_1 i4c1601_1

private theorem i4c1801_3 : Guard color4 ⟨1,8,0,1⟩ 3 :=
  Guard.branch color4 ⟨1,8,0,1⟩ 2 i4v1801 i4c8810_2 i4c1180_2 i4c1001_2 i4c1701_2

private theorem i4c1001_4 : Guard color4 ⟨1,0,0,1⟩ 4 :=
  Guard.branch color4 ⟨1,0,0,1⟩ 3 i4v1001 i4c0810_3 i4c0180_3 i4c1101_3 i4c1801_3

theorem root4 : allPaths nbr color4 ⟨1,0,0,1⟩ 4 = true := i4c1001_4.passed

#print axioms root4
end MO515077.HallNine
