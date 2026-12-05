import HallNineBase

namespace MO515077.HallNine

open MeetInMiddle

private theorem i3v1001 : color3 ⟨1,0,0,1⟩ = true := by decide

private theorem i3v0810 : color3 ⟨0,8,1,0⟩ = true := by decide

private theorem i3v8008 : color3 ⟨8,0,0,8⟩ = true := by decide

private theorem i3v0180 : color3 ⟨0,1,8,0⟩ = true := by decide

private theorem i3v8808 : color3 ⟨8,8,0,8⟩ = true := by decide

private theorem i3v8108 : color3 ⟨8,1,0,8⟩ = true := by decide

private theorem i3c8008_1 : allPaths nbr color3 ⟨8,0,0,8⟩ 1 = true :=
  certify color3 ⟨8,0,0,8⟩ 0 i3v8008 i3v0180 i3v0810 i3v8808 i3v8108

private theorem i3v1101 : color3 ⟨1,1,0,1⟩ = true := by decide

private theorem i3v1801 : color3 ⟨1,8,0,1⟩ = true := by decide

private theorem i3c1001_1 : allPaths nbr color3 ⟨1,0,0,1⟩ 1 = true :=
  certify color3 ⟨1,0,0,1⟩ 0 i3v1001 i3v0810 i3v0180 i3v1101 i3v1801

private theorem i3v0811 : color3 ⟨0,8,1,1⟩ = true := by decide

private theorem i3v8018 : color3 ⟨8,0,1,8⟩ = true := by decide

private theorem i3v1081 : color3 ⟨1,0,8,1⟩ = true := by decide

private theorem i3v0812 : color3 ⟨0,8,1,2⟩ = true := by decide

private theorem i3c0811_1 : allPaths nbr color3 ⟨0,8,1,1⟩ 1 = true :=
  certify color3 ⟨0,8,1,1⟩ 0 i3v0811 i3v8018 i3v1081 i3v0812 i3v0810

private theorem i3v0818 : color3 ⟨0,8,1,8⟩ = true := by decide

private theorem i3v8088 : color3 ⟨8,0,8,8⟩ = true := by decide

private theorem i3v1011 : color3 ⟨1,0,1,1⟩ = true := by decide

private theorem i3v0817 : color3 ⟨0,8,1,7⟩ = true := by decide

private theorem i3c0818_1 : allPaths nbr color3 ⟨0,8,1,8⟩ 1 = true :=
  certify color3 ⟨0,8,1,8⟩ 0 i3v0818 i3v8088 i3v1011 i3v0810 i3v0817

private theorem i3c0810_2 : allPaths nbr color3 ⟨0,8,1,0⟩ 2 = true :=
  certify color3 ⟨0,8,1,0⟩ 1 i3v0810 i3c8008_1 i3c1001_1 i3c0811_1 i3c0818_1

private theorem i3v0188 : color3 ⟨0,1,8,8⟩ = true := by decide

private theorem i3v0187 : color3 ⟨0,1,8,7⟩ = true := by decide

private theorem i3c0188_1 : allPaths nbr color3 ⟨0,1,8,8⟩ 1 = true :=
  certify color3 ⟨0,1,8,8⟩ 0 i3v0188 i3v1081 i3v8018 i3v0187 i3v0180

private theorem i3v0181 : color3 ⟨0,1,8,1⟩ = true := by decide

private theorem i3v0182 : color3 ⟨0,1,8,2⟩ = true := by decide

private theorem i3c0181_1 : allPaths nbr color3 ⟨0,1,8,1⟩ 1 = true :=
  certify color3 ⟨0,1,8,1⟩ 0 i3v0181 i3v1011 i3v8088 i3v0180 i3v0182

private theorem i3c0180_2 : allPaths nbr color3 ⟨0,1,8,0⟩ 2 = true :=
  certify color3 ⟨0,1,8,0⟩ 1 i3v0180 i3c1001_1 i3c8008_1 i3c0188_1 i3c0181_1

private theorem i3v1810 : color3 ⟨1,8,1,0⟩ = true := by decide

private theorem i3v1718 : color3 ⟨1,7,1,8⟩ = true := by decide

private theorem i3c1810_1 : allPaths nbr color3 ⟨1,8,1,0⟩ 1 = true :=
  certify color3 ⟨1,8,1,0⟩ 0 i3v1810 i3v8808 i3v1101 i3v1011 i3v1718

private theorem i3v8180 : color3 ⟨8,1,8,0⟩ = true := by decide

private theorem i3v8281 : color3 ⟨8,2,8,1⟩ = true := by decide

private theorem i3c8180_1 : allPaths nbr color3 ⟨8,1,8,0⟩ 1 = true :=
  certify color3 ⟨8,1,8,0⟩ 0 i3v8180 i3v1101 i3v8808 i3v8088 i3v8281

private theorem i3v1201 : color3 ⟨1,2,0,1⟩ = true := by decide

private theorem i3v2810 : color3 ⟨2,8,1,0⟩ = true := by decide

private theorem i3v7180 : color3 ⟨7,1,8,0⟩ = true := by decide

private theorem i3v1301 : color3 ⟨1,3,0,1⟩ = true := by decide

private theorem i3c1201_1 : allPaths nbr color3 ⟨1,2,0,1⟩ 1 = true :=
  certify color3 ⟨1,2,0,1⟩ 0 i3v1201 i3v2810 i3v7180 i3v1301 i3v1101

private theorem i3c1101_2 : allPaths nbr color3 ⟨1,1,0,1⟩ 2 = true :=
  certify color3 ⟨1,1,0,1⟩ 1 i3v1101 i3c1810_1 i3c8180_1 i3c1201_1 i3c1001_1

private theorem i3v8810 : color3 ⟨8,8,1,0⟩ = true := by decide

private theorem i3v8711 : color3 ⟨8,7,1,1⟩ = true := by decide

private theorem i3c8810_1 : allPaths nbr color3 ⟨8,8,1,0⟩ 1 = true :=
  certify color3 ⟨8,8,1,0⟩ 0 i3v8810 i3v8108 i3v1801 i3v8711 i3v8018

private theorem i3v1180 : color3 ⟨1,1,8,0⟩ = true := by decide

private theorem i3v1288 : color3 ⟨1,2,8,8⟩ = true := by decide

private theorem i3c1180_1 : allPaths nbr color3 ⟨1,1,8,0⟩ 1 = true :=
  certify color3 ⟨1,1,8,0⟩ 0 i3v1180 i3v1801 i3v8108 i3v1288 i3v1081

private theorem i3v1701 : color3 ⟨1,7,0,1⟩ = true := by decide

private theorem i3v7810 : color3 ⟨7,8,1,0⟩ = true := by decide

private theorem i3v2180 : color3 ⟨2,1,8,0⟩ = true := by decide

private theorem i3v1601 : color3 ⟨1,6,0,1⟩ = true := by decide

private theorem i3c1701_1 : allPaths nbr color3 ⟨1,7,0,1⟩ 1 = true :=
  certify color3 ⟨1,7,0,1⟩ 0 i3v1701 i3v7810 i3v2180 i3v1801 i3v1601

private theorem i3c1801_2 : allPaths nbr color3 ⟨1,8,0,1⟩ 2 = true :=
  certify color3 ⟨1,8,0,1⟩ 1 i3v1801 i3c8810_1 i3c1180_1 i3c1001_1 i3c1701_1

private theorem i3c1001_3 : allPaths nbr color3 ⟨1,0,0,1⟩ 3 = true :=
  certify color3 ⟨1,0,0,1⟩ 2 i3v1001 i3c0810_2 i3c0180_2 i3c1101_2 i3c1801_2

theorem root3 : allPaths nbr color3 ⟨1,0,0,1⟩ 3 = true := i3c1001_3

#print axioms root3
end MO515077.HallNine
