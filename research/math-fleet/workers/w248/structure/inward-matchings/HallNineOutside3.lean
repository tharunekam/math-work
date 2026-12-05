import HallNineBase

namespace MO515077.HallNine

open MeetInMiddle

def outside3 (x : Mat) : Bool := !(color3 x)

private theorem o3v1240 : outside3 ⟨1,2,4,0⟩ = true := by decide

private theorem o3v2805 : outside3 ⟨2,8,0,5⟩ = true := by decide

private theorem o3v8750 : outside3 ⟨8,7,5,0⟩ = true := by decide

private theorem o3v7104 : outside3 ⟨7,1,0,4⟩ = true := by decide

private theorem o3v7804 : outside3 ⟨7,8,0,4⟩ = true := by decide

private theorem o3v7304 : outside3 ⟨7,3,0,4⟩ = true := by decide

private theorem o3c7104_1 : allPaths nbr outside3 ⟨7,1,0,4⟩ 1 = true :=
  certify outside3 ⟨7,1,0,4⟩ 0 o3v7104 o3v1240 o3v8750 o3v7804 o3v7304

private theorem o3v2105 : outside3 ⟨2,1,0,5⟩ = true := by decide

private theorem o3v2605 : outside3 ⟨2,6,0,5⟩ = true := by decide

private theorem o3c2805_1 : allPaths nbr outside3 ⟨2,8,0,5⟩ 1 = true :=
  certify outside3 ⟨2,8,0,5⟩ 0 o3v2805 o3v8750 o3v1240 o3v2105 o3v2605

private theorem o3v8655 : outside3 ⟨8,6,5,5⟩ = true := by decide

private theorem o3v6154 : outside3 ⟨6,1,5,4⟩ = true := by decide

private theorem o3v3845 : outside3 ⟨3,8,4,5⟩ = true := by decide

private theorem o3v8551 : outside3 ⟨8,5,5,1⟩ = true := by decide

private theorem o3c8655_1 : allPaths nbr outside3 ⟨8,6,5,5⟩ 1 = true :=
  certify outside3 ⟨8,6,5,5⟩ 0 o3v8655 o3v6154 o3v3845 o3v8551 o3v8750

private theorem o3v8854 : outside3 ⟨8,8,5,4⟩ = true := by decide

private theorem o3v8144 : outside3 ⟨8,1,4,4⟩ = true := by decide

private theorem o3v1855 : outside3 ⟨1,8,5,5⟩ = true := by decide

private theorem o3v8058 : outside3 ⟨8,0,5,8⟩ = true := by decide

private theorem o3c8854_1 : allPaths nbr outside3 ⟨8,8,5,4⟩ 1 = true :=
  certify outside3 ⟨8,8,5,4⟩ 0 o3v8854 o3v8144 o3v1855 o3v8750 o3v8058

private theorem o3c8750_2 : allPaths nbr outside3 ⟨8,7,5,0⟩ 2 = true :=
  certify outside3 ⟨8,7,5,0⟩ 1 o3v8750 o3c7104_1 o3c2805_1 o3c8655_1 o3c8854_1

private theorem o3v1344 : outside3 ⟨1,3,4,4⟩ = true := by decide

private theorem o3v1448 : outside3 ⟨1,4,4,8⟩ = true := by decide

private theorem o3c1344_1 : allPaths nbr outside3 ⟨1,3,4,4⟩ 1 = true :=
  certify outside3 ⟨1,3,4,4⟩ 0 o3v1344 o3v3845 o3v6154 o3v1448 o3v1240

private theorem o3v1145 : outside3 ⟨1,1,4,5⟩ = true := by decide

private theorem o3v1041 : outside3 ⟨1,0,4,1⟩ = true := by decide

private theorem o3c1145_1 : allPaths nbr outside3 ⟨1,1,4,5⟩ 1 = true :=
  certify outside3 ⟨1,1,4,5⟩ 0 o3v1145 o3v1855 o3v8144 o3v1240 o3v1041

private theorem o3c1240_2 : allPaths nbr outside3 ⟨1,2,4,0⟩ 2 = true :=
  certify outside3 ⟨1,2,4,0⟩ 1 o3v1240 o3c2805_1 o3c7104_1 o3c1344_1 o3c1145_1

private theorem o3v1750 : outside3 ⟨1,7,5,0⟩ = true := by decide

private theorem o3v1654 : outside3 ⟨1,6,5,4⟩ = true := by decide

private theorem o3c1750_1 : allPaths nbr outside3 ⟨1,7,5,0⟩ 1 = true :=
  certify outside3 ⟨1,7,5,0⟩ 0 o3v1750 o3v7804 o3v2105 o3v1855 o3v1654

private theorem o3v8240 : outside3 ⟨8,2,4,0⟩ = true := by decide

private theorem o3v8345 : outside3 ⟨8,3,4,5⟩ = true := by decide

private theorem o3c8240_1 : allPaths nbr outside3 ⟨8,2,4,0⟩ 1 = true :=
  certify outside3 ⟨8,2,4,0⟩ 0 o3v8240 o3v2105 o3v7804 o3v8144 o3v8345

private theorem o3v2305 : outside3 ⟨2,3,0,5⟩ = true := by decide

private theorem o3v3750 : outside3 ⟨3,7,5,0⟩ = true := by decide

private theorem o3v6240 : outside3 ⟨6,2,4,0⟩ = true := by decide

private theorem o3v2505 : outside3 ⟨2,5,0,5⟩ = true := by decide

private theorem o3c2305_1 : allPaths nbr outside3 ⟨2,3,0,5⟩ 1 = true :=
  certify outside3 ⟨2,3,0,5⟩ 0 o3v2305 o3v3750 o3v6240 o3v2505 o3v2105

private theorem o3c2105_2 : allPaths nbr outside3 ⟨2,1,0,5⟩ 2 = true :=
  certify outside3 ⟨2,1,0,5⟩ 1 o3v2105 o3c1750_1 o3c8240_1 o3c2305_1 o3c2805_1

private theorem o3v6750 : outside3 ⟨6,7,5,0⟩ = true := by decide

private theorem o3v6455 : outside3 ⟨6,4,5,5⟩ = true := by decide

private theorem o3c6750_1 : allPaths nbr outside3 ⟨6,7,5,0⟩ 1 = true :=
  certify outside3 ⟨6,7,5,0⟩ 0 o3v6750 o3v7304 o3v2605 o3v6455 o3v6154

private theorem o3v3240 : outside3 ⟨3,2,4,0⟩ = true := by decide

private theorem o3v3544 : outside3 ⟨3,5,4,4⟩ = true := by decide

private theorem o3c3240_1 : allPaths nbr outside3 ⟨3,2,4,0⟩ 1 = true :=
  certify outside3 ⟨3,2,4,0⟩ 0 o3v3240 o3v2605 o3v7304 o3v3544 o3v3845

private theorem o3v2405 : outside3 ⟨2,4,0,5⟩ = true := by decide

private theorem o3v4750 : outside3 ⟨4,7,5,0⟩ = true := by decide

private theorem o3v5240 : outside3 ⟨5,2,4,0⟩ = true := by decide

private theorem o3v2205 : outside3 ⟨2,2,0,5⟩ = true := by decide

private theorem o3c2405_1 : allPaths nbr outside3 ⟨2,4,0,5⟩ 1 = true :=
  certify outside3 ⟨2,4,0,5⟩ 0 o3v2405 o3v4750 o3v5240 o3v2605 o3v2205

private theorem o3c2605_2 : allPaths nbr outside3 ⟨2,6,0,5⟩ 2 = true :=
  certify outside3 ⟨2,6,0,5⟩ 1 o3v2605 o3c6750_1 o3c3240_1 o3c2805_1 o3c2405_1

private theorem o3c2805_3 : allPaths nbr outside3 ⟨2,8,0,5⟩ 3 = true :=
  certify outside3 ⟨2,8,0,5⟩ 2 o3v2805 o3c8750_2 o3c1240_2 o3c2105_2 o3c2605_2

private theorem o3v7604 : outside3 ⟨7,6,0,4⟩ = true := by decide

private theorem o3v7404 : outside3 ⟨7,4,0,4⟩ = true := by decide

private theorem o3c7604_1 : allPaths nbr outside3 ⟨7,6,0,4⟩ 1 = true :=
  certify outside3 ⟨7,6,0,4⟩ 0 o3v7604 o3v6240 o3v3750 o3v7404 o3v7804

private theorem o3c7804_2 : allPaths nbr outside3 ⟨7,8,0,4⟩ 2 = true :=
  certify outside3 ⟨7,8,0,4⟩ 1 o3v7804 o3c8240_1 o3c1750_1 o3c7604_1 o3c7104_1

private theorem o3v7504 : outside3 ⟨7,5,0,4⟩ = true := by decide

private theorem o3v7704 : outside3 ⟨7,7,0,4⟩ = true := by decide

private theorem o3c7504_1 : allPaths nbr outside3 ⟨7,5,0,4⟩ 1 = true :=
  certify outside3 ⟨7,5,0,4⟩ 0 o3v7504 o3v5240 o3v4750 o3v7304 o3v7704

private theorem o3c7304_2 : allPaths nbr outside3 ⟨7,3,0,4⟩ 2 = true :=
  certify outside3 ⟨7,3,0,4⟩ 1 o3v7304 o3c3240_1 o3c6750_1 o3c7104_1 o3c7504_1

private theorem o3c7104_3 : allPaths nbr outside3 ⟨7,1,0,4⟩ 3 = true :=
  certify outside3 ⟨7,1,0,4⟩ 2 o3v7104 o3c1240_2 o3c8750_2 o3c7804_2 o3c7304_2

private theorem o3v3541 : outside3 ⟨3,5,4,1⟩ = true := by decide

private theorem o3v5615 : outside3 ⟨5,6,1,5⟩ = true := by decide

private theorem o3v4384 : outside3 ⟨4,3,8,4⟩ = true := by decide

private theorem o3v3246 : outside3 ⟨3,2,4,6⟩ = true := by decide

private theorem o3c3541_1 : allPaths nbr outside3 ⟨3,5,4,1⟩ 1 = true :=
  certify outside3 ⟨3,5,4,1⟩ 0 o3v3541 o3v5615 o3v4384 o3v3845 o3v3246

private theorem o3c3845_2 : allPaths nbr outside3 ⟨3,8,4,5⟩ 2 = true :=
  certify outside3 ⟨3,8,4,5⟩ 1 o3v3845 o3c8655_1 o3c1344_1 o3c3240_1 o3c3541_1

private theorem o3v6458 : outside3 ⟨6,4,5,8⟩ = true := by decide

private theorem o3v6753 : outside3 ⟨6,7,5,3⟩ = true := by decide

private theorem o3c6458_1 : allPaths nbr outside3 ⟨6,4,5,8⟩ 1 = true :=
  certify outside3 ⟨6,4,5,8⟩ 0 o3v6458 o3v4384 o3v5615 o3v6154 o3v6753

private theorem o3c6154_2 : allPaths nbr outside3 ⟨6,1,5,4⟩ 2 = true :=
  certify outside3 ⟨6,1,5,4⟩ 1 o3v6154 o3c1344_1 o3c8655_1 o3c6750_1 o3c6458_1

private theorem o3v4885 : outside3 ⟨4,8,8,5⟩ = true := by decide

private theorem o3v4486 : outside3 ⟨4,4,8,6⟩ = true := by decide

private theorem o3c4885_1 : allPaths nbr outside3 ⟨4,8,8,5⟩ 1 = true :=
  certify outside3 ⟨4,8,8,5⟩ 0 o3v4885 o3v8551 o3v1448 o3v4384 o3v4486

private theorem o3v5114 : outside3 ⟨5,1,1,4⟩ = true := by decide

private theorem o3v5513 : outside3 ⟨5,5,1,3⟩ = true := by decide

private theorem o3c5114_1 : allPaths nbr outside3 ⟨5,1,1,4⟩ 1 = true :=
  certify outside3 ⟨5,1,1,4⟩ 0 o3v5114 o3v1448 o3v8551 o3v5615 o3v5513

private theorem o3v1543 : outside3 ⟨1,5,4,3⟩ = true := by decide

private theorem o3v5835 : outside3 ⟨5,8,3,5⟩ = true := by decide

private theorem o3v4164 : outside3 ⟨4,1,6,4⟩ = true := by decide

private theorem o3v1647 : outside3 ⟨1,6,4,7⟩ = true := by decide

private theorem o3c1543_1 : allPaths nbr outside3 ⟨1,5,4,3⟩ 1 = true :=
  certify outside3 ⟨1,5,4,3⟩ 0 o3v1543 o3v5835 o3v4164 o3v1647 o3v1448

private theorem o3c1448_2 : allPaths nbr outside3 ⟨1,4,4,8⟩ 2 = true :=
  certify outside3 ⟨1,4,4,8⟩ 1 o3v1448 o3c4885_1 o3c5114_1 o3c1543_1 o3c1344_1

private theorem o3c1344_3 : allPaths nbr outside3 ⟨1,3,4,4⟩ 3 = true :=
  certify outside3 ⟨1,3,4,4⟩ 2 o3v1344 o3c3845_2 o3c6154_2 o3c1448_2 o3c1240_2

private theorem o3v1051 : outside3 ⟨1,0,5,1⟩ = true := by decide

private theorem o3v0814 : outside3 ⟨0,8,1,4⟩ = true := by decide

private theorem o3v0185 : outside3 ⟨0,1,8,5⟩ = true := by decide

private theorem o3v1156 : outside3 ⟨1,1,5,6⟩ = true := by decide

private theorem o3c1051_1 : allPaths nbr outside3 ⟨1,0,5,1⟩ 1 = true :=
  certify outside3 ⟨1,0,5,1⟩ 0 o3v1051 o3v0814 o3v0185 o3v1156 o3v1855

private theorem o3c1855_2 : allPaths nbr outside3 ⟨1,8,5,5⟩ 2 = true :=
  certify outside3 ⟨1,8,5,5⟩ 1 o3v1855 o3c8854_1 o3c1145_1 o3c1051_1 o3c1750_1

private theorem o3v8048 : outside3 ⟨8,0,4,8⟩ = true := by decide

private theorem o3v8843 : outside3 ⟨8,8,4,3⟩ = true := by decide

private theorem o3c8048_1 : allPaths nbr outside3 ⟨8,0,4,8⟩ 1 = true :=
  certify outside3 ⟨8,0,4,8⟩ 0 o3v8048 o3v0185 o3v0814 o3v8843 o3v8144

private theorem o3c8144_2 : allPaths nbr outside3 ⟨8,1,4,4⟩ 2 = true :=
  certify outside3 ⟨8,1,4,4⟩ 1 o3v8144 o3c1145_1 o3c8854_1 o3c8048_1 o3c8240_1

private theorem o3v0815 : outside3 ⟨0,8,1,5⟩ = true := by decide

private theorem o3v0816 : outside3 ⟨0,8,1,6⟩ = true := by decide

private theorem o3c0815_1 : allPaths nbr outside3 ⟨0,8,1,5⟩ 1 = true :=
  certify outside3 ⟨0,8,1,5⟩ 0 o3v0815 o3v8058 o3v1041 o3v0816 o3v0814

private theorem o3v0184 : outside3 ⟨0,1,8,4⟩ = true := by decide

private theorem o3v0183 : outside3 ⟨0,1,8,3⟩ = true := by decide

private theorem o3c0184_1 : allPaths nbr outside3 ⟨0,1,8,4⟩ 1 = true :=
  certify outside3 ⟨0,1,8,4⟩ 0 o3v0184 o3v1041 o3v8058 o3v0183 o3v0185

private theorem o3v1846 : outside3 ⟨1,8,4,6⟩ = true := by decide

private theorem o3v8865 : outside3 ⟨8,8,6,5⟩ = true := by decide

private theorem o3v1134 : outside3 ⟨1,1,3,4⟩ = true := by decide

private theorem o3v1742 : outside3 ⟨1,7,4,2⟩ = true := by decide

private theorem o3c1846_1 : allPaths nbr outside3 ⟨1,8,4,6⟩ 1 = true :=
  certify outside3 ⟨1,8,4,6⟩ 0 o3v1846 o3v8865 o3v1134 o3v1041 o3v1742

private theorem o3c1041_2 : allPaths nbr outside3 ⟨1,0,4,1⟩ 2 = true :=
  certify outside3 ⟨1,0,4,1⟩ 1 o3v1041 o3c0815_1 o3c0184_1 o3c1145_1 o3c1846_1

private theorem o3c1145_3 : allPaths nbr outside3 ⟨1,1,4,5⟩ 3 = true :=
  certify outside3 ⟨1,1,4,5⟩ 2 o3v1145 o3c1855_2 o3c8144_2 o3c1240_2 o3c1041_2

private theorem o3c1240_4 : allPaths nbr outside3 ⟨1,2,4,0⟩ 4 = true :=
  certify outside3 ⟨1,2,4,0⟩ 3 o3v1240 o3c2805_3 o3c7104_3 o3c1344_3 o3c1145_3

private theorem o3v8456 : outside3 ⟨8,4,5,6⟩ = true := by decide

private theorem o3v8352 : outside3 ⟨8,3,5,2⟩ = true := by decide

private theorem o3c8456_1 : allPaths nbr outside3 ⟨8,4,5,6⟩ 1 = true :=
  certify outside3 ⟨8,4,5,6⟩ 0 o3v8456 o3v4164 o3v5835 o3v8352 o3v8551

private theorem o3c8551_2 : allPaths nbr outside3 ⟨8,5,5,1⟩ 2 = true :=
  certify outside3 ⟨8,5,5,1⟩ 1 o3v8551 o3c5114_1 o3c4885_1 o3c8456_1 o3c8655_1

private theorem o3c8655_3 : allPaths nbr outside3 ⟨8,6,5,5⟩ 3 = true :=
  certify outside3 ⟨8,6,5,5⟩ 2 o3v8655 o3c6154_2 o3c3845_2 o3c8551_2 o3c8750_2

private theorem o3v8153 : outside3 ⟨8,1,5,3⟩ = true := by decide

private theorem o3v8257 : outside3 ⟨8,2,5,7⟩ = true := by decide

private theorem o3c8153_1 : allPaths nbr outside3 ⟨8,1,5,3⟩ 1 = true :=
  certify outside3 ⟨8,1,5,3⟩ 0 o3v8153 o3v1134 o3v8865 o3v8058 o3v8257

private theorem o3c8058_2 : allPaths nbr outside3 ⟨8,0,5,8⟩ 2 = true :=
  certify outside3 ⟨8,0,5,8⟩ 1 o3v8058 o3c0184_1 o3c0815_1 o3c8854_1 o3c8153_1

private theorem o3c8854_3 : allPaths nbr outside3 ⟨8,8,5,4⟩ 3 = true :=
  certify outside3 ⟨8,8,5,4⟩ 2 o3v8854 o3c8144_2 o3c1855_2 o3c8750_2 o3c8058_2

private theorem o3c8750_4 : allPaths nbr outside3 ⟨8,7,5,0⟩ 4 = true :=
  certify outside3 ⟨8,7,5,0⟩ 3 o3v8750 o3c7104_3 o3c2805_3 o3c8655_3 o3c8854_3

theorem cut_y₁ : allPaths nbr outside3 ⟨1,2,4,0⟩ 4 = true := o3c1240_4
theorem cut_y₂ : allPaths nbr outside3 ⟨8,7,5,0⟩ 4 = true := o3c8750_4

#print axioms cut_y₁
end MO515077.HallNine
