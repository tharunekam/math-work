import HallNineGuard

namespace MO515077.HallNine

open MeetInMiddle

def outside4 (x : Mat) : Bool := !(color4 x)

private theorem o4v1344 : Guard outside4 ⟨1,3,4,4⟩ 0 := Guard.seed rfl

private theorem o4v3845 : Guard outside4 ⟨3,8,4,5⟩ 0 := Guard.seed rfl

private theorem o4v8655 : Guard outside4 ⟨8,6,5,5⟩ 0 := Guard.seed rfl

private theorem o4v6154 : Guard outside4 ⟨6,1,5,4⟩ 0 := Guard.seed rfl

private theorem o4v6750 : Guard outside4 ⟨6,7,5,0⟩ 0 := Guard.seed rfl

private theorem o4v6458 : Guard outside4 ⟨6,4,5,8⟩ 0 := Guard.seed rfl

private theorem o4c6154_1 : Guard outside4 ⟨6,1,5,4⟩ 1 :=
  Guard.branch outside4 ⟨6,1,5,4⟩ 0 o4v6154 o4v1344 o4v8655 o4v6750 o4v6458

private theorem o4v3240 : Guard outside4 ⟨3,2,4,0⟩ 0 := Guard.seed rfl

private theorem o4v3541 : Guard outside4 ⟨3,5,4,1⟩ 0 := Guard.seed rfl

private theorem o4c3845_1 : Guard outside4 ⟨3,8,4,5⟩ 1 :=
  Guard.branch outside4 ⟨3,8,4,5⟩ 0 o4v3845 o4v8655 o4v1344 o4v3240 o4v3541

private theorem o4v8551 : Guard outside4 ⟨8,5,5,1⟩ 0 := Guard.seed rfl

private theorem o4v5114 : Guard outside4 ⟨5,1,1,4⟩ 0 := Guard.seed rfl

private theorem o4v4885 : Guard outside4 ⟨4,8,8,5⟩ 0 := Guard.seed rfl

private theorem o4v8456 : Guard outside4 ⟨8,4,5,6⟩ 0 := Guard.seed rfl

private theorem o4c8551_1 : Guard outside4 ⟨8,5,5,1⟩ 1 :=
  Guard.branch outside4 ⟨8,5,5,1⟩ 0 o4v8551 o4v5114 o4v4885 o4v8456 o4v8655

private theorem o4v8750 : Guard outside4 ⟨8,7,5,0⟩ 0 := Guard.seed rfl

private theorem o4v7104 : Guard outside4 ⟨7,1,0,4⟩ 0 := Guard.seed rfl

private theorem o4v2805 : Guard outside4 ⟨2,8,0,5⟩ 0 := Guard.seed rfl

private theorem o4v8854 : Guard outside4 ⟨8,8,5,4⟩ 0 := Guard.seed rfl

private theorem o4c8750_1 : Guard outside4 ⟨8,7,5,0⟩ 1 :=
  Guard.branch outside4 ⟨8,7,5,0⟩ 0 o4v8750 o4v7104 o4v2805 o4v8655 o4v8854

private theorem o4c8655_2 : Guard outside4 ⟨8,6,5,5⟩ 2 :=
  Guard.branch outside4 ⟨8,6,5,5⟩ 1 o4v8655 o4c6154_1 o4c3845_1 o4c8551_1 o4c8750_1

private theorem o4v1448 : Guard outside4 ⟨1,4,4,8⟩ 0 := Guard.seed rfl

private theorem o4v1543 : Guard outside4 ⟨1,5,4,3⟩ 0 := Guard.seed rfl

private theorem o4c1448_1 : Guard outside4 ⟨1,4,4,8⟩ 1 :=
  Guard.branch outside4 ⟨1,4,4,8⟩ 0 o4v1448 o4v4885 o4v5114 o4v1543 o4v1344

private theorem o4v1240 : Guard outside4 ⟨1,2,4,0⟩ 0 := Guard.seed rfl

private theorem o4v1145 : Guard outside4 ⟨1,1,4,5⟩ 0 := Guard.seed rfl

private theorem o4c1240_1 : Guard outside4 ⟨1,2,4,0⟩ 1 :=
  Guard.branch outside4 ⟨1,2,4,0⟩ 0 o4v1240 o4v2805 o4v7104 o4v1344 o4v1145

private theorem o4c1344_2 : Guard outside4 ⟨1,3,4,4⟩ 2 :=
  Guard.branch outside4 ⟨1,3,4,4⟩ 1 o4v1344 o4c3845_1 o4c6154_1 o4c1448_1 o4c1240_1

private theorem o4v2605 : Guard outside4 ⟨2,6,0,5⟩ 0 := Guard.seed rfl

private theorem o4v2405 : Guard outside4 ⟨2,4,0,5⟩ 0 := Guard.seed rfl

private theorem o4c2605_1 : Guard outside4 ⟨2,6,0,5⟩ 1 :=
  Guard.branch outside4 ⟨2,6,0,5⟩ 0 o4v2605 o4v6750 o4v3240 o4v2805 o4v2405

private theorem o4v7304 : Guard outside4 ⟨7,3,0,4⟩ 0 := Guard.seed rfl

private theorem o4v7504 : Guard outside4 ⟨7,5,0,4⟩ 0 := Guard.seed rfl

private theorem o4c7304_1 : Guard outside4 ⟨7,3,0,4⟩ 1 :=
  Guard.branch outside4 ⟨7,3,0,4⟩ 0 o4v7304 o4v3240 o4v6750 o4v7104 o4v7504

private theorem o4v3544 : Guard outside4 ⟨3,5,4,4⟩ 0 := Guard.seed rfl

private theorem o4v5645 : Guard outside4 ⟨5,6,4,5⟩ 0 := Guard.seed rfl

private theorem o4v4354 : Guard outside4 ⟨4,3,5,4⟩ 0 := Guard.seed rfl

private theorem o4v3848 : Guard outside4 ⟨3,8,4,8⟩ 0 := Guard.seed rfl

private theorem o4c3544_1 : Guard outside4 ⟨3,5,4,4⟩ 1 :=
  Guard.branch outside4 ⟨3,5,4,4⟩ 0 o4v3544 o4v5645 o4v4354 o4v3848 o4v3240

private theorem o4c3240_2 : Guard outside4 ⟨3,2,4,0⟩ 2 :=
  Guard.branch outside4 ⟨3,2,4,0⟩ 1 o4v3240 o4c2605_1 o4c7304_1 o4c3544_1 o4c3845_1

private theorem o4v5615 : Guard outside4 ⟨5,6,1,5⟩ 0 := Guard.seed rfl

private theorem o4v5216 : Guard outside4 ⟨5,2,1,6⟩ 0 := Guard.seed rfl

private theorem o4c5615_1 : Guard outside4 ⟨5,6,1,5⟩ 1 :=
  Guard.branch outside4 ⟨5,6,1,5⟩ 0 o4v5615 o4v6458 o4v3541 o4v5216 o4v5114

private theorem o4v4384 : Guard outside4 ⟨4,3,8,4⟩ 0 := Guard.seed rfl

private theorem o4v4783 : Guard outside4 ⟨4,7,8,3⟩ 0 := Guard.seed rfl

private theorem o4c4384_1 : Guard outside4 ⟨4,3,8,4⟩ 1 :=
  Guard.branch outside4 ⟨4,3,8,4⟩ 0 o4v4384 o4v3541 o4v6458 o4v4783 o4v4885

private theorem o4v3246 : Guard outside4 ⟨3,2,4,6⟩ 0 := Guard.seed rfl

private theorem o4v2665 : Guard outside4 ⟨2,6,6,5⟩ 0 := Guard.seed rfl

private theorem o4v7334 : Guard outside4 ⟨7,3,3,4⟩ 0 := Guard.seed rfl

private theorem o4v3842 : Guard outside4 ⟨3,8,4,2⟩ 0 := Guard.seed rfl

private theorem o4c3246_1 : Guard outside4 ⟨3,2,4,6⟩ 1 :=
  Guard.branch outside4 ⟨3,2,4,6⟩ 0 o4v3246 o4v2665 o4v7334 o4v3541 o4v3842

private theorem o4c3541_2 : Guard outside4 ⟨3,5,4,1⟩ 2 :=
  Guard.branch outside4 ⟨3,5,4,1⟩ 1 o4v3541 o4c5615_1 o4c4384_1 o4c3845_1 o4c3246_1

private theorem o4c3845_3 : Guard outside4 ⟨3,8,4,5⟩ 3 :=
  Guard.branch outside4 ⟨3,8,4,5⟩ 2 o4v3845 o4c8655_2 o4c1344_2 o4c3240_2 o4c3541_2

private theorem o4v6455 : Guard outside4 ⟨6,4,5,5⟩ 0 := Guard.seed rfl

private theorem o4v6151 : Guard outside4 ⟨6,1,5,1⟩ 0 := Guard.seed rfl

private theorem o4c6455_1 : Guard outside4 ⟨6,4,5,5⟩ 1 :=
  Guard.branch outside4 ⟨6,4,5,5⟩ 0 o4v6455 o4v4354 o4v5645 o4v6151 o4v6750

private theorem o4c6750_2 : Guard outside4 ⟨6,7,5,0⟩ 2 :=
  Guard.branch outside4 ⟨6,7,5,0⟩ 1 o4v6750 o4c7304_1 o4c2605_1 o4c6455_1 o4c6154_1

private theorem o4v6753 : Guard outside4 ⟨6,7,5,3⟩ 0 := Guard.seed rfl

private theorem o4v6157 : Guard outside4 ⟨6,1,5,7⟩ 0 := Guard.seed rfl

private theorem o4c6753_1 : Guard outside4 ⟨6,7,5,3⟩ 1 :=
  Guard.branch outside4 ⟨6,7,5,3⟩ 0 o4v6753 o4v7334 o4v2665 o4v6458 o4v6157

private theorem o4c6458_2 : Guard outside4 ⟨6,4,5,8⟩ 2 :=
  Guard.branch outside4 ⟨6,4,5,8⟩ 1 o4v6458 o4c4384_1 o4c5615_1 o4c6154_1 o4c6753_1

private theorem o4c6154_3 : Guard outside4 ⟨6,1,5,4⟩ 3 :=
  Guard.branch outside4 ⟨6,1,5,4⟩ 2 o4v6154 o4c1344_2 o4c8655_2 o4c6750_2 o4c6458_2

private theorem o4v4486 : Guard outside4 ⟨4,4,8,6⟩ 0 := Guard.seed rfl

private theorem o4v4561 : Guard outside4 ⟨4,5,6,1⟩ 0 := Guard.seed rfl

private theorem o4v5438 : Guard outside4 ⟨5,4,3,8⟩ 0 := Guard.seed rfl

private theorem o4v4087 : Guard outside4 ⟨4,0,8,7⟩ 0 := Guard.seed rfl

private theorem o4c4486_1 : Guard outside4 ⟨4,4,8,6⟩ 1 :=
  Guard.branch outside4 ⟨4,4,8,6⟩ 0 o4v4486 o4v4561 o4v5438 o4v4885 o4v4087

private theorem o4c4885_2 : Guard outside4 ⟨4,8,8,5⟩ 2 :=
  Guard.branch outside4 ⟨4,8,8,5⟩ 1 o4v4885 o4c8551_1 o4c1448_1 o4c4384_1 o4c4486_1

private theorem o4v5513 : Guard outside4 ⟨5,5,1,3⟩ 0 := Guard.seed rfl

private theorem o4v5012 : Guard outside4 ⟨5,0,1,2⟩ 0 := Guard.seed rfl

private theorem o4c5513_1 : Guard outside4 ⟨5,5,1,3⟩ 1 :=
  Guard.branch outside4 ⟨5,5,1,3⟩ 0 o4v5513 o4v5438 o4v4561 o4v5114 o4v5012

private theorem o4c5114_2 : Guard outside4 ⟨5,1,1,4⟩ 2 :=
  Guard.branch outside4 ⟨5,1,1,4⟩ 1 o4v5114 o4c1448_1 o4c8551_1 o4c5615_1 o4c5513_1

private theorem o4v5835 : Guard outside4 ⟨5,8,3,5⟩ 0 := Guard.seed rfl

private theorem o4v5332 : Guard outside4 ⟨5,3,3,2⟩ 0 := Guard.seed rfl

private theorem o4c5835_1 : Guard outside4 ⟨5,8,3,5⟩ 1 :=
  Guard.branch outside4 ⟨5,8,3,5⟩ 0 o4v5835 o4v8456 o4v1543 o4v5438 o4v5332

private theorem o4v4164 : Guard outside4 ⟨4,1,6,4⟩ 0 := Guard.seed rfl

private theorem o4v4667 : Guard outside4 ⟨4,6,6,7⟩ 0 := Guard.seed rfl

private theorem o4c4164_1 : Guard outside4 ⟨4,1,6,4⟩ 1 :=
  Guard.branch outside4 ⟨4,1,6,4⟩ 0 o4v4164 o4v1543 o4v8456 o4v4561 o4v4667

private theorem o4v1647 : Guard outside4 ⟨1,6,4,7⟩ 0 := Guard.seed rfl

private theorem o4v6875 : Guard outside4 ⟨6,8,7,5⟩ 0 := Guard.seed rfl

private theorem o4v3124 : Guard outside4 ⟨3,1,2,4⟩ 0 := Guard.seed rfl

private theorem o4v1742 : Guard outside4 ⟨1,7,4,2⟩ 0 := Guard.seed rfl

private theorem o4c1647_1 : Guard outside4 ⟨1,6,4,7⟩ 1 :=
  Guard.branch outside4 ⟨1,6,4,7⟩ 0 o4v1647 o4v6875 o4v3124 o4v1742 o4v1543

private theorem o4c1543_2 : Guard outside4 ⟨1,5,4,3⟩ 2 :=
  Guard.branch outside4 ⟨1,5,4,3⟩ 1 o4v1543 o4c5835_1 o4c4164_1 o4c1647_1 o4c1448_1

private theorem o4c1448_3 : Guard outside4 ⟨1,4,4,8⟩ 3 :=
  Guard.branch outside4 ⟨1,4,4,8⟩ 2 o4v1448 o4c4885_2 o4c5114_2 o4c1543_2 o4c1344_2

private theorem o4v2105 : Guard outside4 ⟨2,1,0,5⟩ 0 := Guard.seed rfl

private theorem o4v1750 : Guard outside4 ⟨1,7,5,0⟩ 0 := Guard.seed rfl

private theorem o4v8240 : Guard outside4 ⟨8,2,4,0⟩ 0 := Guard.seed rfl

private theorem o4v2305 : Guard outside4 ⟨2,3,0,5⟩ 0 := Guard.seed rfl

private theorem o4c2105_1 : Guard outside4 ⟨2,1,0,5⟩ 1 :=
  Guard.branch outside4 ⟨2,1,0,5⟩ 0 o4v2105 o4v1750 o4v8240 o4v2305 o4v2805

private theorem o4c2805_2 : Guard outside4 ⟨2,8,0,5⟩ 2 :=
  Guard.branch outside4 ⟨2,8,0,5⟩ 1 o4v2805 o4c8750_1 o4c1240_1 o4c2105_1 o4c2605_1

private theorem o4v7804 : Guard outside4 ⟨7,8,0,4⟩ 0 := Guard.seed rfl

private theorem o4v7604 : Guard outside4 ⟨7,6,0,4⟩ 0 := Guard.seed rfl

private theorem o4c7804_1 : Guard outside4 ⟨7,8,0,4⟩ 1 :=
  Guard.branch outside4 ⟨7,8,0,4⟩ 0 o4v7804 o4v8240 o4v1750 o4v7604 o4v7104

private theorem o4c7104_2 : Guard outside4 ⟨7,1,0,4⟩ 2 :=
  Guard.branch outside4 ⟨7,1,0,4⟩ 1 o4v7104 o4c1240_1 o4c8750_1 o4c7804_1 o4c7304_1

private theorem o4v1855 : Guard outside4 ⟨1,8,5,5⟩ 0 := Guard.seed rfl

private theorem o4v1051 : Guard outside4 ⟨1,0,5,1⟩ 0 := Guard.seed rfl

private theorem o4c1855_1 : Guard outside4 ⟨1,8,5,5⟩ 1 :=
  Guard.branch outside4 ⟨1,8,5,5⟩ 0 o4v1855 o4v8854 o4v1145 o4v1051 o4v1750

private theorem o4v8144 : Guard outside4 ⟨8,1,4,4⟩ 0 := Guard.seed rfl

private theorem o4v8048 : Guard outside4 ⟨8,0,4,8⟩ 0 := Guard.seed rfl

private theorem o4c8144_1 : Guard outside4 ⟨8,1,4,4⟩ 1 :=
  Guard.branch outside4 ⟨8,1,4,4⟩ 0 o4v8144 o4v1145 o4v8854 o4v8048 o4v8240

private theorem o4v1041 : Guard outside4 ⟨1,0,4,1⟩ 0 := Guard.seed rfl

private theorem o4v0815 : Guard outside4 ⟨0,8,1,5⟩ 0 := Guard.seed rfl

private theorem o4v0184 : Guard outside4 ⟨0,1,8,4⟩ 0 := Guard.seed rfl

private theorem o4v1846 : Guard outside4 ⟨1,8,4,6⟩ 0 := Guard.seed rfl

private theorem o4c1041_1 : Guard outside4 ⟨1,0,4,1⟩ 1 :=
  Guard.branch outside4 ⟨1,0,4,1⟩ 0 o4v1041 o4v0815 o4v0184 o4v1145 o4v1846

private theorem o4c1145_2 : Guard outside4 ⟨1,1,4,5⟩ 2 :=
  Guard.branch outside4 ⟨1,1,4,5⟩ 1 o4v1145 o4c1855_1 o4c8144_1 o4c1240_1 o4c1041_1

private theorem o4c1240_3 : Guard outside4 ⟨1,2,4,0⟩ 3 :=
  Guard.branch outside4 ⟨1,2,4,0⟩ 2 o4v1240 o4c2805_2 o4c7104_2 o4c1344_2 o4c1145_2

private theorem o4c1344_4 : Guard outside4 ⟨1,3,4,4⟩ 4 :=
  Guard.branch outside4 ⟨1,3,4,4⟩ 3 o4v1344 o4c3845_3 o4c6154_3 o4c1448_3 o4c1240_3

private theorem o4v8058 : Guard outside4 ⟨8,0,5,8⟩ 0 := Guard.seed rfl

private theorem o4v8153 : Guard outside4 ⟨8,1,5,3⟩ 0 := Guard.seed rfl

private theorem o4c8058_1 : Guard outside4 ⟨8,0,5,8⟩ 1 :=
  Guard.branch outside4 ⟨8,0,5,8⟩ 0 o4v8058 o4v0184 o4v0815 o4v8854 o4v8153

private theorem o4c8854_2 : Guard outside4 ⟨8,8,5,4⟩ 2 :=
  Guard.branch outside4 ⟨8,8,5,4⟩ 1 o4v8854 o4c8144_1 o4c1855_1 o4c8750_1 o4c8058_1

private theorem o4c8750_3 : Guard outside4 ⟨8,7,5,0⟩ 3 :=
  Guard.branch outside4 ⟨8,7,5,0⟩ 2 o4v8750 o4c7104_2 o4c2805_2 o4c8655_2 o4c8854_2

private theorem o4v1654 : Guard outside4 ⟨1,6,5,4⟩ 0 := Guard.seed rfl

private theorem o4v6844 : Guard outside4 ⟨6,8,4,4⟩ 0 := Guard.seed rfl

private theorem o4v3155 : Guard outside4 ⟨3,1,5,5⟩ 0 := Guard.seed rfl

private theorem o4v1558 : Guard outside4 ⟨1,5,5,8⟩ 0 := Guard.seed rfl

private theorem o4c1654_1 : Guard outside4 ⟨1,6,5,4⟩ 1 :=
  Guard.branch outside4 ⟨1,6,5,4⟩ 0 o4v1654 o4v6844 o4v3155 o4v1750 o4v1558

private theorem o4c1750_2 : Guard outside4 ⟨1,7,5,0⟩ 2 :=
  Guard.branch outside4 ⟨1,7,5,0⟩ 1 o4v1750 o4c7804_1 o4c2105_1 o4c1855_1 o4c1654_1

private theorem o4v8345 : Guard outside4 ⟨8,3,4,5⟩ 0 := Guard.seed rfl

private theorem o4v8441 : Guard outside4 ⟨8,4,4,1⟩ 0 := Guard.seed rfl

private theorem o4c8345_1 : Guard outside4 ⟨8,3,4,5⟩ 1 :=
  Guard.branch outside4 ⟨8,3,4,5⟩ 0 o4v8345 o4v3155 o4v6844 o4v8240 o4v8441

private theorem o4c8240_2 : Guard outside4 ⟨8,2,4,0⟩ 2 :=
  Guard.branch outside4 ⟨8,2,4,0⟩ 1 o4v8240 o4c2105_1 o4c7804_1 o4c8144_1 o4c8345_1

private theorem o4v3750 : Guard outside4 ⟨3,7,5,0⟩ 0 := Guard.seed rfl

private theorem o4v3454 : Guard outside4 ⟨3,4,5,4⟩ 0 := Guard.seed rfl

private theorem o4c3750_1 : Guard outside4 ⟨3,7,5,0⟩ 1 :=
  Guard.branch outside4 ⟨3,7,5,0⟩ 0 o4v3750 o4v7604 o4v2305 o4v3155 o4v3454

private theorem o4v6240 : Guard outside4 ⟨6,2,4,0⟩ 0 := Guard.seed rfl

private theorem o4v6545 : Guard outside4 ⟨6,5,4,5⟩ 0 := Guard.seed rfl

private theorem o4c6240_1 : Guard outside4 ⟨6,2,4,0⟩ 1 :=
  Guard.branch outside4 ⟨6,2,4,0⟩ 0 o4v6240 o4v2305 o4v7604 o4v6844 o4v6545

private theorem o4v2505 : Guard outside4 ⟨2,5,0,5⟩ 0 := Guard.seed rfl

private theorem o4v5750 : Guard outside4 ⟨5,7,5,0⟩ 0 := Guard.seed rfl

private theorem o4v4240 : Guard outside4 ⟨4,2,4,0⟩ 0 := Guard.seed rfl

private theorem o4v2705 : Guard outside4 ⟨2,7,0,5⟩ 0 := Guard.seed rfl

private theorem o4c2505_1 : Guard outside4 ⟨2,5,0,5⟩ 1 :=
  Guard.branch outside4 ⟨2,5,0,5⟩ 0 o4v2505 o4v5750 o4v4240 o4v2705 o4v2305

private theorem o4c2305_2 : Guard outside4 ⟨2,3,0,5⟩ 2 :=
  Guard.branch outside4 ⟨2,3,0,5⟩ 1 o4v2305 o4c3750_1 o4c6240_1 o4c2505_1 o4c2105_1

private theorem o4c2105_3 : Guard outside4 ⟨2,1,0,5⟩ 3 :=
  Guard.branch outside4 ⟨2,1,0,5⟩ 2 o4v2105 o4c1750_2 o4c8240_2 o4c2305_2 o4c2805_2

private theorem o4v4750 : Guard outside4 ⟨4,7,5,0⟩ 0 := Guard.seed rfl

private theorem o4v4255 : Guard outside4 ⟨4,2,5,5⟩ 0 := Guard.seed rfl

private theorem o4c4750_1 : Guard outside4 ⟨4,7,5,0⟩ 1 :=
  Guard.branch outside4 ⟨4,7,5,0⟩ 0 o4v4750 o4v7504 o4v2405 o4v4255 o4v4354

private theorem o4v5240 : Guard outside4 ⟨5,2,4,0⟩ 0 := Guard.seed rfl

private theorem o4v5744 : Guard outside4 ⟨5,7,4,4⟩ 0 := Guard.seed rfl

private theorem o4c5240_1 : Guard outside4 ⟨5,2,4,0⟩ 1 :=
  Guard.branch outside4 ⟨5,2,4,0⟩ 0 o4v5240 o4v2405 o4v7504 o4v5744 o4v5645

private theorem o4v2205 : Guard outside4 ⟨2,2,0,5⟩ 0 := Guard.seed rfl

private theorem o4v2750 : Guard outside4 ⟨2,7,5,0⟩ 0 := Guard.seed rfl

private theorem o4v7240 : Guard outside4 ⟨7,2,4,0⟩ 0 := Guard.seed rfl

private theorem o4v2005 : Guard outside4 ⟨2,0,0,5⟩ 0 := Guard.seed rfl

private theorem o4c2205_1 : Guard outside4 ⟨2,2,0,5⟩ 1 :=
  Guard.branch outside4 ⟨2,2,0,5⟩ 0 o4v2205 o4v2750 o4v7240 o4v2405 o4v2005

private theorem o4c2405_2 : Guard outside4 ⟨2,4,0,5⟩ 2 :=
  Guard.branch outside4 ⟨2,4,0,5⟩ 1 o4v2405 o4c4750_1 o4c5240_1 o4c2605_1 o4c2205_1

private theorem o4c2605_3 : Guard outside4 ⟨2,6,0,5⟩ 3 :=
  Guard.branch outside4 ⟨2,6,0,5⟩ 2 o4v2605 o4c6750_2 o4c3240_2 o4c2805_2 o4c2405_2

private theorem o4c2805_4 : Guard outside4 ⟨2,8,0,5⟩ 4 :=
  Guard.branch outside4 ⟨2,8,0,5⟩ 3 o4v2805 o4c8750_3 o4c1240_3 o4c2105_3 o4c2605_3

private theorem o4v7404 : Guard outside4 ⟨7,4,0,4⟩ 0 := Guard.seed rfl

private theorem o4v7204 : Guard outside4 ⟨7,2,0,4⟩ 0 := Guard.seed rfl

private theorem o4c7404_1 : Guard outside4 ⟨7,4,0,4⟩ 1 :=
  Guard.branch outside4 ⟨7,4,0,4⟩ 0 o4v7404 o4v4240 o4v5750 o4v7204 o4v7604

private theorem o4c7604_2 : Guard outside4 ⟨7,6,0,4⟩ 2 :=
  Guard.branch outside4 ⟨7,6,0,4⟩ 1 o4v7604 o4c6240_1 o4c3750_1 o4c7404_1 o4c7804_1

private theorem o4c7804_3 : Guard outside4 ⟨7,8,0,4⟩ 3 :=
  Guard.branch outside4 ⟨7,8,0,4⟩ 2 o4v7804 o4c8240_2 o4c1750_2 o4c7604_2 o4c7104_2

private theorem o4v7704 : Guard outside4 ⟨7,7,0,4⟩ 0 := Guard.seed rfl

private theorem o4v7004 : Guard outside4 ⟨7,0,0,4⟩ 0 := Guard.seed rfl

private theorem o4c7704_1 : Guard outside4 ⟨7,7,0,4⟩ 1 :=
  Guard.branch outside4 ⟨7,7,0,4⟩ 0 o4v7704 o4v7240 o4v2750 o4v7504 o4v7004

private theorem o4c7504_2 : Guard outside4 ⟨7,5,0,4⟩ 2 :=
  Guard.branch outside4 ⟨7,5,0,4⟩ 1 o4v7504 o4c5240_1 o4c4750_1 o4c7304_1 o4c7704_1

private theorem o4c7304_3 : Guard outside4 ⟨7,3,0,4⟩ 3 :=
  Guard.branch outside4 ⟨7,3,0,4⟩ 2 o4v7304 o4c3240_2 o4c6750_2 o4c7104_2 o4c7504_2

private theorem o4c7104_4 : Guard outside4 ⟨7,1,0,4⟩ 4 :=
  Guard.branch outside4 ⟨7,1,0,4⟩ 3 o4v7104 o4c1240_3 o4c8750_3 o4c7804_3 o4c7304_3

private theorem o4c1344_1 : Guard outside4 ⟨1,3,4,4⟩ 1 :=
  Guard.branch outside4 ⟨1,3,4,4⟩ 0 o4v1344 o4v3845 o4v6154 o4v1448 o4v1240

private theorem o4c8655_1 : Guard outside4 ⟨8,6,5,5⟩ 1 :=
  Guard.branch outside4 ⟨8,6,5,5⟩ 0 o4v8655 o4v6154 o4v3845 o4v8551 o4v8750

private theorem o4c6750_1 : Guard outside4 ⟨6,7,5,0⟩ 1 :=
  Guard.branch outside4 ⟨6,7,5,0⟩ 0 o4v6750 o4v7304 o4v2605 o4v6455 o4v6154

private theorem o4c6458_1 : Guard outside4 ⟨6,4,5,8⟩ 1 :=
  Guard.branch outside4 ⟨6,4,5,8⟩ 0 o4v6458 o4v4384 o4v5615 o4v6154 o4v6753

private theorem o4c6154_2 : Guard outside4 ⟨6,1,5,4⟩ 2 :=
  Guard.branch outside4 ⟨6,1,5,4⟩ 1 o4v6154 o4c1344_1 o4c8655_1 o4c6750_1 o4c6458_1

private theorem o4c3240_1 : Guard outside4 ⟨3,2,4,0⟩ 1 :=
  Guard.branch outside4 ⟨3,2,4,0⟩ 0 o4v3240 o4v2605 o4v7304 o4v3544 o4v3845

private theorem o4c3541_1 : Guard outside4 ⟨3,5,4,1⟩ 1 :=
  Guard.branch outside4 ⟨3,5,4,1⟩ 0 o4v3541 o4v5615 o4v4384 o4v3845 o4v3246

private theorem o4c3845_2 : Guard outside4 ⟨3,8,4,5⟩ 2 :=
  Guard.branch outside4 ⟨3,8,4,5⟩ 1 o4v3845 o4c8655_1 o4c1344_1 o4c3240_1 o4c3541_1

private theorem o4c5114_1 : Guard outside4 ⟨5,1,1,4⟩ 1 :=
  Guard.branch outside4 ⟨5,1,1,4⟩ 0 o4v5114 o4v1448 o4v8551 o4v5615 o4v5513

private theorem o4c4885_1 : Guard outside4 ⟨4,8,8,5⟩ 1 :=
  Guard.branch outside4 ⟨4,8,8,5⟩ 0 o4v4885 o4v8551 o4v1448 o4v4384 o4v4486

private theorem o4v8352 : Guard outside4 ⟨8,3,5,2⟩ 0 := Guard.seed rfl

private theorem o4c8456_1 : Guard outside4 ⟨8,4,5,6⟩ 1 :=
  Guard.branch outside4 ⟨8,4,5,6⟩ 0 o4v8456 o4v4164 o4v5835 o4v8352 o4v8551

private theorem o4c8551_2 : Guard outside4 ⟨8,5,5,1⟩ 2 :=
  Guard.branch outside4 ⟨8,5,5,1⟩ 1 o4v8551 o4c5114_1 o4c4885_1 o4c8456_1 o4c8655_1

private theorem o4c7104_1 : Guard outside4 ⟨7,1,0,4⟩ 1 :=
  Guard.branch outside4 ⟨7,1,0,4⟩ 0 o4v7104 o4v1240 o4v8750 o4v7804 o4v7304

private theorem o4c2805_1 : Guard outside4 ⟨2,8,0,5⟩ 1 :=
  Guard.branch outside4 ⟨2,8,0,5⟩ 0 o4v2805 o4v8750 o4v1240 o4v2105 o4v2605

private theorem o4c8854_1 : Guard outside4 ⟨8,8,5,4⟩ 1 :=
  Guard.branch outside4 ⟨8,8,5,4⟩ 0 o4v8854 o4v8144 o4v1855 o4v8750 o4v8058

private theorem o4c8750_2 : Guard outside4 ⟨8,7,5,0⟩ 2 :=
  Guard.branch outside4 ⟨8,7,5,0⟩ 1 o4v8750 o4c7104_1 o4c2805_1 o4c8655_1 o4c8854_1

private theorem o4c8655_3 : Guard outside4 ⟨8,6,5,5⟩ 3 :=
  Guard.branch outside4 ⟨8,6,5,5⟩ 2 o4v8655 o4c6154_2 o4c3845_2 o4c8551_2 o4c8750_2

private theorem o4c1543_1 : Guard outside4 ⟨1,5,4,3⟩ 1 :=
  Guard.branch outside4 ⟨1,5,4,3⟩ 0 o4v1543 o4v5835 o4v4164 o4v1647 o4v1448

private theorem o4c1448_2 : Guard outside4 ⟨1,4,4,8⟩ 2 :=
  Guard.branch outside4 ⟨1,4,4,8⟩ 1 o4v1448 o4c4885_1 o4c5114_1 o4c1543_1 o4c1344_1

private theorem o4c1145_1 : Guard outside4 ⟨1,1,4,5⟩ 1 :=
  Guard.branch outside4 ⟨1,1,4,5⟩ 0 o4v1145 o4v1855 o4v8144 o4v1240 o4v1041

private theorem o4c1240_2 : Guard outside4 ⟨1,2,4,0⟩ 2 :=
  Guard.branch outside4 ⟨1,2,4,0⟩ 1 o4v1240 o4c2805_1 o4c7104_1 o4c1344_1 o4c1145_1

private theorem o4c1344_3 : Guard outside4 ⟨1,3,4,4⟩ 3 :=
  Guard.branch outside4 ⟨1,3,4,4⟩ 2 o4v1344 o4c3845_2 o4c6154_2 o4c1448_2 o4c1240_2

private theorem o4c2405_1 : Guard outside4 ⟨2,4,0,5⟩ 1 :=
  Guard.branch outside4 ⟨2,4,0,5⟩ 0 o4v2405 o4v4750 o4v5240 o4v2605 o4v2205

private theorem o4c2605_2 : Guard outside4 ⟨2,6,0,5⟩ 2 :=
  Guard.branch outside4 ⟨2,6,0,5⟩ 1 o4v2605 o4c6750_1 o4c3240_1 o4c2805_1 o4c2405_1

private theorem o4c7504_1 : Guard outside4 ⟨7,5,0,4⟩ 1 :=
  Guard.branch outside4 ⟨7,5,0,4⟩ 0 o4v7504 o4v5240 o4v4750 o4v7304 o4v7704

private theorem o4c7304_2 : Guard outside4 ⟨7,3,0,4⟩ 2 :=
  Guard.branch outside4 ⟨7,3,0,4⟩ 1 o4v7304 o4c3240_1 o4c6750_1 o4c7104_1 o4c7504_1

private theorem o4v5141 : Guard outside4 ⟨5,1,4,1⟩ 0 := Guard.seed rfl

private theorem o4c5645_1 : Guard outside4 ⟨5,6,4,5⟩ 1 :=
  Guard.branch outside4 ⟨5,6,4,5⟩ 0 o4v5645 o4v6455 o4v3544 o4v5240 o4v5141

private theorem o4v4858 : Guard outside4 ⟨4,8,5,8⟩ 0 := Guard.seed rfl

private theorem o4c4354_1 : Guard outside4 ⟨4,3,5,4⟩ 1 :=
  Guard.branch outside4 ⟨4,3,5,4⟩ 0 o4v4354 o4v3544 o4v6455 o4v4750 o4v4858

private theorem o4v8685 : Guard outside4 ⟨8,6,8,5⟩ 0 := Guard.seed rfl

private theorem o4v1314 : Guard outside4 ⟨1,3,1,4⟩ 0 := Guard.seed rfl

private theorem o4v3243 : Guard outside4 ⟨3,2,4,3⟩ 0 := Guard.seed rfl

private theorem o4c3848_1 : Guard outside4 ⟨3,8,4,8⟩ 1 :=
  Guard.branch outside4 ⟨3,8,4,8⟩ 0 o4v3848 o4v8685 o4v1314 o4v3243 o4v3544

private theorem o4c3544_2 : Guard outside4 ⟨3,5,4,4⟩ 2 :=
  Guard.branch outside4 ⟨3,5,4,4⟩ 1 o4v3544 o4c5645_1 o4c4354_1 o4c3848_1 o4c3240_1

private theorem o4c3240_3 : Guard outside4 ⟨3,2,4,0⟩ 3 :=
  Guard.branch outside4 ⟨3,2,4,0⟩ 2 o4v3240 o4c2605_2 o4c7304_2 o4c3544_2 o4c3845_2

private theorem o4v2468 : Guard outside4 ⟨2,4,6,8⟩ 0 := Guard.seed rfl

private theorem o4v7531 : Guard outside4 ⟨7,5,3,1⟩ 0 := Guard.seed rfl

private theorem o4v5717 : Guard outside4 ⟨5,7,1,7⟩ 0 := Guard.seed rfl

private theorem o4c5216_1 : Guard outside4 ⟨5,2,1,6⟩ 1 :=
  Guard.branch outside4 ⟨5,2,1,6⟩ 0 o4v5216 o4v2468 o4v7531 o4v5717 o4v5615

private theorem o4c5615_2 : Guard outside4 ⟨5,6,1,5⟩ 2 :=
  Guard.branch outside4 ⟨5,6,1,5⟩ 1 o4v5615 o4c6458_1 o4c3541_1 o4c5216_1 o4c5114_1

private theorem o4v4282 : Guard outside4 ⟨4,2,8,2⟩ 0 := Guard.seed rfl

private theorem o4c4783_1 : Guard outside4 ⟨4,7,8,3⟩ 1 :=
  Guard.branch outside4 ⟨4,7,8,3⟩ 0 o4v4783 o4v7531 o4v2468 o4v4282 o4v4384

private theorem o4c4384_2 : Guard outside4 ⟨4,3,8,4⟩ 2 :=
  Guard.branch outside4 ⟨4,3,8,4⟩ 1 o4v4384 o4c3541_1 o4c6458_1 o4c4783_1 o4c4885_1

private theorem o4v2862 : Guard outside4 ⟨2,8,6,2⟩ 0 := Guard.seed rfl

private theorem o4c2665_1 : Guard outside4 ⟨2,6,6,5⟩ 1 :=
  Guard.branch outside4 ⟨2,6,6,5⟩ 0 o4v2665 o4v6753 o4v3246 o4v2862 o4v2468

private theorem o4v7137 : Guard outside4 ⟨7,1,3,7⟩ 0 := Guard.seed rfl

private theorem o4c7334_1 : Guard outside4 ⟨7,3,3,4⟩ 1 :=
  Guard.branch outside4 ⟨7,3,3,4⟩ 0 o4v7334 o4v3246 o4v6753 o4v7137 o4v7531

private theorem o4v8625 : Guard outside4 ⟨8,6,2,5⟩ 0 := Guard.seed rfl

private theorem o4v1374 : Guard outside4 ⟨1,3,7,4⟩ 0 := Guard.seed rfl

private theorem o4v3547 : Guard outside4 ⟨3,5,4,7⟩ 0 := Guard.seed rfl

private theorem o4c3842_1 : Guard outside4 ⟨3,8,4,2⟩ 1 :=
  Guard.branch outside4 ⟨3,8,4,2⟩ 0 o4v3842 o4v8625 o4v1374 o4v3246 o4v3547

private theorem o4c3246_2 : Guard outside4 ⟨3,2,4,6⟩ 2 :=
  Guard.branch outside4 ⟨3,2,4,6⟩ 1 o4v3246 o4c2665_1 o4c7334_1 o4c3541_1 o4c3842_1

private theorem o4c3541_3 : Guard outside4 ⟨3,5,4,1⟩ 3 :=
  Guard.branch outside4 ⟨3,5,4,1⟩ 2 o4v3541 o4c5615_2 o4c4384_2 o4c3845_2 o4c3246_2

private theorem o4c3845_4 : Guard outside4 ⟨3,8,4,5⟩ 4 :=
  Guard.branch outside4 ⟨3,8,4,5⟩ 3 o4v3845 o4c8655_3 o4c1344_3 o4c3240_3 o4c3541_3

private theorem o4v6756 : Guard outside4 ⟨6,7,5,6⟩ 0 := Guard.seed rfl

private theorem o4c6151_1 : Guard outside4 ⟨6,1,5,1⟩ 1 :=
  Guard.branch outside4 ⟨6,1,5,1⟩ 0 o4v6151 o4v1314 o4v8685 o4v6756 o4v6455

private theorem o4c6455_2 : Guard outside4 ⟨6,4,5,5⟩ 2 :=
  Guard.branch outside4 ⟨6,4,5,5⟩ 1 o4v6455 o4c4354_1 o4c5645_1 o4c6151_1 o4c6750_1

private theorem o4c6750_3 : Guard outside4 ⟨6,7,5,0⟩ 3 :=
  Guard.branch outside4 ⟨6,7,5,0⟩ 2 o4v6750 o4c7304_2 o4c2605_2 o4c6455_2 o4c6154_2

private theorem o4v6452 : Guard outside4 ⟨6,4,5,2⟩ 0 := Guard.seed rfl

private theorem o4c6157_1 : Guard outside4 ⟨6,1,5,7⟩ 1 :=
  Guard.branch outside4 ⟨6,1,5,7⟩ 0 o4v6157 o4v1374 o4v8625 o4v6753 o4v6452

private theorem o4c6753_2 : Guard outside4 ⟨6,7,5,3⟩ 2 :=
  Guard.branch outside4 ⟨6,7,5,3⟩ 1 o4v6753 o4c7334_1 o4c2665_1 o4c6458_1 o4c6157_1

private theorem o4c6458_3 : Guard outside4 ⟨6,4,5,8⟩ 3 :=
  Guard.branch outside4 ⟨6,4,5,8⟩ 2 o4v6458 o4c4384_2 o4c5615_2 o4c6154_2 o4c6753_2

private theorem o4c6154_4 : Guard outside4 ⟨6,1,5,4⟩ 4 :=
  Guard.branch outside4 ⟨6,1,5,4⟩ 3 o4v6154 o4c1344_3 o4c8655_3 o4c6750_3 o4c6458_3

private theorem o4v4067 : Guard outside4 ⟨4,0,6,7⟩ 0 := Guard.seed rfl

private theorem o4c4561_1 : Guard outside4 ⟨4,5,6,1⟩ 1 :=
  Guard.branch outside4 ⟨4,5,6,1⟩ 0 o4v4561 o4v5513 o4v4486 o4v4067 o4v4164

private theorem o4v5032 : Guard outside4 ⟨5,0,3,2⟩ 0 := Guard.seed rfl

private theorem o4c5438_1 : Guard outside4 ⟨5,4,3,8⟩ 1 :=
  Guard.branch outside4 ⟨5,4,3,8⟩ 0 o4v5438 o4v4486 o4v5513 o4v5032 o4v5835

private theorem o4v0571 : Guard outside4 ⟨0,5,7,1⟩ 0 := Guard.seed rfl

private theorem o4v0428 : Guard outside4 ⟨0,4,2,8⟩ 0 := Guard.seed rfl

private theorem o4v4588 : Guard outside4 ⟨4,5,8,8⟩ 0 := Guard.seed rfl

private theorem o4c4087_1 : Guard outside4 ⟨4,0,8,7⟩ 1 :=
  Guard.branch outside4 ⟨4,0,8,7⟩ 0 o4v4087 o4v0571 o4v0428 o4v4486 o4v4588

private theorem o4c4486_2 : Guard outside4 ⟨4,4,8,6⟩ 2 :=
  Guard.branch outside4 ⟨4,4,8,6⟩ 1 o4v4486 o4c4561_1 o4c5438_1 o4c4885_1 o4c4087_1

private theorem o4c4885_3 : Guard outside4 ⟨4,8,8,5⟩ 3 :=
  Guard.branch outside4 ⟨4,8,8,5⟩ 2 o4v4885 o4c8551_2 o4c1448_2 o4c4384_2 o4c4486_2

private theorem o4v5411 : Guard outside4 ⟨5,4,1,1⟩ 0 := Guard.seed rfl

private theorem o4c5012_1 : Guard outside4 ⟨5,0,1,2⟩ 1 :=
  Guard.branch outside4 ⟨5,0,1,2⟩ 0 o4v5012 o4v0428 o4v0571 o4v5513 o4v5411

private theorem o4c5513_2 : Guard outside4 ⟨5,5,1,3⟩ 2 :=
  Guard.branch outside4 ⟨5,5,1,3⟩ 1 o4v5513 o4c5438_1 o4c4561_1 o4c5114_1 o4c5012_1

private theorem o4c5114_3 : Guard outside4 ⟨5,1,1,4⟩ 3 :=
  Guard.branch outside4 ⟨5,1,1,4⟩ 2 o4v5114 o4c1448_2 o4c8551_2 o4c5615_2 o4c5513_2

private theorem o4v3426 : Guard outside4 ⟨3,4,2,6⟩ 0 := Guard.seed rfl

private theorem o4v6573 : Guard outside4 ⟨6,5,7,3⟩ 0 := Guard.seed rfl

private theorem o4v5738 : Guard outside4 ⟨5,7,3,8⟩ 0 := Guard.seed rfl

private theorem o4c5332_1 : Guard outside4 ⟨5,3,3,2⟩ 1 :=
  Guard.branch outside4 ⟨5,3,3,2⟩ 0 o4v5332 o4v3426 o4v6573 o4v5835 o4v5738

private theorem o4c5835_2 : Guard outside4 ⟨5,8,3,5⟩ 2 :=
  Guard.branch outside4 ⟨5,8,3,5⟩ 1 o4v5835 o4c8456_1 o4c1543_1 o4c5438_1 o4c5332_1

private theorem o4v4261 : Guard outside4 ⟨4,2,6,1⟩ 0 := Guard.seed rfl

private theorem o4c4667_1 : Guard outside4 ⟨4,6,6,7⟩ 1 :=
  Guard.branch outside4 ⟨4,6,6,7⟩ 0 o4v4667 o4v6573 o4v3426 o4v4164 o4v4261

private theorem o4c4164_2 : Guard outside4 ⟨4,1,6,4⟩ 2 :=
  Guard.branch outside4 ⟨4,1,6,4⟩ 1 o4v4164 o4c1543_1 o4c8456_1 o4c4561_1 o4c4667_1

private theorem o4v6277 : Guard outside4 ⟨6,2,7,7⟩ 0 := Guard.seed rfl

private theorem o4c6875_1 : Guard outside4 ⟨6,8,7,5⟩ 1 :=
  Guard.branch outside4 ⟨6,8,7,5⟩ 0 o4v6875 o4v8352 o4v1647 o4v6573 o4v6277

private theorem o4v3722 : Guard outside4 ⟨3,7,2,2⟩ 0 := Guard.seed rfl

private theorem o4c3124_1 : Guard outside4 ⟨3,1,2,4⟩ 1 :=
  Guard.branch outside4 ⟨3,1,2,4⟩ 0 o4v3124 o4v1647 o4v8352 o4v3426 o4v3722

private theorem o4v7825 : Guard outside4 ⟨7,8,2,5⟩ 0 := Guard.seed rfl

private theorem o4v2174 : Guard outside4 ⟨2,1,7,4⟩ 0 := Guard.seed rfl

private theorem o4c1742_1 : Guard outside4 ⟨1,7,4,2⟩ 1 :=
  Guard.branch outside4 ⟨1,7,4,2⟩ 0 o4v1742 o4v7825 o4v2174 o4v1846 o4v1647

private theorem o4c1647_2 : Guard outside4 ⟨1,6,4,7⟩ 2 :=
  Guard.branch outside4 ⟨1,6,4,7⟩ 1 o4v1647 o4c6875_1 o4c3124_1 o4c1742_1 o4c1543_1

private theorem o4c1543_3 : Guard outside4 ⟨1,5,4,3⟩ 3 :=
  Guard.branch outside4 ⟨1,5,4,3⟩ 2 o4v1543 o4c5835_2 o4c4164_2 o4c1647_2 o4c1448_2

private theorem o4c1448_4 : Guard outside4 ⟨1,4,4,8⟩ 4 :=
  Guard.branch outside4 ⟨1,4,4,8⟩ 3 o4v1448 o4c4885_3 o4c5114_3 o4c1543_3 o4c1344_3

private theorem o4c8240_1 : Guard outside4 ⟨8,2,4,0⟩ 1 :=
  Guard.branch outside4 ⟨8,2,4,0⟩ 0 o4v8240 o4v2105 o4v7804 o4v8144 o4v8345

private theorem o4c1750_1 : Guard outside4 ⟨1,7,5,0⟩ 1 :=
  Guard.branch outside4 ⟨1,7,5,0⟩ 0 o4v1750 o4v7804 o4v2105 o4v1855 o4v1654

private theorem o4c7604_1 : Guard outside4 ⟨7,6,0,4⟩ 1 :=
  Guard.branch outside4 ⟨7,6,0,4⟩ 0 o4v7604 o4v6240 o4v3750 o4v7404 o4v7804

private theorem o4c7804_2 : Guard outside4 ⟨7,8,0,4⟩ 2 :=
  Guard.branch outside4 ⟨7,8,0,4⟩ 1 o4v7804 o4c8240_1 o4c1750_1 o4c7604_1 o4c7104_1

private theorem o4c2305_1 : Guard outside4 ⟨2,3,0,5⟩ 1 :=
  Guard.branch outside4 ⟨2,3,0,5⟩ 0 o4v2305 o4v3750 o4v6240 o4v2505 o4v2105

private theorem o4c2105_2 : Guard outside4 ⟨2,1,0,5⟩ 2 :=
  Guard.branch outside4 ⟨2,1,0,5⟩ 1 o4v2105 o4c1750_1 o4c8240_1 o4c2305_1 o4c2805_1

private theorem o4v0814 : Guard outside4 ⟨0,8,1,4⟩ 0 := Guard.seed rfl

private theorem o4v0185 : Guard outside4 ⟨0,1,8,5⟩ 0 := Guard.seed rfl

private theorem o4v1156 : Guard outside4 ⟨1,1,5,6⟩ 0 := Guard.seed rfl

private theorem o4c1051_1 : Guard outside4 ⟨1,0,5,1⟩ 1 :=
  Guard.branch outside4 ⟨1,0,5,1⟩ 0 o4v1051 o4v0814 o4v0185 o4v1156 o4v1855

private theorem o4c1855_2 : Guard outside4 ⟨1,8,5,5⟩ 2 :=
  Guard.branch outside4 ⟨1,8,5,5⟩ 1 o4v1855 o4c8854_1 o4c1145_1 o4c1051_1 o4c1750_1

private theorem o4v6548 : Guard outside4 ⟨6,5,4,8⟩ 0 := Guard.seed rfl

private theorem o4c6844_1 : Guard outside4 ⟨6,8,4,4⟩ 1 :=
  Guard.branch outside4 ⟨6,8,4,4⟩ 0 o4v6844 o4v8345 o4v1654 o4v6548 o4v6240

private theorem o4v3451 : Guard outside4 ⟨3,4,5,1⟩ 0 := Guard.seed rfl

private theorem o4c3155_1 : Guard outside4 ⟨3,1,5,5⟩ 1 :=
  Guard.branch outside4 ⟨3,1,5,5⟩ 0 o4v3155 o4v1654 o4v8345 o4v3451 o4v3750

private theorem o4v5884 : Guard outside4 ⟨5,8,8,4⟩ 0 := Guard.seed rfl

private theorem o4v4115 : Guard outside4 ⟨4,1,1,5⟩ 0 := Guard.seed rfl

private theorem o4v1453 : Guard outside4 ⟨1,4,5,3⟩ 0 := Guard.seed rfl

private theorem o4c1558_1 : Guard outside4 ⟨1,5,5,8⟩ 1 :=
  Guard.branch outside4 ⟨1,5,5,8⟩ 0 o4v1558 o4v5884 o4v4115 o4v1654 o4v1453

private theorem o4c1654_2 : Guard outside4 ⟨1,6,5,4⟩ 2 :=
  Guard.branch outside4 ⟨1,6,5,4⟩ 1 o4v1654 o4c6844_1 o4c3155_1 o4c1750_1 o4c1558_1

private theorem o4c1750_3 : Guard outside4 ⟨1,7,5,0⟩ 3 :=
  Guard.branch outside4 ⟨1,7,5,0⟩ 2 o4v1750 o4c7804_2 o4c2105_2 o4c1855_2 o4c1654_2

private theorem o4v8843 : Guard outside4 ⟨8,8,4,3⟩ 0 := Guard.seed rfl

private theorem o4c8048_1 : Guard outside4 ⟨8,0,4,8⟩ 1 :=
  Guard.branch outside4 ⟨8,0,4,8⟩ 0 o4v8048 o4v0185 o4v0814 o4v8843 o4v8144

private theorem o4c8144_2 : Guard outside4 ⟨8,1,4,4⟩ 2 :=
  Guard.branch outside4 ⟨8,1,4,4⟩ 1 o4v8144 o4c1145_1 o4c8854_1 o4c8048_1 o4c8240_1

private theorem o4v8546 : Guard outside4 ⟨8,5,4,6⟩ 0 := Guard.seed rfl

private theorem o4c8441_1 : Guard outside4 ⟨8,4,4,1⟩ 1 :=
  Guard.branch outside4 ⟨8,4,4,1⟩ 0 o4v8441 o4v4115 o4v5884 o4v8345 o4v8546

private theorem o4c8345_2 : Guard outside4 ⟨8,3,4,5⟩ 2 :=
  Guard.branch outside4 ⟨8,3,4,5⟩ 1 o4v8345 o4c3155_1 o4c6844_1 o4c8240_1 o4c8441_1

private theorem o4c8240_3 : Guard outside4 ⟨8,2,4,0⟩ 3 :=
  Guard.branch outside4 ⟨8,2,4,0⟩ 2 o4v8240 o4c2105_2 o4c7804_2 o4c8144_2 o4c8345_2

private theorem o4v4644 : Guard outside4 ⟨4,6,4,4⟩ 0 := Guard.seed rfl

private theorem o4v5355 : Guard outside4 ⟨5,3,5,5⟩ 0 := Guard.seed rfl

private theorem o4v3158 : Guard outside4 ⟨3,1,5,8⟩ 0 := Guard.seed rfl

private theorem o4c3454_1 : Guard outside4 ⟨3,4,5,4⟩ 1 :=
  Guard.branch outside4 ⟨3,4,5,4⟩ 0 o4v3454 o4v4644 o4v5355 o4v3750 o4v3158

private theorem o4c3750_2 : Guard outside4 ⟨3,7,5,0⟩ 2 :=
  Guard.branch outside4 ⟨3,7,5,0⟩ 1 o4v3750 o4c7604_1 o4c2305_1 o4c3155_1 o4c3454_1

private theorem o4v6841 : Guard outside4 ⟨6,8,4,1⟩ 0 := Guard.seed rfl

private theorem o4c6545_1 : Guard outside4 ⟨6,5,4,5⟩ 1 :=
  Guard.branch outside4 ⟨6,5,4,5⟩ 0 o4v6545 o4v5355 o4v4644 o4v6240 o4v6841

private theorem o4c6240_2 : Guard outside4 ⟨6,2,4,0⟩ 2 :=
  Guard.branch outside4 ⟨6,2,4,0⟩ 1 o4v6240 o4c2305_1 o4c7604_1 o4c6844_1 o4c6545_1

private theorem o4v5254 : Guard outside4 ⟨5,2,5,4⟩ 0 := Guard.seed rfl

private theorem o4c5750_1 : Guard outside4 ⟨5,7,5,0⟩ 1 :=
  Guard.branch outside4 ⟨5,7,5,0⟩ 0 o4v5750 o4v7404 o4v2505 o4v5355 o4v5254

private theorem o4v4745 : Guard outside4 ⟨4,7,4,5⟩ 0 := Guard.seed rfl

private theorem o4c4240_1 : Guard outside4 ⟨4,2,4,0⟩ 1 :=
  Guard.branch outside4 ⟨4,2,4,0⟩ 0 o4v4240 o4v2505 o4v7404 o4v4644 o4v4745

private theorem o4v7750 : Guard outside4 ⟨7,7,5,0⟩ 0 := Guard.seed rfl

private theorem o4v2240 : Guard outside4 ⟨2,2,4,0⟩ 0 := Guard.seed rfl

private theorem o4c2705_1 : Guard outside4 ⟨2,7,0,5⟩ 1 :=
  Guard.branch outside4 ⟨2,7,0,5⟩ 0 o4v2705 o4v7750 o4v2240 o4v2005 o4v2505

private theorem o4c2505_2 : Guard outside4 ⟨2,5,0,5⟩ 2 :=
  Guard.branch outside4 ⟨2,5,0,5⟩ 1 o4v2505 o4c5750_1 o4c4240_1 o4c2705_1 o4c2305_1

private theorem o4c2305_3 : Guard outside4 ⟨2,3,0,5⟩ 3 :=
  Guard.branch outside4 ⟨2,3,0,5⟩ 2 o4v2305 o4c3750_2 o4c6240_2 o4c2505_2 o4c2105_2

private theorem o4c2805_3 : Guard outside4 ⟨2,8,0,5⟩ 3 :=
  Guard.branch outside4 ⟨2,8,0,5⟩ 2 o4v2805 o4c8750_2 o4c1240_2 o4c2105_2 o4c2605_2

private theorem o4c2105_4 : Guard outside4 ⟨2,1,0,5⟩ 4 :=
  Guard.branch outside4 ⟨2,1,0,5⟩ 3 o4v2105 o4c1750_3 o4c8240_3 o4c2305_3 o4c2805_3

private theorem o4v2554 : Guard outside4 ⟨2,5,5,4⟩ 0 := Guard.seed rfl

private theorem o4v7445 : Guard outside4 ⟨7,4,4,5⟩ 0 := Guard.seed rfl

private theorem o4v4651 : Guard outside4 ⟨4,6,5,1⟩ 0 := Guard.seed rfl

private theorem o4c4255_1 : Guard outside4 ⟨4,2,5,5⟩ 1 :=
  Guard.branch outside4 ⟨4,2,5,5⟩ 0 o4v4255 o4v2554 o4v7445 o4v4651 o4v4750

private theorem o4c4750_2 : Guard outside4 ⟨4,7,5,0⟩ 2 :=
  Guard.branch outside4 ⟨4,7,5,0⟩ 1 o4v4750 o4c7504_1 o4c2405_1 o4c4255_1 o4c4354_1

private theorem o4v5348 : Guard outside4 ⟨5,3,4,8⟩ 0 := Guard.seed rfl

private theorem o4c5744_1 : Guard outside4 ⟨5,7,4,4⟩ 1 :=
  Guard.branch outside4 ⟨5,7,4,4⟩ 0 o4v5744 o4v7445 o4v2554 o4v5348 o4v5240

private theorem o4c5240_2 : Guard outside4 ⟨5,2,4,0⟩ 2 :=
  Guard.branch outside4 ⟨5,2,4,0⟩ 1 o4v5240 o4c2405_1 o4c7504_1 o4c5744_1 o4c5645_1

private theorem o4v2055 : Guard outside4 ⟨2,0,5,5⟩ 0 := Guard.seed rfl

private theorem o4c2750_1 : Guard outside4 ⟨2,7,5,0⟩ 1 :=
  Guard.branch outside4 ⟨2,7,5,0⟩ 0 o4v2750 o4v7704 o4v2205 o4v2055 o4v2554

private theorem o4v7044 : Guard outside4 ⟨7,0,4,4⟩ 0 := Guard.seed rfl

private theorem o4c7240_1 : Guard outside4 ⟨7,2,4,0⟩ 1 :=
  Guard.branch outside4 ⟨7,2,4,0⟩ 0 o4v7240 o4v2205 o4v7704 o4v7044 o4v7445

private theorem o4v0750 : Guard outside4 ⟨0,7,5,0⟩ 0 := Guard.seed rfl

private theorem o4v0240 : Guard outside4 ⟨0,2,4,0⟩ 0 := Guard.seed rfl

private theorem o4c2005_1 : Guard outside4 ⟨2,0,0,5⟩ 1 :=
  Guard.branch outside4 ⟨2,0,0,5⟩ 0 o4v2005 o4v0750 o4v0240 o4v2205 o4v2705

private theorem o4c2205_2 : Guard outside4 ⟨2,2,0,5⟩ 2 :=
  Guard.branch outside4 ⟨2,2,0,5⟩ 1 o4v2205 o4c2750_1 o4c7240_1 o4c2405_1 o4c2005_1

private theorem o4c2405_3 : Guard outside4 ⟨2,4,0,5⟩ 3 :=
  Guard.branch outside4 ⟨2,4,0,5⟩ 2 o4v2405 o4c4750_2 o4c5240_2 o4c2605_2 o4c2205_2

private theorem o4c2605_4 : Guard outside4 ⟨2,6,0,5⟩ 4 :=
  Guard.branch outside4 ⟨2,6,0,5⟩ 3 o4v2605 o4c6750_3 o4c3240_3 o4c2805_3 o4c2405_3

private theorem o4c7204_1 : Guard outside4 ⟨7,2,0,4⟩ 1 :=
  Guard.branch outside4 ⟨7,2,0,4⟩ 0 o4v7204 o4v2240 o4v7750 o4v7004 o4v7404

private theorem o4c7404_2 : Guard outside4 ⟨7,4,0,4⟩ 2 :=
  Guard.branch outside4 ⟨7,4,0,4⟩ 1 o4v7404 o4c4240_1 o4c5750_1 o4c7204_1 o4c7604_1

private theorem o4c7604_3 : Guard outside4 ⟨7,6,0,4⟩ 3 :=
  Guard.branch outside4 ⟨7,6,0,4⟩ 2 o4v7604 o4c6240_2 o4c3750_2 o4c7404_2 o4c7804_2

private theorem o4c7104_3 : Guard outside4 ⟨7,1,0,4⟩ 3 :=
  Guard.branch outside4 ⟨7,1,0,4⟩ 2 o4v7104 o4c1240_2 o4c8750_2 o4c7804_2 o4c7304_2

private theorem o4c7804_4 : Guard outside4 ⟨7,8,0,4⟩ 4 :=
  Guard.branch outside4 ⟨7,8,0,4⟩ 3 o4v7804 o4c8240_3 o4c1750_3 o4c7604_3 o4c7104_3

private theorem o4c7004_1 : Guard outside4 ⟨7,0,0,4⟩ 1 :=
  Guard.branch outside4 ⟨7,0,0,4⟩ 0 o4v7004 o4v0240 o4v0750 o4v7704 o4v7204

private theorem o4c7704_2 : Guard outside4 ⟨7,7,0,4⟩ 2 :=
  Guard.branch outside4 ⟨7,7,0,4⟩ 1 o4v7704 o4c7240_1 o4c2750_1 o4c7504_1 o4c7004_1

private theorem o4c7504_3 : Guard outside4 ⟨7,5,0,4⟩ 3 :=
  Guard.branch outside4 ⟨7,5,0,4⟩ 2 o4v7504 o4c5240_2 o4c4750_2 o4c7304_2 o4c7704_2

private theorem o4c7304_4 : Guard outside4 ⟨7,3,0,4⟩ 4 :=
  Guard.branch outside4 ⟨7,3,0,4⟩ 3 o4v7304 o4c3240_3 o4c6750_3 o4c7104_3 o4c7504_3

theorem cut_x₁ : allPaths nbr outside4 ⟨1,3,4,4⟩ 4 = true := o4c1344_4.passed
theorem cut_x₂ : allPaths nbr outside4 ⟨2,8,0,5⟩ 4 = true := o4c2805_4.passed
theorem cut_x₃ : allPaths nbr outside4 ⟨7,1,0,4⟩ 4 = true := o4c7104_4.passed
theorem cut_z₁ : allPaths nbr outside4 ⟨3,8,4,5⟩ 4 = true := o4c3845_4.passed
theorem cut_z₂ : allPaths nbr outside4 ⟨6,1,5,4⟩ 4 = true := o4c6154_4.passed
theorem cut_z₃ : allPaths nbr outside4 ⟨1,4,4,8⟩ 4 = true := o4c1448_4.passed
theorem cut_z₄ : allPaths nbr outside4 ⟨2,1,0,5⟩ 4 = true := o4c2105_4.passed
theorem cut_z₅ : allPaths nbr outside4 ⟨2,6,0,5⟩ 4 = true := o4c2605_4.passed
theorem cut_z₆ : allPaths nbr outside4 ⟨7,8,0,4⟩ 4 = true := o4c7804_4.passed
theorem cut_z₇ : allPaths nbr outside4 ⟨7,3,0,4⟩ 4 = true := o4c7304_4.passed

#print axioms cut_x₁
end MO515077.HallNine
