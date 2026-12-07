import NumericGeometry

namespace W402.LongestPath.Adaptive.Test03

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_inside : selectPath (⟨[2,5,2], 0⟩ : SmallGraph) 0 128 0 (List.range 3) = [0,1,2] := by decide +kernel

end W402.LongestPath.Adaptive.Test03

#print axioms W402.LongestPath.Adaptive.Test03.physical_inside

namespace W402.LongestPath.Adaptive.Test06

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_inside : selectPath (⟨[2,5,10,20,40,16], 0⟩ : SmallGraph) 0 128 0 (List.range 6) = [0,1,2,3,4,5] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_map : imageWord (⟨[18,5,10,20,41,16], 0⟩ : SmallGraph) (⟨[34,37,10,20,40,19], 1⟩ : SmallGraph) 6 12 = 0x110c85 := by decide +kernel

end W402.LongestPath.Adaptive.Test06

#print axioms W402.LongestPath.Adaptive.Test06.physical_inside
#print axioms W402.LongestPath.Adaptive.Test06.physical_map

namespace W402.LongestPath.Adaptive.Test10

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_inside : selectPath (⟨[6,517,11,20,40,80,160,320,640,258], 1⟩ : SmallGraph) 6 128 8 (List.range 10) = [6,5,4,3,2,0,1,9,8,7] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_map : imageWord (⟨[18,5,10,20,41,80,160,320,640,256], 0⟩ : SmallGraph) (⟨[546,37,10,20,40,83,160,320,640,257], 0⟩ : SmallGraph) 10 43 = 0x941cc520c41 := by decide +kernel

end W402.LongestPath.Adaptive.Test10

#print axioms W402.LongestPath.Adaptive.Test10.physical_inside
#print axioms W402.LongestPath.Adaptive.Test10.physical_map

namespace W402.LongestPath.Adaptive.Test12

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_inside : selectPath (⟨[6,37,11,20,552,82,2208,320,640,1296,2560,1088], 257⟩ : SmallGraph) 3 128 26 (List.range 12) = [8,7,6,11,10,9,4,5,1,0,2,3] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_map : imageWord (⟨[6,5,11,20,40,80,160,320,640,1280,2560,1024], 0⟩ : SmallGraph) (⟨[274,5,10,532,41,80,160,832,641,3464,2560,1536], 68⟩ : SmallGraph) 12 361 = 0x443214c74254b := by decide +kernel

end W402.LongestPath.Adaptive.Test12

#print axioms W402.LongestPath.Adaptive.Test12.physical_inside
#print axioms W402.LongestPath.Adaptive.Test12.physical_map

namespace W402.LongestPath.Adaptive.Test14

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_inside : selectPath (⟨[518,2053,11,20,40,80,160,320,1664,9473,2816,5122,10240,4608], 136⟩ : SmallGraph) 4 128 196 (List.range 14) = [3,2,1,0,9,13,12,11,10,8,7,6,5,4] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_map : imageWord (⟨[6,5,11,20,40,80,160,320,640,1280,2560,5120,10240,4096], 0⟩ : SmallGraph) (⟨[18,5,10,276,41,1104,160,2368,648,1280,2592,13440,10240,6144], 5⟩ : SmallGraph) 14 449 = 0x110c8531d0952d8d := by decide +kernel

end W402.LongestPath.Adaptive.Test14

#print axioms W402.LongestPath.Adaptive.Test14.physical_inside
#print axioms W402.LongestPath.Adaptive.Test14.physical_map

namespace W402.LongestPath.Adaptive.Test15

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_inside : selectPath (⟨[6,69,11,20,40,1104,162,2368,17024,1280,2592,5248,10240,20480,8448], 513⟩ : SmallGraph) 3 128 440 (List.range 15) = [3,2,0,1,6,7,11,12,13,14,8,9,10,5,4] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_map : imageWord (⟨[6,5,11,20,40,80,160,320,640,1280,2560,5120,10240,20480,8192], 0⟩ : SmallGraph) (⟨[18,5,10,2068,41,592,4256,320,640,1312,6656,5128,27712,20480,12288], 129⟩ : SmallGraph) 15 961 = 0x22190a63a12a5b1ae := by decide +kernel

end W402.LongestPath.Adaptive.Test15

#print axioms W402.LongestPath.Adaptive.Test15.physical_inside
#print axioms W402.LongestPath.Adaptive.Test15.physical_map

namespace W402.LongestPath.Adaptive.Test16

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_inside : selectPath (⟨[6,517,11,276,1064,8272,160,320,648,1282,35344,5120,10240,20512,40960,17408], 4097⟩ : SmallGraph) 6 128 2126 (List.range 16) = [12,11,10,15,14,13,5,4,3,2,0,1,9,8,7,6] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_map : imageWord (⟨[6,5,11,20,40,80,160,320,640,1280,2560,5120,10240,20480,40960,16384], 0⟩ : SmallGraph) (⟨[18,5,10,532,41,80,1184,320,4736,1288,2624,13312,10496,55296,40960,24576], 33⟩ : SmallGraph) 16 1153 = 0x443214c74254b635cf := by decide +kernel

end W402.LongestPath.Adaptive.Test16

#print axioms W402.LongestPath.Adaptive.Test16.physical_inside
#print axioms W402.LongestPath.Adaptive.Test16.physical_map

namespace W402.LongestPath.Adaptive.Test17

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_inside : selectPath (⟨[70,4101,11,148,40,80,161,65864,640,1280,2560,5120,10242,20480,40960,81920,32896], 2080⟩ : SmallGraph) 4 128 3836 (List.range 17) = [4,5,6,0,1,2,3,7,8,9,10,11,12,13,14,15,16] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_map : imageWord (⟨[6,5,11,20,40,80,160,320,640,1280,2560,5120,10240,20480,40960,81920,32768], 0⟩ : SmallGraph) (⟨[98,517,10,20,552,81,161,320,8832,1298,2560,5120,26624,20736,110592,81920,49152], 0⟩ : SmallGraph) 17 1921 = 0x8864298e84a96c6b9f0 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_outside0 : absolutePath (⟨[18,133,131082,276,41,80,262304,322,66184,9472,526848,70656,10240,20992,40960,1130496,35072,4,64,1024,32768], 4097⟩ : SmallGraph) 128 0 (List.range 17) = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_outside1 : absolutePath (⟨[18,133,131082,276,41,80,262304,322,66184,9472,526848,70656,10240,20992,40960,1130496,35072,4,64,1024,32768], 4097⟩ : SmallGraph) 128 7 (List.range 17) = [16,15,14,13,12,11,10,9,8,7,6,5,4,0,1,2,3] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_outside2 : absolutePath (⟨[18,133,131082,276,41,80,262304,322,66184,9472,526848,70656,10240,20992,40960,1130496,35072,4,64,1024,32768], 4097⟩ : SmallGraph) 128 19 (List.range 17) = [16,15,14,13,12,11,10,9,8,3,2,1,0,4,5,6,7] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_outside3 : absolutePath (⟨[18,133,131082,276,41,80,262304,322,66184,9472,526848,70656,10240,20992,40960,1130496,35072,4,64,1024,32768], 4097⟩ : SmallGraph) 128 2 (List.range 17) = [0,1,2,3,4,5,6,7,8,16,15,14,13,12,11,10,9] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_outside4 : absolutePath (⟨[18,133,131082,276,41,80,262304,322,66184,9472,526848,70656,10240,20992,40960,1130496,35072,4,64,1024,32768], 4097⟩ : SmallGraph) 128 3 (List.range 17) = [0,1,2,3,4,5,6,7,8,9,10,11,16,15,14,13,12] := by decide +kernel

end W402.LongestPath.Adaptive.Test17

#print axioms W402.LongestPath.Adaptive.Test17.physical_inside
#print axioms W402.LongestPath.Adaptive.Test17.physical_map
#print axioms W402.LongestPath.Adaptive.Test17.physical_outside0
#print axioms W402.LongestPath.Adaptive.Test17.physical_outside1
#print axioms W402.LongestPath.Adaptive.Test17.physical_outside2
#print axioms W402.LongestPath.Adaptive.Test17.physical_outside3
#print axioms W402.LongestPath.Adaptive.Test17.physical_outside4

namespace W402.LongestPath.Adaptive.Test18

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_inside : selectPath (⟨[70,4101,11,148,40,80,161,131400,640,1280,2560,5120,10242,20480,40960,81920,163840,65664], 2080⟩ : SmallGraph) 4 128 3836 (List.range 18) = [4,5,6,0,1,2,3,7,8,9,10,11,12,13,14,15,16,17] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_map : imageWord (⟨[6,5,11,20,40,80,160,320,640,1280,2560,5120,10240,20480,40960,81920,163840,65536], 0⟩ : SmallGraph) (⟨[98,517,10,20,552,81,161,320,8832,1298,2560,5120,26624,20736,45056,212992,163840,98304], 2048⟩ : SmallGraph) 18 1585 = 0x110c8531d0952d8d73e11 := by decide +kernel

end W402.LongestPath.Adaptive.Test18

#print axioms W402.LongestPath.Adaptive.Test18.physical_inside
#print axioms W402.LongestPath.Adaptive.Test18.physical_map

namespace W402.LongestPath.Adaptive.Test19

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_inside : selectPath (⟨[18,1029,10,52,41,88,262304,33088,640,17664,2562,70656,10240,20480,41472,82048,165888,327680,131136], 5⟩ : SmallGraph) 12 128 690029 (List.range 19) = [3,2,1,0,4,5,6,18,17,16,11,10,9,8,7,15,14,13,12] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_map : imageWord (⟨[6,5,11,20,40,80,160,320,640,1280,2560,5120,10240,20480,40960,81920,163840,327680,131072], 0⟩ : SmallGraph) (⟨[274,4101,10,8212,41,80,160,65856,641,1280,35328,5120,10242,20488,40960,82944,426112,327680,196608], 2048⟩ : SmallGraph) 19 2817 = 0x22190a63a12a5b1ae7c232 := by decide +kernel

end W402.LongestPath.Adaptive.Test19

#print axioms W402.LongestPath.Adaptive.Test19.physical_inside
#print axioms W402.LongestPath.Adaptive.Test19.physical_map

namespace W402.LongestPath.Adaptive.Test20

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_inside : selectPath (⟨[38,4101,11,148,8232,81,160,328,131712,1280,2560,5120,10242,20496,565248,81920,163840,327936,655360,278528], 67584⟩ : SmallGraph) 6 128 41826 (List.range 20) = [16,15,14,19,18,17,8,9,10,11,12,13,4,5,0,1,2,3,7,6] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_map : imageWord (⟨[6,5,11,20,40,80,160,320,640,1280,2560,5120,10240,20480,40960,81920,163840,327680,655360,262144], 0⟩ : SmallGraph) (⟨[34,16389,2058,20,4136,81,160,8512,131712,1280,2560,70660,10256,20608,40962,81920,165888,852224,655360,393216], 32769⟩ : SmallGraph) 20 6145 = 0x443214c74254b635cf84653 := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_outside0 : absolutePath (⟨[18,1048581,1048586,20,41,524368,2208,262464,640,1280,526848,5184,10240,20480,40960,81920,163840,327680,655488,263200,6], 9⟩ : SmallGraph) 128 0 (List.range 20) = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_outside1 : absolutePath (⟨[18,1048581,1048586,20,41,524368,2208,262464,640,1280,526848,5184,10240,20480,40960,81920,163840,327680,655488,263200,6], 9⟩ : SmallGraph) 128 7 (List.range 20) = [19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,0,1,2,3] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_outside2 : absolutePath (⟨[18,1048581,1048586,20,41,524368,2208,262464,640,1280,526848,5184,10240,20480,40960,81920,163840,327680,655488,263200,6], 9⟩ : SmallGraph) 128 2 (List.range 20) = [0,1,2,3,4,5,19,18,17,16,15,14,13,12,11,10,9,8,7,6] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_outside3 : absolutePath (⟨[18,1048581,1048586,20,41,524368,2208,262464,640,1280,526848,5184,10240,20480,40960,81920,163840,327680,655488,263200,6], 9⟩ : SmallGraph) 128 9 (List.range 20) = [0,1,2,3,4,5,6,11,12,13,14,15,16,17,18,19,10,9,8,7] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_outside4 : absolutePath (⟨[18,1048581,1048586,20,41,524368,2208,262464,640,1280,526848,5184,10240,20480,40960,81920,163840,327680,655488,263200,6], 9⟩ : SmallGraph) 128 11 (List.range 20) = [0,1,2,3,4,5,19,18,17,16,15,14,13,12,11,6,7,8,9,10] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_outside5 : absolutePath (⟨[18,1048581,1048586,20,41,524368,2208,262464,640,1280,526848,5184,10240,20480,40960,81920,163840,327680,655488,263200,6], 9⟩ : SmallGraph) 128 3 (List.range 20) = [0,1,2,3,4,5,6,7,8,9,10,19,18,17,16,15,14,13,12,11] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_outside6 : absolutePath (⟨[18,1048581,1048586,20,41,524368,2208,262464,640,1280,526848,5184,10240,20480,40960,81920,163840,327680,655488,263200,6], 9⟩ : SmallGraph) 128 29 (List.range 20) = [0,1,2,3,4,5,19,10,9,8,7,6,11,12,13,14,15,16,17,18] := by decide +kernel

end W402.LongestPath.Adaptive.Test20

#print axioms W402.LongestPath.Adaptive.Test20.physical_inside
#print axioms W402.LongestPath.Adaptive.Test20.physical_map
#print axioms W402.LongestPath.Adaptive.Test20.physical_outside0
#print axioms W402.LongestPath.Adaptive.Test20.physical_outside1
#print axioms W402.LongestPath.Adaptive.Test20.physical_outside2
#print axioms W402.LongestPath.Adaptive.Test20.physical_outside3
#print axioms W402.LongestPath.Adaptive.Test20.physical_outside4
#print axioms W402.LongestPath.Adaptive.Test20.physical_outside5
#print axioms W402.LongestPath.Adaptive.Test20.physical_outside6

namespace W402.LongestPath.Adaptive.Test21

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem physical_map : imageWord (⟨[6,5,11,20,40,80,160,320,640,1280,2560,5120,10240,20480,40960,81920,163840,327680,655360,1310720,524288], 0⟩ : SmallGraph) (⟨[98,517,10,20,552,81,161,320,8832,1298,2560,5120,26624,20736,1093632,1130496,425984,327680,720896,1310720,573440], 2048⟩ : SmallGraph) 21 4004 = 0x8864298e84a96c6b9f49ca30 := by decide +kernel

end W402.LongestPath.Adaptive.Test21

#print axioms W402.LongestPath.Adaptive.Test21.physical_map
