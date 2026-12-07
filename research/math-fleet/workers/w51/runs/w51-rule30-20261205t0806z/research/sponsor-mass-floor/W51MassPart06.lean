module

public import W51MassWindow

@[expose] public section
namespace W51.MassWindow
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem b144 : walk 42 1024 147456 1773089790293 = 1585826529583 := by decide +kernel
private theorem b145 : walk 42 1024 148480 1585826529583 = 1656266033963 := by decide +kernel
private theorem b146 : walk 42 1024 149504 1656266033963 = 3669013168128 := by decide +kernel
private theorem b145_147 : walk 42 2048 148480 1585826529583 = 3669013168128 := by
  have split := walk_add 42 1024 1024 148480 1585826529583
  rw [b145, b146] at split
  exact split
private theorem b144_147 : walk 42 3072 147456 1773089790293 = 3669013168128 := by
  have split := walk_add 42 1024 2048 147456 1773089790293
  rw [b144, b145_147] at split
  exact split
private theorem b147 : walk 42 1024 150528 3669013168128 = 439382144433 := by decide +kernel
private theorem b148 : walk 42 1024 151552 439382144433 = 3353082422857 := by decide +kernel
private theorem b149 : walk 42 1024 152576 3353082422857 = 1339070057033 := by decide +kernel
private theorem b148_150 : walk 42 2048 151552 439382144433 = 1339070057033 := by
  have split := walk_add 42 1024 1024 151552 439382144433
  rw [b148, b149] at split
  exact split
private theorem b147_150 : walk 42 3072 150528 3669013168128 = 1339070057033 := by
  have split := walk_add 42 1024 2048 150528 3669013168128
  rw [b147, b148_150] at split
  exact split
private theorem b144_150 : walk 42 6144 147456 1773089790293 = 1339070057033 := by
  have split := walk_add 42 3072 3072 147456 1773089790293
  rw [b144_147, b147_150] at split
  exact split
private theorem b150 : walk 42 1024 153600 1339070057033 = 1369852025173 := by decide +kernel
private theorem b151 : walk 42 1024 154624 1369852025173 = 4269526253871 := by decide +kernel
private theorem b152 : walk 42 1024 155648 4269526253871 = 3251430624043 := by decide +kernel
private theorem b151_153 : walk 42 2048 154624 1369852025173 = 3251430624043 := by
  have split := walk_add 42 1024 1024 154624 1369852025173
  rw [b151, b152] at split
  exact split
private theorem b150_153 : walk 42 3072 153600 1339070057033 = 3251430624043 := by
  have split := walk_add 42 1024 2048 153600 1339070057033
  rw [b150, b151_153] at split
  exact split
private theorem b153 : walk 42 1024 156672 3251430624043 = 4261247320064 := by decide +kernel
private theorem b154 : walk 42 1024 157696 4261247320064 = 2360966346161 := by decide +kernel
private theorem b155 : walk 42 1024 158720 2360966346161 = 3978169509449 := by decide +kernel
private theorem b154_156 : walk 42 2048 157696 4261247320064 = 3978169509449 := by
  have split := walk_add 42 1024 1024 157696 4261247320064
  rw [b154, b155] at split
  exact split
private theorem b153_156 : walk 42 3072 156672 3251430624043 = 3978169509449 := by
  have split := walk_add 42 1024 2048 156672 3251430624043
  rw [b153, b154_156] at split
  exact split
private theorem b150_156 : walk 42 6144 153600 1339070057033 = 3978169509449 := by
  have split := walk_add 42 3072 3072 153600 1339070057033
  rw [b150_153, b153_156] at split
  exact split
private theorem b144_156 : walk 42 12288 147456 1773089790293 = 3978169509449 := by
  have split := walk_add 42 6144 6144 147456 1773089790293
  rw [b144_150, b150_156] at split
  exact split
private theorem b156 : walk 42 1024 159744 3978169509449 = 3421598091849 := by decide +kernel
private theorem b157 : walk 42 1024 160768 3421598091849 = 3263424567637 := by decide +kernel
private theorem b158 : walk 42 1024 161792 3263424567637 = 2187937743151 := by decide +kernel
private theorem b157_159 : walk 42 2048 160768 3421598091849 = 2187937743151 := by
  have split := walk_add 42 1024 1024 160768 3421598091849
  rw [b157, b158] at split
  exact split
private theorem b156_159 : walk 42 3072 159744 3978169509449 = 2187937743151 := by
  have split := walk_add 42 1024 2048 159744 3978169509449
  rw [b156, b157_159] at split
  exact split
private theorem b159 : walk 42 1024 162816 2187937743151 = 1224808467243 := by decide +kernel
private theorem b160 : walk 42 1024 163840 1224808467243 = 3721267904512 := by decide +kernel
private theorem b161 : walk 42 1024 164864 3721267904512 = 417779381681 := by decide +kernel
private theorem b160_162 : walk 42 2048 163840 1224808467243 = 417779381681 := by
  have split := walk_add 42 1024 1024 163840 1224808467243
  rw [b160, b161] at split
  exact split
private theorem b159_162 : walk 42 3072 162816 2187937743151 = 417779381681 := by
  have split := walk_add 42 1024 2048 162816 2187937743151
  rw [b159, b160_162] at split
  exact split
private theorem b156_162 : walk 42 6144 159744 3978169509449 = 417779381681 := by
  have split := walk_add 42 3072 3072 159744 3978169509449
  rw [b156_159, b159_162] at split
  exact split
private theorem b162 : walk 42 1024 165888 417779381681 = 504678147657 := by decide +kernel
private theorem b163 : walk 42 1024 166912 504678147657 = 1201427679817 := by decide +kernel
private theorem b164 : walk 42 1024 167936 1201427679817 = 3509905463637 := by decide +kernel
private theorem b163_165 : walk 42 2048 166912 504678147657 = 3509905463637 := by
  have split := walk_add 42 1024 1024 166912 504678147657
  rw [b163, b164] at split
  exact split
private theorem b162_165 : walk 42 3072 165888 417779381681 = 3509905463637 := by
  have split := walk_add 42 1024 2048 165888 417779381681
  rw [b162, b163_165] at split
  exact split
private theorem b165 : walk 42 1024 168960 3509905463637 = 1262573093167 := by decide +kernel
private theorem b166 : walk 42 1024 169984 1262573093167 = 1219762195243 := by decide +kernel
private theorem b167 : walk 42 1024 171008 1219762195243 = 1861063147520 := by decide +kernel
private theorem b166_168 : walk 42 2048 169984 1262573093167 = 1861063147520 := by
  have split := walk_add 42 1024 1024 169984 1262573093167
  rw [b166, b167] at split
  exact split
private theorem b165_168 : walk 42 3072 168960 3509905463637 = 1861063147520 := by
  have split := walk_add 42 1024 2048 168960 3509905463637
  rw [b165, b166_168] at split
  exact split
private theorem b162_168 : walk 42 6144 165888 417779381681 = 1861063147520 := by
  have split := walk_add 42 3072 3072 165888 417779381681
  rw [b162_165, b165_168] at split
  exact split
private theorem b156_168 : walk 42 12288 159744 3978169509449 = 1861063147520 := by
  have split := walk_add 42 6144 6144 159744 3978169509449
  rw [b156_162, b162_168] at split
  exact split
theorem segment6 : walk 42 24576 147456 1773089790293 = 1861063147520 := by
  have split := walk_add 42 12288 12288 147456 1773089790293
  rw [b144_156, b156_168] at split
  exact split

#print axioms segment6

end W51.MassWindow
