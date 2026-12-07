module

public import W51MassWindow

@[expose] public section
namespace W51.MassWindow
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem b120 : walk 42 1024 122880 3471662609841 = 2609281328713 := by decide +kernel
private theorem b121 : walk 42 1024 123904 2609281328713 = 2380230527561 := by decide +kernel
private theorem b122 : walk 42 1024 124928 2380230527561 = 2330817403221 := by decide +kernel
private theorem b121_123 : walk 42 2048 123904 2609281328713 = 2330817403221 := by
  have split := walk_add 42 1024 1024 123904 2609281328713
  rw [b121, b122] at split
  exact split
private theorem b120_123 : walk 42 3072 122880 3471662609841 = 2330817403221 := by
  have split := walk_add 42 1024 2048 122880 3471662609841
  rw [b120, b121_123] at split
  exact split
private theorem b123 : walk 42 1024 125952 2330817403221 = 3320304927023 := by decide +kernel
private theorem b124 : walk 42 1024 126976 3320304927023 = 3830345239339 := by decide +kernel
private theorem b125 : walk 42 1024 128000 3830345239339 = 2103194025984 := by decide +kernel
private theorem b124_126 : walk 42 2048 126976 3320304927023 = 2103194025984 := by
  have split := walk_add 42 1024 1024 126976 3320304927023
  rw [b124, b125] at split
  exact split
private theorem b123_126 : walk 42 3072 125952 2330817403221 = 2103194025984 := by
  have split := walk_add 42 1024 2048 125952 2330817403221
  rw [b123, b124_126] at split
  exact split
private theorem b120_126 : walk 42 6144 122880 3471662609841 = 2103194025984 := by
  have split := walk_add 42 3072 3072 122880 3471662609841
  rw [b120_123, b123_126] at split
  exact split
private theorem b126 : walk 42 1024 129024 2103194025984 = 4131197515185 := by decide +kernel
private theorem b127 : walk 42 1024 130048 4131197515185 = 3205981365833 := by decide +kernel
private theorem b128 : walk 42 1024 131072 3205981365833 = 1045038336585 := by decide +kernel
private theorem b127_129 : walk 42 2048 130048 4131197515185 = 1045038336585 := by
  have split := walk_add 42 1024 1024 130048 4131197515185
  rw [b127, b128] at split
  exact split
private theorem b126_129 : walk 42 3072 129024 2103194025984 = 1045038336585 := by
  have split := walk_add 42 1024 2048 129024 2103194025984
  rw [b126, b127_129] at split
  exact split
private theorem b129 : walk 42 1024 132096 1045038336585 = 1809410365781 := by decide +kernel
private theorem b130 : walk 42 1024 133120 1809410365781 = 2979453239599 := by decide +kernel
private theorem b131 : walk 42 1024 134144 2979453239599 = 160092785451 := by decide +kernel
private theorem b130_132 : walk 42 2048 133120 1809410365781 = 160092785451 := by
  have split := walk_add 42 1024 1024 133120 1809410365781
  rw [b130, b131] at split
  exact split
private theorem b129_132 : walk 42 3072 132096 1045038336585 = 160092785451 := by
  have split := walk_add 42 1024 2048 132096 1045038336585
  rw [b129, b130_132] at split
  exact split
private theorem b126_132 : walk 42 6144 129024 2103194025984 = 160092785451 := by
  have split := walk_add 42 3072 3072 129024 2103194025984
  rw [b126_129, b129_132] at split
  exact split
private theorem b120_132 : walk 42 12288 122880 3471662609841 = 160092785451 := by
  have split := walk_add 42 6144 6144 122880 3471662609841
  rw [b120_126, b126_132] at split
  exact split
private theorem b132 : walk 42 1024 135168 160092785451 = 545911341056 := by decide +kernel
private theorem b133 : walk 42 1024 136192 545911341056 = 1798846248369 := by decide +kernel
private theorem b134 : walk 42 1024 137216 1798846248369 = 2729236325961 := by decide +kernel
private theorem b133_135 : walk 42 2048 136192 545911341056 = 2729236325961 := by
  have split := walk_add 42 1024 1024 136192 545911341056
  rw [b133, b134] at split
  exact split
private theorem b132_135 : walk 42 3072 135168 160092785451 = 2729236325961 := by
  have split := walk_add 42 1024 2048 135168 160092785451
  rw [b132, b133_135] at split
  exact split
private theorem b135 : walk 42 1024 138240 2729236325961 = 390786157129 := by decide +kernel
private theorem b136 : walk 42 1024 139264 390786157129 = 220866484565 := by decide +kernel
private theorem b137 : walk 42 1024 140288 220866484565 = 1630094786863 := by decide +kernel
private theorem b136_138 : walk 42 2048 139264 390786157129 = 1630094786863 := by
  have split := walk_add 42 1024 1024 139264 390786157129
  rw [b136, b137] at split
  exact split
private theorem b135_138 : walk 42 3072 138240 2729236325961 = 1630094786863 := by
  have split := walk_add 42 1024 2048 138240 2729236325961
  rw [b135, b136_138] at split
  exact split
private theorem b132_138 : walk 42 6144 135168 160092785451 = 1630094786863 := by
  have split := walk_add 42 3072 3072 135168 160092785451
  rw [b132_135, b135_138] at split
  exact split
private theorem b138 : walk 42 1024 141312 1630094786863 = 3028178307883 := by decide +kernel
private theorem b139 : walk 42 1024 142336 3028178307883 = 2228450623488 := by decide +kernel
private theorem b140 : walk 42 1024 143360 2228450623488 = 2928722015665 := by decide +kernel
private theorem b139_141 : walk 42 2048 142336 3028178307883 = 2928722015665 := by
  have split := walk_add 42 1024 1024 142336 3028178307883
  rw [b139, b140] at split
  exact split
private theorem b138_141 : walk 42 3072 141312 1630094786863 = 2928722015665 := by
  have split := walk_add 42 1024 2048 141312 1630094786863
  rw [b138, b139_141] at split
  exact split
private theorem b141 : walk 42 1024 144384 2928722015665 = 27590223433 := by decide +kernel
private theorem b142 : walk 42 1024 145408 27590223433 = 4109843532361 := by decide +kernel
private theorem b143 : walk 42 1024 146432 4109843532361 = 1773089790293 := by decide +kernel
private theorem b142_144 : walk 42 2048 145408 27590223433 = 1773089790293 := by
  have split := walk_add 42 1024 1024 145408 27590223433
  rw [b142, b143] at split
  exact split
private theorem b141_144 : walk 42 3072 144384 2928722015665 = 1773089790293 := by
  have split := walk_add 42 1024 2048 144384 2928722015665
  rw [b141, b142_144] at split
  exact split
private theorem b138_144 : walk 42 6144 141312 1630094786863 = 1773089790293 := by
  have split := walk_add 42 3072 3072 141312 1630094786863
  rw [b138_141, b141_144] at split
  exact split
private theorem b132_144 : walk 42 12288 135168 160092785451 = 1773089790293 := by
  have split := walk_add 42 6144 6144 135168 160092785451
  rw [b132_138, b138_144] at split
  exact split
theorem segment5 : walk 42 24576 122880 3471662609841 = 1773089790293 := by
  have split := walk_add 42 12288 12288 122880 3471662609841
  rw [b120_132, b132_144] at split
  exact split

#print axioms segment5

end W51.MassWindow
