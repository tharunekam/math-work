import RankData


namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


private theorem rowBlock0 : block 0 128 = true := by decide +kernel

private theorem rowBlock1 : block 128 128 = true := by decide +kernel

private theorem rowBlock2 : block 256 128 = true := by decide +kernel

private theorem rowBlock3 : block 384 128 = true := by decide +kernel

private theorem rowBlock4 : block 512 128 = true := by decide +kernel

private theorem rowBlock5 : block 640 128 = true := by decide +kernel

private theorem rowBlock6 : block 768 128 = true := by decide +kernel

private theorem rowBlock7 : block 896 128 = true := by decide +kernel

private theorem rowBlock8 : block 1024 128 = true := by decide +kernel

private theorem rowBlock9 : block 1152 128 = true := by decide +kernel

private theorem rowBlock10 : block 1280 128 = true := by decide +kernel

private theorem rowBlock11 : block 1408 128 = true := by decide +kernel

private theorem rowBlock12 : block 1536 128 = true := by decide +kernel

private theorem rowBlock13 : block 1664 128 = true := by decide +kernel

private theorem rowBlock14 : block 1792 128 = true := by decide +kernel

private theorem rowBlock15 : block 1920 128 = true := by decide +kernel

theorem group00 (m : Nat) (hlo : 0 ≤ m) (hhi : m < 2048) :
    MaskRank.checkRow 15 rank witness m = true := by
  by_cases cut1024 : m < 1024
  · by_cases cut512 : m < 512
    · by_cases cut256 : m < 256
      · by_cases cut128 : m < 128
        · exact block_sound rowBlock0 (by omega) (by omega)
        · exact block_sound rowBlock1 (by omega) (by omega)
      · by_cases cut384 : m < 384
        · exact block_sound rowBlock2 (by omega) (by omega)
        · exact block_sound rowBlock3 (by omega) (by omega)
    · by_cases cut768 : m < 768
      · by_cases cut640 : m < 640
        · exact block_sound rowBlock4 (by omega) (by omega)
        · exact block_sound rowBlock5 (by omega) (by omega)
      · by_cases cut896 : m < 896
        · exact block_sound rowBlock6 (by omega) (by omega)
        · exact block_sound rowBlock7 (by omega) (by omega)
  · by_cases cut1536 : m < 1536
    · by_cases cut1280 : m < 1280
      · by_cases cut1152 : m < 1152
        · exact block_sound rowBlock8 (by omega) (by omega)
        · exact block_sound rowBlock9 (by omega) (by omega)
      · by_cases cut1408 : m < 1408
        · exact block_sound rowBlock10 (by omega) (by omega)
        · exact block_sound rowBlock11 (by omega) (by omega)
    · by_cases cut1792 : m < 1792
      · by_cases cut1664 : m < 1664
        · exact block_sound rowBlock12 (by omega) (by omega)
        · exact block_sound rowBlock13 (by omega) (by omega)
      · by_cases cut1920 : m < 1920
        · exact block_sound rowBlock14 (by omega) (by omega)
        · exact block_sound rowBlock15 (by omega) (by omega)

#print axioms group00

end FourTermInterval.Rank15
