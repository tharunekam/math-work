import RankData


namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


private theorem rowBlock16 : block 2048 128 = true := by decide +kernel

private theorem rowBlock17 : block 2176 128 = true := by decide +kernel

private theorem rowBlock18 : block 2304 128 = true := by decide +kernel

private theorem rowBlock19 : block 2432 128 = true := by decide +kernel

private theorem rowBlock20 : block 2560 128 = true := by decide +kernel

private theorem rowBlock21 : block 2688 128 = true := by decide +kernel

private theorem rowBlock22 : block 2816 128 = true := by decide +kernel

private theorem rowBlock23 : block 2944 128 = true := by decide +kernel

private theorem rowBlock24 : block 3072 128 = true := by decide +kernel

private theorem rowBlock25 : block 3200 128 = true := by decide +kernel

private theorem rowBlock26 : block 3328 128 = true := by decide +kernel

private theorem rowBlock27 : block 3456 128 = true := by decide +kernel

private theorem rowBlock28 : block 3584 128 = true := by decide +kernel

private theorem rowBlock29 : block 3712 128 = true := by decide +kernel

private theorem rowBlock30 : block 3840 128 = true := by decide +kernel

private theorem rowBlock31 : block 3968 128 = true := by decide +kernel

theorem group01 (m : Nat) (hlo : 2048 ≤ m) (hhi : m < 4096) :
    MaskRank.checkRow 15 rank witness m = true := by
  by_cases cut3072 : m < 3072
  · by_cases cut2560 : m < 2560
    · by_cases cut2304 : m < 2304
      · by_cases cut2176 : m < 2176
        · exact block_sound rowBlock16 (by omega) (by omega)
        · exact block_sound rowBlock17 (by omega) (by omega)
      · by_cases cut2432 : m < 2432
        · exact block_sound rowBlock18 (by omega) (by omega)
        · exact block_sound rowBlock19 (by omega) (by omega)
    · by_cases cut2816 : m < 2816
      · by_cases cut2688 : m < 2688
        · exact block_sound rowBlock20 (by omega) (by omega)
        · exact block_sound rowBlock21 (by omega) (by omega)
      · by_cases cut2944 : m < 2944
        · exact block_sound rowBlock22 (by omega) (by omega)
        · exact block_sound rowBlock23 (by omega) (by omega)
  · by_cases cut3584 : m < 3584
    · by_cases cut3328 : m < 3328
      · by_cases cut3200 : m < 3200
        · exact block_sound rowBlock24 (by omega) (by omega)
        · exact block_sound rowBlock25 (by omega) (by omega)
      · by_cases cut3456 : m < 3456
        · exact block_sound rowBlock26 (by omega) (by omega)
        · exact block_sound rowBlock27 (by omega) (by omega)
    · by_cases cut3840 : m < 3840
      · by_cases cut3712 : m < 3712
        · exact block_sound rowBlock28 (by omega) (by omega)
        · exact block_sound rowBlock29 (by omega) (by omega)
      · by_cases cut3968 : m < 3968
        · exact block_sound rowBlock30 (by omega) (by omega)
        · exact block_sound rowBlock31 (by omega) (by omega)

#print axioms group01

end FourTermInterval.Rank15
