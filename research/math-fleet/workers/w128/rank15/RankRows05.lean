import RankData


namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


private theorem rowBlock80 : block 10240 128 = true := by decide +kernel

private theorem rowBlock81 : block 10368 128 = true := by decide +kernel

private theorem rowBlock82 : block 10496 128 = true := by decide +kernel

private theorem rowBlock83 : block 10624 128 = true := by decide +kernel

private theorem rowBlock84 : block 10752 128 = true := by decide +kernel

private theorem rowBlock85 : block 10880 128 = true := by decide +kernel

private theorem rowBlock86 : block 11008 128 = true := by decide +kernel

private theorem rowBlock87 : block 11136 128 = true := by decide +kernel

private theorem rowBlock88 : block 11264 128 = true := by decide +kernel

private theorem rowBlock89 : block 11392 128 = true := by decide +kernel

private theorem rowBlock90 : block 11520 128 = true := by decide +kernel

private theorem rowBlock91 : block 11648 128 = true := by decide +kernel

private theorem rowBlock92 : block 11776 128 = true := by decide +kernel

private theorem rowBlock93 : block 11904 128 = true := by decide +kernel

private theorem rowBlock94 : block 12032 128 = true := by decide +kernel

private theorem rowBlock95 : block 12160 128 = true := by decide +kernel

theorem group05 (m : Nat) (hlo : 10240 ≤ m) (hhi : m < 12288) :
    MaskRank.checkRow 15 rank witness m = true := by
  by_cases cut11264 : m < 11264
  · by_cases cut10752 : m < 10752
    · by_cases cut10496 : m < 10496
      · by_cases cut10368 : m < 10368
        · exact block_sound rowBlock80 (by omega) (by omega)
        · exact block_sound rowBlock81 (by omega) (by omega)
      · by_cases cut10624 : m < 10624
        · exact block_sound rowBlock82 (by omega) (by omega)
        · exact block_sound rowBlock83 (by omega) (by omega)
    · by_cases cut11008 : m < 11008
      · by_cases cut10880 : m < 10880
        · exact block_sound rowBlock84 (by omega) (by omega)
        · exact block_sound rowBlock85 (by omega) (by omega)
      · by_cases cut11136 : m < 11136
        · exact block_sound rowBlock86 (by omega) (by omega)
        · exact block_sound rowBlock87 (by omega) (by omega)
  · by_cases cut11776 : m < 11776
    · by_cases cut11520 : m < 11520
      · by_cases cut11392 : m < 11392
        · exact block_sound rowBlock88 (by omega) (by omega)
        · exact block_sound rowBlock89 (by omega) (by omega)
      · by_cases cut11648 : m < 11648
        · exact block_sound rowBlock90 (by omega) (by omega)
        · exact block_sound rowBlock91 (by omega) (by omega)
    · by_cases cut12032 : m < 12032
      · by_cases cut11904 : m < 11904
        · exact block_sound rowBlock92 (by omega) (by omega)
        · exact block_sound rowBlock93 (by omega) (by omega)
      · by_cases cut12160 : m < 12160
        · exact block_sound rowBlock94 (by omega) (by omega)
        · exact block_sound rowBlock95 (by omega) (by omega)

#print axioms group05

end FourTermInterval.Rank15
