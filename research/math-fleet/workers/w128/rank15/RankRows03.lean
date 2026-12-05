import RankData


namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


private theorem rowBlock48 : block 6144 128 = true := by decide +kernel

private theorem rowBlock49 : block 6272 128 = true := by decide +kernel

private theorem rowBlock50 : block 6400 128 = true := by decide +kernel

private theorem rowBlock51 : block 6528 128 = true := by decide +kernel

private theorem rowBlock52 : block 6656 128 = true := by decide +kernel

private theorem rowBlock53 : block 6784 128 = true := by decide +kernel

private theorem rowBlock54 : block 6912 128 = true := by decide +kernel

private theorem rowBlock55 : block 7040 128 = true := by decide +kernel

private theorem rowBlock56 : block 7168 128 = true := by decide +kernel

private theorem rowBlock57 : block 7296 128 = true := by decide +kernel

private theorem rowBlock58 : block 7424 128 = true := by decide +kernel

private theorem rowBlock59 : block 7552 128 = true := by decide +kernel

private theorem rowBlock60 : block 7680 128 = true := by decide +kernel

private theorem rowBlock61 : block 7808 128 = true := by decide +kernel

private theorem rowBlock62 : block 7936 128 = true := by decide +kernel

private theorem rowBlock63 : block 8064 128 = true := by decide +kernel

theorem group03 (m : Nat) (hlo : 6144 ≤ m) (hhi : m < 8192) :
    MaskRank.checkRow 15 rank witness m = true := by
  by_cases cut7168 : m < 7168
  · by_cases cut6656 : m < 6656
    · by_cases cut6400 : m < 6400
      · by_cases cut6272 : m < 6272
        · exact block_sound rowBlock48 (by omega) (by omega)
        · exact block_sound rowBlock49 (by omega) (by omega)
      · by_cases cut6528 : m < 6528
        · exact block_sound rowBlock50 (by omega) (by omega)
        · exact block_sound rowBlock51 (by omega) (by omega)
    · by_cases cut6912 : m < 6912
      · by_cases cut6784 : m < 6784
        · exact block_sound rowBlock52 (by omega) (by omega)
        · exact block_sound rowBlock53 (by omega) (by omega)
      · by_cases cut7040 : m < 7040
        · exact block_sound rowBlock54 (by omega) (by omega)
        · exact block_sound rowBlock55 (by omega) (by omega)
  · by_cases cut7680 : m < 7680
    · by_cases cut7424 : m < 7424
      · by_cases cut7296 : m < 7296
        · exact block_sound rowBlock56 (by omega) (by omega)
        · exact block_sound rowBlock57 (by omega) (by omega)
      · by_cases cut7552 : m < 7552
        · exact block_sound rowBlock58 (by omega) (by omega)
        · exact block_sound rowBlock59 (by omega) (by omega)
    · by_cases cut7936 : m < 7936
      · by_cases cut7808 : m < 7808
        · exact block_sound rowBlock60 (by omega) (by omega)
        · exact block_sound rowBlock61 (by omega) (by omega)
      · by_cases cut8064 : m < 8064
        · exact block_sound rowBlock62 (by omega) (by omega)
        · exact block_sound rowBlock63 (by omega) (by omega)

#print axioms group03

end FourTermInterval.Rank15
