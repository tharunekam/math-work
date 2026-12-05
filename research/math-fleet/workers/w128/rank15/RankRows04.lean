import RankData


namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


private theorem rowBlock64 : block 8192 128 = true := by decide +kernel

private theorem rowBlock65 : block 8320 128 = true := by decide +kernel

private theorem rowBlock66 : block 8448 128 = true := by decide +kernel

private theorem rowBlock67 : block 8576 128 = true := by decide +kernel

private theorem rowBlock68 : block 8704 128 = true := by decide +kernel

private theorem rowBlock69 : block 8832 128 = true := by decide +kernel

private theorem rowBlock70 : block 8960 128 = true := by decide +kernel

private theorem rowBlock71 : block 9088 128 = true := by decide +kernel

private theorem rowBlock72 : block 9216 128 = true := by decide +kernel

private theorem rowBlock73 : block 9344 128 = true := by decide +kernel

private theorem rowBlock74 : block 9472 128 = true := by decide +kernel

private theorem rowBlock75 : block 9600 128 = true := by decide +kernel

private theorem rowBlock76 : block 9728 128 = true := by decide +kernel

private theorem rowBlock77 : block 9856 128 = true := by decide +kernel

private theorem rowBlock78 : block 9984 128 = true := by decide +kernel

private theorem rowBlock79 : block 10112 128 = true := by decide +kernel

theorem group04 (m : Nat) (hlo : 8192 ≤ m) (hhi : m < 10240) :
    MaskRank.checkRow 15 rank witness m = true := by
  by_cases cut9216 : m < 9216
  · by_cases cut8704 : m < 8704
    · by_cases cut8448 : m < 8448
      · by_cases cut8320 : m < 8320
        · exact block_sound rowBlock64 (by omega) (by omega)
        · exact block_sound rowBlock65 (by omega) (by omega)
      · by_cases cut8576 : m < 8576
        · exact block_sound rowBlock66 (by omega) (by omega)
        · exact block_sound rowBlock67 (by omega) (by omega)
    · by_cases cut8960 : m < 8960
      · by_cases cut8832 : m < 8832
        · exact block_sound rowBlock68 (by omega) (by omega)
        · exact block_sound rowBlock69 (by omega) (by omega)
      · by_cases cut9088 : m < 9088
        · exact block_sound rowBlock70 (by omega) (by omega)
        · exact block_sound rowBlock71 (by omega) (by omega)
  · by_cases cut9728 : m < 9728
    · by_cases cut9472 : m < 9472
      · by_cases cut9344 : m < 9344
        · exact block_sound rowBlock72 (by omega) (by omega)
        · exact block_sound rowBlock73 (by omega) (by omega)
      · by_cases cut9600 : m < 9600
        · exact block_sound rowBlock74 (by omega) (by omega)
        · exact block_sound rowBlock75 (by omega) (by omega)
    · by_cases cut9984 : m < 9984
      · by_cases cut9856 : m < 9856
        · exact block_sound rowBlock76 (by omega) (by omega)
        · exact block_sound rowBlock77 (by omega) (by omega)
      · by_cases cut10112 : m < 10112
        · exact block_sound rowBlock78 (by omega) (by omega)
        · exact block_sound rowBlock79 (by omega) (by omega)

#print axioms group04

end FourTermInterval.Rank15
