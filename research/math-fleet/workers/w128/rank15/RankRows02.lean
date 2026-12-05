import RankData


namespace FourTermInterval.Rank15

set_option maxRecDepth 100000
set_option maxHeartbeats 0


private theorem rowBlock32 : block 4096 128 = true := by decide +kernel

private theorem rowBlock33 : block 4224 128 = true := by decide +kernel

private theorem rowBlock34 : block 4352 128 = true := by decide +kernel

private theorem rowBlock35 : block 4480 128 = true := by decide +kernel

private theorem rowBlock36 : block 4608 128 = true := by decide +kernel

private theorem rowBlock37 : block 4736 128 = true := by decide +kernel

private theorem rowBlock38 : block 4864 128 = true := by decide +kernel

private theorem rowBlock39 : block 4992 128 = true := by decide +kernel

private theorem rowBlock40 : block 5120 128 = true := by decide +kernel

private theorem rowBlock41 : block 5248 128 = true := by decide +kernel

private theorem rowBlock42 : block 5376 128 = true := by decide +kernel

private theorem rowBlock43 : block 5504 128 = true := by decide +kernel

private theorem rowBlock44 : block 5632 128 = true := by decide +kernel

private theorem rowBlock45 : block 5760 128 = true := by decide +kernel

private theorem rowBlock46 : block 5888 128 = true := by decide +kernel

private theorem rowBlock47 : block 6016 128 = true := by decide +kernel

theorem group02 (m : Nat) (hlo : 4096 ≤ m) (hhi : m < 6144) :
    MaskRank.checkRow 15 rank witness m = true := by
  by_cases cut5120 : m < 5120
  · by_cases cut4608 : m < 4608
    · by_cases cut4352 : m < 4352
      · by_cases cut4224 : m < 4224
        · exact block_sound rowBlock32 (by omega) (by omega)
        · exact block_sound rowBlock33 (by omega) (by omega)
      · by_cases cut4480 : m < 4480
        · exact block_sound rowBlock34 (by omega) (by omega)
        · exact block_sound rowBlock35 (by omega) (by omega)
    · by_cases cut4864 : m < 4864
      · by_cases cut4736 : m < 4736
        · exact block_sound rowBlock36 (by omega) (by omega)
        · exact block_sound rowBlock37 (by omega) (by omega)
      · by_cases cut4992 : m < 4992
        · exact block_sound rowBlock38 (by omega) (by omega)
        · exact block_sound rowBlock39 (by omega) (by omega)
  · by_cases cut5632 : m < 5632
    · by_cases cut5376 : m < 5376
      · by_cases cut5248 : m < 5248
        · exact block_sound rowBlock40 (by omega) (by omega)
        · exact block_sound rowBlock41 (by omega) (by omega)
      · by_cases cut5504 : m < 5504
        · exact block_sound rowBlock42 (by omega) (by omega)
        · exact block_sound rowBlock43 (by omega) (by omega)
    · by_cases cut5888 : m < 5888
      · by_cases cut5760 : m < 5760
        · exact block_sound rowBlock44 (by omega) (by omega)
        · exact block_sound rowBlock45 (by omega) (by omega)
      · by_cases cut6016 : m < 6016
        · exact block_sound rowBlock46 (by omega) (by omega)
        · exact block_sound rowBlock47 (by omega) (by omega)

#print axioms group02

end FourTermInterval.Rank15
