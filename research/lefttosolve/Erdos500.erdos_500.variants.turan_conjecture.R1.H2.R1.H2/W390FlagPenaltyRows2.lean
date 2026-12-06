import W390FlagPenaltyOrder

namespace W390FlagPenalty

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_76_0 : rowPart 76 0 256 = true := by decide +kernel
private theorem piece_76_256 : rowPart 76 256 57 = true := by decide +kernel
private theorem piece_76_313 : rowPart 76 313 22 = true := by decide +kernel
private theorem piece_76_335 : rowPart 76 335 47 = true := by decide +kernel
private theorem piece_76_382 : rowPart 76 382 48 = true := by decide +kernel
private theorem piece_76_430 : rowPart 76 430 16 = true := by decide +kernel
private theorem piece_76_446 : rowPart 76 446 33 = true := by decide +kernel
private theorem piece_76_479 : rowPart 76 479 256 = true := by decide +kernel
private theorem piece_76_735 : rowPart 76 735 55 = true := by decide +kernel
private theorem piece_76_790 : rowPart 76 790 32 = true := by decide +kernel
private theorem piece_76_822 : rowPart 76 822 19 = true := by decide +kernel
private theorem piece_76_841 : rowPart 76 841 22 = true := by decide +kernel
private theorem piece_76_863 : rowPart 76 863 53 = true := by decide +kernel
private theorem piece_76_916 : rowPart 76 916 10 = true := by decide +kernel
private theorem piece_76_926 : rowPart 76 926 32 = true := by decide +kernel
private theorem piece_76_958 : rowPart 76 958 31 = true := by decide +kernel
private theorem piece_76_989 : rowPart 76 989 35 = true := by decide +kernel

end

theorem high_76 : rowOK 76 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 735) (b := 289)
    (rowPart_join (lo := 0) (a := 382) (b := 353)
      (rowPart_join (lo := 0) (a := 313) (b := 69)
        (rowPart_join (lo := 0) (a := 256) (b := 57)
          piece_76_0
          piece_76_256)
        (rowPart_join (lo := 313) (a := 22) (b := 47)
          piece_76_313
          piece_76_335))
      (rowPart_join (lo := 382) (a := 64) (b := 289)
        (rowPart_join (lo := 382) (a := 48) (b := 16)
          piece_76_382
          piece_76_430)
        (rowPart_join (lo := 446) (a := 33) (b := 256)
          piece_76_446
          piece_76_479)))
    (rowPart_join (lo := 735) (a := 128) (b := 161)
      (rowPart_join (lo := 735) (a := 87) (b := 41)
        (rowPart_join (lo := 735) (a := 55) (b := 32)
          piece_76_735
          piece_76_790)
        (rowPart_join (lo := 822) (a := 19) (b := 22)
          piece_76_822
          piece_76_841))
      (rowPart_join (lo := 863) (a := 63) (b := 98)
        (rowPart_join (lo := 863) (a := 53) (b := 10)
          piece_76_863
          piece_76_916)
        (rowPart_join (lo := 926) (a := 32) (b := 66)
          piece_76_926
          (rowPart_join (lo := 958) (a := 31) (b := 35)
            piece_76_958
            piece_76_989)))))

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_507_0 : rowPart 507 0 256 = true := by decide +kernel
private theorem piece_507_256 : rowPart 507 256 256 = true := by decide +kernel
private theorem piece_507_512 : rowPart 507 512 256 = true := by decide +kernel
private theorem piece_507_768 : rowPart 507 768 256 = true := by decide +kernel

end

theorem high_507 : rowOK 507 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 512) (b := 512)
    (rowPart_join (lo := 0) (a := 256) (b := 256)
      piece_507_0
      piece_507_256)
    (rowPart_join (lo := 512) (a := 256) (b := 256)
      piece_507_512
      piece_507_768))

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_511_0 : rowPart 511 0 256 = true := by decide +kernel
private theorem piece_511_256 : rowPart 511 256 256 = true := by decide +kernel
private theorem piece_511_512 : rowPart 511 512 256 = true := by decide +kernel
private theorem piece_511_768 : rowPart 511 768 256 = true := by decide +kernel

end

theorem high_511 : rowOK 511 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 512) (b := 512)
    (rowPart_join (lo := 0) (a := 256) (b := 256)
      piece_511_0
      piece_511_256)
    (rowPart_join (lo := 512) (a := 256) (b := 256)
      piece_511_512
      piece_511_768))

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_1023_0 : rowPart 1023 0 256 = true := by decide +kernel
private theorem piece_1023_256 : rowPart 1023 256 256 = true := by decide +kernel
private theorem piece_1023_512 : rowPart 1023 512 256 = true := by decide +kernel
private theorem piece_1023_768 : rowPart 1023 768 256 = true := by decide +kernel

end

theorem high_1023 : rowOK 1023 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 512) (b := 512)
    (rowPart_join (lo := 0) (a := 256) (b := 256)
      piece_1023_0
      piece_1023_256)
    (rowPart_join (lo := 512) (a := 256) (b := 256)
      piece_1023_512
      piece_1023_768))

end W390FlagPenalty
