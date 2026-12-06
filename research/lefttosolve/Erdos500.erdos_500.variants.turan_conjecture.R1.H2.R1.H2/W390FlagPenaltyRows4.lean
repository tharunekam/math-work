import W390FlagPenaltyOrder

namespace W390FlagPenalty

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_86_0 : rowPart 86 0 256 = true := by decide +kernel
private theorem piece_86_256 : rowPart 86 256 222 = true := by decide +kernel
private theorem piece_86_478 : rowPart 86 478 121 = true := by decide +kernel
private theorem piece_86_599 : rowPart 86 599 115 = true := by decide +kernel
private theorem piece_86_714 : rowPart 86 714 15 = true := by decide +kernel
private theorem piece_86_729 : rowPart 86 729 14 = true := by decide +kernel
private theorem piece_86_743 : rowPart 86 743 16 = true := by decide +kernel
private theorem piece_86_759 : rowPart 86 759 156 = true := by decide +kernel
private theorem piece_86_915 : rowPart 86 915 11 = true := by decide +kernel
private theorem piece_86_926 : rowPart 86 926 23 = true := by decide +kernel
private theorem piece_86_949 : rowPart 86 949 10 = true := by decide +kernel
private theorem piece_86_959 : rowPart 86 959 24 = true := by decide +kernel
private theorem piece_86_983 : rowPart 86 983 39 = true := by decide +kernel
private theorem piece_86_1022 : rowPart 86 1022 2 = true := by decide +kernel

end

theorem high_86 : rowOK 86 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 759) (b := 265)
    (rowPart_join (lo := 0) (a := 599) (b := 160)
      (rowPart_join (lo := 0) (a := 256) (b := 343)
        piece_86_0
        (rowPart_join (lo := 256) (a := 222) (b := 121)
          piece_86_256
          piece_86_478))
      (rowPart_join (lo := 599) (a := 130) (b := 30)
        (rowPart_join (lo := 599) (a := 115) (b := 15)
          piece_86_599
          piece_86_714)
        (rowPart_join (lo := 729) (a := 14) (b := 16)
          piece_86_729
          piece_86_743)))
    (rowPart_join (lo := 759) (a := 190) (b := 75)
      (rowPart_join (lo := 759) (a := 156) (b := 34)
        piece_86_759
        (rowPart_join (lo := 915) (a := 11) (b := 23)
          piece_86_915
          piece_86_926))
      (rowPart_join (lo := 949) (a := 34) (b := 41)
        (rowPart_join (lo := 949) (a := 10) (b := 24)
          piece_86_949
          piece_86_959)
        (rowPart_join (lo := 983) (a := 39) (b := 2)
          piece_86_983
          piece_86_1022))))

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_223_0 : rowPart 223 0 256 = true := by decide +kernel
private theorem piece_223_256 : rowPart 223 256 256 = true := by decide +kernel
private theorem piece_223_512 : rowPart 223 512 207 = true := by decide +kernel
private theorem piece_223_719 : rowPart 223 719 48 = true := by decide +kernel
private theorem piece_223_767 : rowPart 223 767 256 = true := by decide +kernel
private theorem piece_223_1023 : rowPart 223 1023 1 = true := by decide +kernel

end

theorem high_223 : rowOK 223 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 719) (b := 305)
    (rowPart_join (lo := 0) (a := 256) (b := 463)
      piece_223_0
      (rowPart_join (lo := 256) (a := 256) (b := 207)
        piece_223_256
        piece_223_512))
    (rowPart_join (lo := 719) (a := 48) (b := 257)
      piece_223_719
      (rowPart_join (lo := 767) (a := 256) (b := 1)
        piece_223_767
        piece_223_1023)))

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_254_0 : rowPart 254 0 256 = true := by decide +kernel
private theorem piece_254_256 : rowPart 254 256 256 = true := by decide +kernel
private theorem piece_254_512 : rowPart 254 512 256 = true := by decide +kernel
private theorem piece_254_768 : rowPart 254 768 256 = true := by decide +kernel

end

theorem high_254 : rowOK 254 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 512) (b := 512)
    (rowPart_join (lo := 0) (a := 256) (b := 256)
      piece_254_0
      piece_254_256)
    (rowPart_join (lo := 512) (a := 256) (b := 256)
      piece_254_512
      piece_254_768))

end W390FlagPenalty
