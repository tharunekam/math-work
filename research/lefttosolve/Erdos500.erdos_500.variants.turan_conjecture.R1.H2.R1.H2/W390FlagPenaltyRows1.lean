import W390FlagPenaltyOrder

namespace W390FlagPenalty

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_77_0 : rowPart 77 0 256 = true := by decide +kernel
private theorem piece_77_256 : rowPart 77 256 95 = true := by decide +kernel
private theorem piece_77_351 : rowPart 77 351 72 = true := by decide +kernel
private theorem piece_77_423 : rowPart 77 423 23 = true := by decide +kernel
private theorem piece_77_446 : rowPart 77 446 32 = true := by decide +kernel
private theorem piece_77_478 : rowPart 77 478 125 = true := by decide +kernel
private theorem piece_77_603 : rowPart 77 603 66 = true := by decide +kernel
private theorem piece_77_669 : rowPart 77 669 31 = true := by decide +kernel
private theorem piece_77_700 : rowPart 77 700 18 = true := by decide +kernel
private theorem piece_77_718 : rowPart 77 718 31 = true := by decide +kernel
private theorem piece_77_749 : rowPart 77 749 46 = true := by decide +kernel
private theorem piece_77_795 : rowPart 77 795 13 = true := by decide +kernel
private theorem piece_77_808 : rowPart 77 808 14 = true := by decide +kernel
private theorem piece_77_822 : rowPart 77 822 8 = true := by decide +kernel
private theorem piece_77_830 : rowPart 77 830 29 = true := by decide +kernel
private theorem piece_77_859 : rowPart 77 859 20 = true := by decide +kernel
private theorem piece_77_879 : rowPart 77 879 40 = true := by decide +kernel
private theorem piece_77_919 : rowPart 77 919 17 = true := by decide +kernel
private theorem piece_77_936 : rowPart 77 936 14 = true := by decide +kernel
private theorem piece_77_950 : rowPart 77 950 8 = true := by decide +kernel
private theorem piece_77_958 : rowPart 77 958 29 = true := by decide +kernel
private theorem piece_77_987 : rowPart 77 987 20 = true := by decide +kernel
private theorem piece_77_1007 : rowPart 77 1007 17 = true := by decide +kernel

end

theorem high_77 : rowOK 77 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 795) (b := 229)
    (rowPart_join (lo := 0) (a := 478) (b := 317)
      (rowPart_join (lo := 0) (a := 351) (b := 127)
        (rowPart_join (lo := 0) (a := 256) (b := 95)
          piece_77_0
          piece_77_256)
        (rowPart_join (lo := 351) (a := 72) (b := 55)
          piece_77_351
          (rowPart_join (lo := 423) (a := 23) (b := 32)
            piece_77_423
            piece_77_446)))
      (rowPart_join (lo := 478) (a := 222) (b := 95)
        (rowPart_join (lo := 478) (a := 125) (b := 97)
          piece_77_478
          (rowPart_join (lo := 603) (a := 66) (b := 31)
            piece_77_603
            piece_77_669))
        (rowPart_join (lo := 700) (a := 18) (b := 77)
          piece_77_700
          (rowPart_join (lo := 718) (a := 31) (b := 46)
            piece_77_718
            piece_77_749))))
    (rowPart_join (lo := 795) (a := 124) (b := 105)
      (rowPart_join (lo := 795) (a := 35) (b := 89)
        (rowPart_join (lo := 795) (a := 13) (b := 22)
          piece_77_795
          (rowPart_join (lo := 808) (a := 14) (b := 8)
            piece_77_808
            piece_77_822))
        (rowPart_join (lo := 830) (a := 29) (b := 60)
          piece_77_830
          (rowPart_join (lo := 859) (a := 20) (b := 40)
            piece_77_859
            piece_77_879)))
      (rowPart_join (lo := 919) (a := 39) (b := 66)
        (rowPart_join (lo := 919) (a := 17) (b := 22)
          piece_77_919
          (rowPart_join (lo := 936) (a := 14) (b := 8)
            piece_77_936
            piece_77_950))
        (rowPart_join (lo := 958) (a := 29) (b := 37)
          piece_77_958
          (rowPart_join (lo := 987) (a := 20) (b := 17)
            piece_77_987
            piece_77_1007)))))

end W390FlagPenalty
