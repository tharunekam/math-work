import W390FlagPenaltyOrder

namespace W390FlagPenalty

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_75_0 : rowPart 75 0 203 = true := by decide +kernel
private theorem piece_75_203 : rowPart 75 203 20 = true := by decide +kernel
private theorem piece_75_223 : rowPart 75 223 112 = true := by decide +kernel
private theorem piece_75_335 : rowPart 75 335 32 = true := by decide +kernel
private theorem piece_75_367 : rowPart 75 367 256 = true := by decide +kernel
private theorem piece_75_623 : rowPart 75 623 256 = true := by decide +kernel
private theorem piece_75_879 : rowPart 75 879 145 = true := by decide +kernel

end

theorem high_75 : rowOK 75 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 335) (b := 689)
    (rowPart_join (lo := 0) (a := 203) (b := 132)
      piece_75_0
      (rowPart_join (lo := 203) (a := 20) (b := 112)
        piece_75_203
        piece_75_223))
    (rowPart_join (lo := 335) (a := 288) (b := 401)
      (rowPart_join (lo := 335) (a := 32) (b := 256)
        piece_75_335
        piece_75_367)
      (rowPart_join (lo := 623) (a := 256) (b := 145)
        piece_75_623
        piece_75_879)))

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_95_0 : rowPart 95 0 256 = true := by decide +kernel
private theorem piece_95_256 : rowPart 95 256 256 = true := by decide +kernel
private theorem piece_95_512 : rowPart 95 512 255 = true := by decide +kernel
private theorem piece_95_767 : rowPart 95 767 85 = true := by decide +kernel
private theorem piece_95_852 : rowPart 95 852 15 = true := by decide +kernel
private theorem piece_95_867 : rowPart 95 867 10 = true := by decide +kernel
private theorem piece_95_877 : rowPart 95 877 12 = true := by decide +kernel
private theorem piece_95_889 : rowPart 95 889 108 = true := by decide +kernel
private theorem piece_95_997 : rowPart 95 997 14 = true := by decide +kernel
private theorem piece_95_1011 : rowPart 95 1011 10 = true := by decide +kernel
private theorem piece_95_1021 : rowPart 95 1021 3 = true := by decide +kernel

end

theorem high_95 : rowOK 95 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 867) (b := 157)
    (rowPart_join (lo := 0) (a := 512) (b := 355)
      (rowPart_join (lo := 0) (a := 256) (b := 256)
        piece_95_0
        piece_95_256)
      (rowPart_join (lo := 512) (a := 255) (b := 100)
        piece_95_512
        (rowPart_join (lo := 767) (a := 85) (b := 15)
          piece_95_767
          piece_95_852)))
    (rowPart_join (lo := 867) (a := 130) (b := 27)
      (rowPart_join (lo := 867) (a := 10) (b := 120)
        piece_95_867
        (rowPart_join (lo := 877) (a := 12) (b := 108)
          piece_95_877
          piece_95_889))
      (rowPart_join (lo := 997) (a := 14) (b := 13)
        piece_95_997
        (rowPart_join (lo := 1011) (a := 10) (b := 3)
          piece_95_1011
          piece_95_1021))))

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_116_0 : rowPart 116 0 256 = true := by decide +kernel
private theorem piece_116_256 : rowPart 116 256 256 = true := by decide +kernel
private theorem piece_116_512 : rowPart 116 512 256 = true := by decide +kernel
private theorem piece_116_768 : rowPart 116 768 256 = true := by decide +kernel

end

theorem high_116 : rowOK 116 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 512) (b := 512)
    (rowPart_join (lo := 0) (a := 256) (b := 256)
      piece_116_0
      piece_116_256)
    (rowPart_join (lo := 512) (a := 256) (b := 256)
      piece_116_512
      piece_116_768))

end W390FlagPenalty
