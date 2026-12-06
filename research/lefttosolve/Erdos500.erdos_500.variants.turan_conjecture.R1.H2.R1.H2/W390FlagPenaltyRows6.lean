import W390FlagPenaltyOrder

namespace W390FlagPenalty

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_87_0 : rowPart 87 0 256 = true := by decide +kernel
private theorem piece_87_256 : rowPart 87 256 254 = true := by decide +kernel
private theorem piece_87_510 : rowPart 87 510 220 = true := by decide +kernel
private theorem piece_87_730 : rowPart 87 730 13 = true := by decide +kernel
private theorem piece_87_743 : rowPart 87 743 14 = true := by decide +kernel
private theorem piece_87_757 : rowPart 87 757 10 = true := by decide +kernel
private theorem piece_87_767 : rowPart 87 767 176 = true := by decide +kernel
private theorem piece_87_943 : rowPart 87 943 14 = true := by decide +kernel
private theorem piece_87_957 : rowPart 87 957 16 = true := by decide +kernel
private theorem piece_87_973 : rowPart 87 973 18 = true := by decide +kernel
private theorem piece_87_991 : rowPart 87 991 33 = true := by decide +kernel

end

theorem high_87 : rowOK 87 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 757) (b := 267)
    (rowPart_join (lo := 0) (a := 510) (b := 247)
      (rowPart_join (lo := 0) (a := 256) (b := 254)
        piece_87_0
        piece_87_256)
      (rowPart_join (lo := 510) (a := 220) (b := 27)
        piece_87_510
        (rowPart_join (lo := 730) (a := 13) (b := 14)
          piece_87_730
          piece_87_743)))
    (rowPart_join (lo := 757) (a := 200) (b := 67)
      (rowPart_join (lo := 757) (a := 10) (b := 190)
        piece_87_757
        (rowPart_join (lo := 767) (a := 176) (b := 14)
          piece_87_767
          piece_87_943))
      (rowPart_join (lo := 957) (a := 16) (b := 51)
        piece_87_957
        (rowPart_join (lo := 973) (a := 18) (b := 33)
          piece_87_973
          piece_87_991))))

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_119_0 : rowPart 119 0 256 = true := by decide +kernel
private theorem piece_119_256 : rowPart 119 256 256 = true := by decide +kernel
private theorem piece_119_512 : rowPart 119 512 256 = true := by decide +kernel
private theorem piece_119_768 : rowPart 119 768 217 = true := by decide +kernel
private theorem piece_119_985 : rowPart 119 985 30 = true := by decide +kernel
private theorem piece_119_1015 : rowPart 119 1015 9 = true := by decide +kernel

end

theorem high_119 : rowOK 119 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 768) (b := 256)
    (rowPart_join (lo := 0) (a := 256) (b := 512)
      piece_119_0
      (rowPart_join (lo := 256) (a := 256) (b := 256)
        piece_119_256
        piece_119_512))
    (rowPart_join (lo := 768) (a := 217) (b := 39)
      piece_119_768
      (rowPart_join (lo := 985) (a := 30) (b := 9)
        piece_119_985
        piece_119_1015)))

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_237_0 : rowPart 237 0 256 = true := by decide +kernel
private theorem piece_237_256 : rowPart 237 256 256 = true := by decide +kernel
private theorem piece_237_512 : rowPart 237 512 256 = true := by decide +kernel
private theorem piece_237_768 : rowPart 237 768 127 = true := by decide +kernel
private theorem piece_237_895 : rowPart 237 895 125 = true := by decide +kernel
private theorem piece_237_1020 : rowPart 237 1020 4 = true := by decide +kernel

end

theorem high_237 : rowOK 237 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 768) (b := 256)
    (rowPart_join (lo := 0) (a := 256) (b := 512)
      piece_237_0
      (rowPart_join (lo := 256) (a := 256) (b := 256)
        piece_237_256
        piece_237_512))
    (rowPart_join (lo := 768) (a := 127) (b := 129)
      piece_237_768
      (rowPart_join (lo := 895) (a := 125) (b := 4)
        piece_237_895
        piece_237_1020)))

end W390FlagPenalty
