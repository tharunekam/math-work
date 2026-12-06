import W390FlagPenaltyOrder

namespace W390FlagPenalty

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_94_0 : rowPart 94 0 256 = true := by decide +kernel
private theorem piece_94_256 : rowPart 94 256 249 = true := by decide +kernel
private theorem piece_94_505 : rowPart 94 505 224 = true := by decide +kernel
private theorem piece_94_729 : rowPart 94 729 29 = true := by decide +kernel
private theorem piece_94_758 : rowPart 94 758 8 = true := by decide +kernel
private theorem piece_94_766 : rowPart 94 766 87 = true := by decide +kernel
private theorem piece_94_853 : rowPart 94 853 14 = true := by decide +kernel
private theorem piece_94_867 : rowPart 94 867 16 = true := by decide +kernel
private theorem piece_94_883 : rowPart 94 883 9 = true := by decide +kernel
private theorem piece_94_892 : rowPart 94 892 109 = true := by decide +kernel
private theorem piece_94_1001 : rowPart 94 1001 15 = true := by decide +kernel
private theorem piece_94_1016 : rowPart 94 1016 8 = true := by decide +kernel

end

theorem high_94 : rowOK 94 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 853) (b := 171)
    (rowPart_join (lo := 0) (a := 729) (b := 124)
      (rowPart_join (lo := 0) (a := 256) (b := 473)
        piece_94_0
        (rowPart_join (lo := 256) (a := 249) (b := 224)
          piece_94_256
          piece_94_505))
      (rowPart_join (lo := 729) (a := 29) (b := 95)
        piece_94_729
        (rowPart_join (lo := 758) (a := 8) (b := 87)
          piece_94_758
          piece_94_766)))
    (rowPart_join (lo := 853) (a := 39) (b := 132)
      (rowPart_join (lo := 853) (a := 14) (b := 25)
        piece_94_853
        (rowPart_join (lo := 867) (a := 16) (b := 9)
          piece_94_867
          piece_94_883))
      (rowPart_join (lo := 892) (a := 109) (b := 23)
        piece_94_892
        (rowPart_join (lo := 1001) (a := 15) (b := 8)
          piece_94_1001
          piece_94_1016))))

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_117_0 : rowPart 117 0 256 = true := by decide +kernel
private theorem piece_117_256 : rowPart 117 256 256 = true := by decide +kernel
private theorem piece_117_512 : rowPart 117 512 256 = true := by decide +kernel
private theorem piece_117_768 : rowPart 117 768 126 = true := by decide +kernel
private theorem piece_117_894 : rowPart 117 894 113 = true := by decide +kernel
private theorem piece_117_1007 : rowPart 117 1007 16 = true := by decide +kernel
private theorem piece_117_1023 : rowPart 117 1023 1 = true := by decide +kernel

end

theorem high_117 : rowOK 117 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 768) (b := 256)
    (rowPart_join (lo := 0) (a := 256) (b := 512)
      piece_117_0
      (rowPart_join (lo := 256) (a := 256) (b := 256)
        piece_117_256
        piece_117_512))
    (rowPart_join (lo := 768) (a := 239) (b := 17)
      (rowPart_join (lo := 768) (a := 126) (b := 113)
        piece_117_768
        piece_117_894)
      (rowPart_join (lo := 1007) (a := 16) (b := 1)
        piece_117_1007
        piece_117_1023)))

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_127_0 : rowPart 127 0 256 = true := by decide +kernel
private theorem piece_127_256 : rowPart 127 256 256 = true := by decide +kernel
private theorem piece_127_512 : rowPart 127 512 256 = true := by decide +kernel
private theorem piece_127_768 : rowPart 127 768 256 = true := by decide +kernel

end

theorem high_127 : rowOK 127 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 512) (b := 512)
    (rowPart_join (lo := 0) (a := 256) (b := 256)
      piece_127_0
      piece_127_256)
    (rowPart_join (lo := 512) (a := 256) (b := 256)
      piece_127_512
      piece_127_768))

end W390FlagPenalty
