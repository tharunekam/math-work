import W390FlagPenaltyOrder

namespace W390FlagPenalty

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_79_0 : rowPart 79 0 256 = true := by decide +kernel
private theorem piece_79_256 : rowPart 79 256 185 = true := by decide +kernel
private theorem piece_79_441 : rowPart 79 441 20 = true := by decide +kernel
private theorem piece_79_461 : rowPart 79 461 31 = true := by decide +kernel
private theorem piece_79_492 : rowPart 79 492 256 = true := by decide +kernel
private theorem piece_79_748 : rowPart 79 748 47 = true := by decide +kernel
private theorem piece_79_795 : rowPart 79 795 30 = true := by decide +kernel
private theorem piece_79_825 : rowPart 79 825 21 = true := by decide +kernel
private theorem piece_79_846 : rowPart 79 846 48 = true := by decide +kernel
private theorem piece_79_894 : rowPart 79 894 27 = true := by decide +kernel
private theorem piece_79_921 : rowPart 79 921 30 = true := by decide +kernel
private theorem piece_79_951 : rowPart 79 951 18 = true := by decide +kernel
private theorem piece_79_969 : rowPart 79 969 20 = true := by decide +kernel
private theorem piece_79_989 : rowPart 79 989 35 = true := by decide +kernel

end

theorem high_79 : rowOK 79 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 825) (b := 199)
    (rowPart_join (lo := 0) (a := 461) (b := 364)
      (rowPart_join (lo := 0) (a := 256) (b := 205)
        piece_79_0
        (rowPart_join (lo := 256) (a := 185) (b := 20)
          piece_79_256
          piece_79_441))
      (rowPart_join (lo := 461) (a := 287) (b := 77)
        (rowPart_join (lo := 461) (a := 31) (b := 256)
          piece_79_461
          piece_79_492)
        (rowPart_join (lo := 748) (a := 47) (b := 30)
          piece_79_748
          piece_79_795)))
    (rowPart_join (lo := 825) (a := 96) (b := 103)
      (rowPart_join (lo := 825) (a := 21) (b := 75)
        piece_79_825
        (rowPart_join (lo := 846) (a := 48) (b := 27)
          piece_79_846
          piece_79_894))
      (rowPart_join (lo := 921) (a := 48) (b := 55)
        (rowPart_join (lo := 921) (a := 30) (b := 18)
          piece_79_921
          piece_79_951)
        (rowPart_join (lo := 969) (a := 20) (b := 35)
          piece_79_969
          piece_79_989))))

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_235_0 : rowPart 235 0 256 = true := by decide +kernel
private theorem piece_235_256 : rowPart 235 256 256 = true := by decide +kernel
private theorem piece_235_512 : rowPart 235 512 256 = true := by decide +kernel
private theorem piece_235_768 : rowPart 235 768 127 = true := by decide +kernel
private theorem piece_235_895 : rowPart 235 895 129 = true := by decide +kernel

end

theorem high_235 : rowOK 235 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 512) (b := 512)
    (rowPart_join (lo := 0) (a := 256) (b := 256)
      piece_235_0
      piece_235_256)
    (rowPart_join (lo := 512) (a := 256) (b := 256)
      piece_235_512
      (rowPart_join (lo := 768) (a := 127) (b := 129)
        piece_235_768
        piece_235_895)))

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_236_0 : rowPart 236 0 256 = true := by decide +kernel
private theorem piece_236_256 : rowPart 236 256 256 = true := by decide +kernel
private theorem piece_236_512 : rowPart 236 512 256 = true := by decide +kernel
private theorem piece_236_768 : rowPart 236 768 256 = true := by decide +kernel

end

theorem high_236 : rowOK 236 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 512) (b := 512)
    (rowPart_join (lo := 0) (a := 256) (b := 256)
      piece_236_0
      piece_236_256)
    (rowPart_join (lo := 512) (a := 256) (b := 256)
      piece_236_512
      piece_236_768))

section
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem piece_255_0 : rowPart 255 0 256 = true := by decide +kernel
private theorem piece_255_256 : rowPart 255 256 256 = true := by decide +kernel
private theorem piece_255_512 : rowPart 255 512 256 = true := by decide +kernel
private theorem piece_255_768 : rowPart 255 768 256 = true := by decide +kernel

end

theorem high_255 : rowOK 255 = true :=
  rowOK_of_rowPart (rowPart_join (lo := 0) (a := 512) (b := 512)
    (rowPart_join (lo := 0) (a := 256) (b := 256)
      piece_255_0
      piece_255_256)
    (rowPart_join (lo := 512) (a := 256) (b := 256)
      piece_255_512
      piece_255_768))

end W390FlagPenalty
