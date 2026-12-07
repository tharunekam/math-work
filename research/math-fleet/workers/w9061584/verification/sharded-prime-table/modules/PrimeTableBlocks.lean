import W9061584.PrimeTableData

namespace W9061584.Search
set_option maxRecDepth 16384

private theorem prime0 : tableRange entryOK 0 16 = true := by decide +kernel
private theorem prime1 : tableRange entryOK 16 16 = true := by decide +kernel
private theorem prime2 : tableRange entryOK 32 16 = true := by decide +kernel
private theorem prime3 : tableRange entryOK 48 16 = true := by decide +kernel
private theorem prime4 : tableRange entryOK 64 16 = true := by decide +kernel
private theorem prime5 : tableRange entryOK 80 16 = true := by decide +kernel
private theorem prime6 : tableRange entryOK 96 16 = true := by decide +kernel
private theorem prime7 : tableRange entryOK 112 16 = true := by decide +kernel
private theorem prime8 : tableRange entryOK 128 16 = true := by decide +kernel
private theorem prime9 : tableRange entryOK 144 16 = true := by decide +kernel
private theorem prime10 : tableRange entryOK 160 16 = true := by decide +kernel
private theorem prime11 : tableRange entryOK 176 16 = true := by decide +kernel
private theorem prime12 : tableRange entryOK 192 16 = true := by decide +kernel
private theorem prime13 : tableRange entryOK 208 16 = true := by decide +kernel
private theorem prime14 : tableRange entryOK 224 16 = true := by decide +kernel
private theorem prime15 : tableRange entryOK 240 16 = true := by decide +kernel
private theorem prime16 : tableRange entryOK 256 16 = true := by decide +kernel
private theorem prime17 : tableRange entryOK 272 16 = true := by decide +kernel
private theorem prime18 : tableRange entryOK 288 16 = true := by decide +kernel
private theorem prime19 : tableRange entryOK 304 16 = true := by decide +kernel
private theorem prime20 : tableRange entryOK 320 16 = true := by decide +kernel
private theorem prime21 : tableRange entryOK 336 16 = true := by decide +kernel
private theorem prime22 : tableRange entryOK 352 16 = true := by decide +kernel
private theorem prime23 : tableRange entryOK 368 16 = true := by decide +kernel
private theorem prime24 : tableRange entryOK 384 16 = true := by decide +kernel
private theorem prime25 : tableRange entryOK 400 16 = true := by decide +kernel
private theorem prime26 : tableRange entryOK 416 16 = true := by decide +kernel
private theorem prime27 : tableRange entryOK 432 16 = true := by decide +kernel
private theorem prime28 : tableRange entryOK 448 16 = true := by decide +kernel
private theorem prime29 : tableRange entryOK 464 16 = true := by decide +kernel
private theorem prime30 : tableRange entryOK 480 16 = true := by decide +kernel
private theorem prime31 : tableRange entryOK 496 16 = true := by decide +kernel
private theorem prime32 : tableRange entryOK 512 16 = true := by decide +kernel
private theorem prime33 : tableRange entryOK 528 16 = true := by decide +kernel
private theorem prime34 : tableRange entryOK 544 16 = true := by decide +kernel
private theorem prime35 : tableRange entryOK 560 16 = true := by decide +kernel
private theorem prime36 : tableRange entryOK 576 16 = true := by decide +kernel
private theorem prime37 : tableRange entryOK 592 16 = true := by decide +kernel
private theorem prime38 : tableRange entryOK 608 16 = true := by decide +kernel
private theorem prime39 : tableRange entryOK 624 16 = true := by decide +kernel
private theorem prime40 : tableRange entryOK 640 16 = true := by decide +kernel
private theorem prime41 : tableRange entryOK 656 16 = true := by decide +kernel
private theorem prime42 : tableRange entryOK 672 16 = true := by decide +kernel
private theorem prime43 : tableRange entryOK 688 16 = true := by decide +kernel
private theorem prime44 : tableRange entryOK 704 16 = true := by decide +kernel
private theorem prime45 : tableRange entryOK 720 16 = true := by decide +kernel
private theorem prime46 : tableRange entryOK 736 16 = true := by decide +kernel
private theorem prime47 : tableRange entryOK 752 16 = true := by decide +kernel
private theorem prime48 : tableRange entryOK 768 16 = true := by decide +kernel
private theorem prime49 : tableRange entryOK 784 16 = true := by decide +kernel
private theorem prime50 : tableRange entryOK 800 16 = true := by decide +kernel
private theorem prime51 : tableRange entryOK 816 16 = true := by decide +kernel
private theorem prime52 : tableRange entryOK 832 16 = true := by decide +kernel
private theorem prime53 : tableRange entryOK 848 16 = true := by decide +kernel
private theorem prime54 : tableRange entryOK 864 16 = true := by decide +kernel
private theorem prime55 : tableRange entryOK 880 16 = true := by decide +kernel
private theorem prime56 : tableRange entryOK 896 16 = true := by decide +kernel

private theorem prime_span : checkedSpan entryOK 0 912 :=
  joinSpans (joinSpans (joinSpans (joinSpans (joinSpans (span_of_tableRange prime0) (joinSpans (span_of_tableRange prime1) (span_of_tableRange prime2))) (joinSpans (joinSpans (span_of_tableRange prime3) (span_of_tableRange prime4)) (joinSpans (span_of_tableRange prime5) (span_of_tableRange prime6)))) (joinSpans (joinSpans (span_of_tableRange prime7) (joinSpans (span_of_tableRange prime8) (span_of_tableRange prime9))) (joinSpans (joinSpans (span_of_tableRange prime10) (span_of_tableRange prime11)) (joinSpans (span_of_tableRange prime12) (span_of_tableRange prime13))))) (joinSpans (joinSpans (joinSpans (span_of_tableRange prime14) (joinSpans (span_of_tableRange prime15) (span_of_tableRange prime16))) (joinSpans (joinSpans (span_of_tableRange prime17) (span_of_tableRange prime18)) (joinSpans (span_of_tableRange prime19) (span_of_tableRange prime20)))) (joinSpans (joinSpans (span_of_tableRange prime21) (joinSpans (span_of_tableRange prime22) (span_of_tableRange prime23))) (joinSpans (joinSpans (span_of_tableRange prime24) (span_of_tableRange prime25)) (joinSpans (span_of_tableRange prime26) (span_of_tableRange prime27)))))) (joinSpans (joinSpans (joinSpans (joinSpans (span_of_tableRange prime28) (joinSpans (span_of_tableRange prime29) (span_of_tableRange prime30))) (joinSpans (joinSpans (span_of_tableRange prime31) (span_of_tableRange prime32)) (joinSpans (span_of_tableRange prime33) (span_of_tableRange prime34)))) (joinSpans (joinSpans (span_of_tableRange prime35) (joinSpans (span_of_tableRange prime36) (span_of_tableRange prime37))) (joinSpans (joinSpans (span_of_tableRange prime38) (span_of_tableRange prime39)) (joinSpans (span_of_tableRange prime40) (span_of_tableRange prime41))))) (joinSpans (joinSpans (joinSpans (span_of_tableRange prime42) (joinSpans (span_of_tableRange prime43) (span_of_tableRange prime44))) (joinSpans (joinSpans (span_of_tableRange prime45) (span_of_tableRange prime46)) (joinSpans (span_of_tableRange prime47) (span_of_tableRange prime48)))) (joinSpans (joinSpans (joinSpans (span_of_tableRange prime49) (span_of_tableRange prime50)) (joinSpans (span_of_tableRange prime51) (span_of_tableRange prime52))) (joinSpans (joinSpans (span_of_tableRange prime53) (span_of_tableRange prime54)) (joinSpans (span_of_tableRange prime55) (span_of_tableRange prime56))))))

theorem prime_valid {i : ℕ} (hi : i ≤ 900) : entryOK i = true :=
  prime_span i (Nat.zero_le _) (by omega)

end W9061584.Search
