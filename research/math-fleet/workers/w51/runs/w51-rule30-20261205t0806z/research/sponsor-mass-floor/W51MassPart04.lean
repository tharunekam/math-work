module

public import W51MassWindow

@[expose] public section
namespace W51.MassWindow
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem b96 : walk 42 1024 98304 3691047846191 = 231263308587 := by decide +kernel
private theorem b97 : walk 42 1024 99328 231263308587 = 2057660661760 := by decide +kernel
private theorem b98 : walk 42 1024 100352 2057660661760 = 3538055820721 := by decide +kernel
private theorem b97_99 : walk 42 2048 99328 231263308587 = 3538055820721 := by
  have split := walk_add 42 1024 1024 99328 231263308587
  rw [b97, b98] at split
  exact split
private theorem b96_99 : walk 42 3072 98304 3691047846191 = 3538055820721 := by
  have split := walk_add 42 1024 2048 98304 3691047846191
  rw [b96, b97_99] at split
  exact split
private theorem b99 : walk 42 1024 101376 3538055820721 = 546222204489 := by decide +kernel
private theorem b100 : walk 42 1024 102400 546222204489 = 1427391089225 := by decide +kernel
private theorem b101 : walk 42 1024 103424 1427391089225 = 2708568480085 := by decide +kernel
private theorem b100_102 : walk 42 2048 102400 546222204489 = 2708568480085 := by
  have split := walk_add 42 1024 1024 102400 546222204489
  rw [b100, b101] at split
  exact split
private theorem b99_102 : walk 42 3072 101376 3538055820721 = 2708568480085 := by
  have split := walk_add 42 1024 2048 101376 3538055820721
  rw [b99, b100_102] at split
  exact split
private theorem b96_102 : walk 42 6144 98304 3691047846191 = 2708568480085 := by
  have split := walk_add 42 3072 3072 98304 3691047846191
  rw [b96_99, b99_102] at split
  exact split
private theorem b102 : walk 42 1024 104448 2708568480085 = 2237598302511 := by decide +kernel
private theorem b103 : walk 42 1024 105472 2237598302511 = 3224384178987 := by decide +kernel
private theorem b104 : walk 42 1024 106496 3224384178987 = 58466107392 := by decide +kernel
private theorem b103_105 : walk 42 2048 105472 2237598302511 = 58466107392 := by
  have split := walk_add 42 1024 1024 105472 2237598302511
  rw [b103, b104] at split
  exact split
private theorem b102_105 : walk 42 3072 104448 2708568480085 = 58466107392 := by
  have split := walk_add 42 1024 2048 104448 2708568480085
  rw [b102, b103_105] at split
  exact split
private theorem b105 : walk 42 1024 107520 58466107392 = 1842366346673 := by decide +kernel
private theorem b106 : walk 42 1024 108544 1842366346673 = 553264965193 := by decide +kernel
private theorem b107 : walk 42 1024 109568 553264965193 = 2250205006409 := by decide +kernel
private theorem b106_108 : walk 42 2048 108544 1842366346673 = 2250205006409 := by
  have split := walk_add 42 1024 1024 108544 1842366346673
  rw [b106, b107] at split
  exact split
private theorem b105_108 : walk 42 3072 107520 58466107392 = 2250205006409 := by
  have split := walk_add 42 1024 2048 107520 58466107392
  rw [b105, b106_108] at split
  exact split
private theorem b102_108 : walk 42 6144 104448 2708568480085 = 2250205006409 := by
  have split := walk_add 42 3072 3072 104448 2708568480085
  rw [b102_105, b105_108] at split
  exact split
private theorem b96_108 : walk 42 12288 98304 3691047846191 = 2250205006409 := by
  have split := walk_add 42 6144 6144 98304 3691047846191
  rw [b96_102, b102_108] at split
  exact split
private theorem b108 : walk 42 1024 110592 2250205006409 = 2791840618837 := by decide +kernel
private theorem b109 : walk 42 1024 111616 2791840618837 = 2493886529839 := by decide +kernel
private theorem b110 : walk 42 1024 112640 2493886529839 = 1147016186667 := by decide +kernel
private theorem b109_111 : walk 42 2048 111616 2791840618837 = 1147016186667 := by
  have split := walk_add 42 1024 1024 111616 2791840618837
  rw [b109, b110] at split
  exact split
private theorem b108_111 : walk 42 3072 110592 2250205006409 = 1147016186667 := by
  have split := walk_add 42 1024 2048 110592 2250205006409
  rw [b108, b109_111] at split
  exact split
private theorem b111 : walk 42 1024 113664 1147016186667 = 2580738605056 := by decide +kernel
private theorem b112 : walk 42 1024 114688 2580738605056 = 2806818764209 := by decide +kernel
private theorem b113 : walk 42 1024 115712 2806818764209 = 2456092239433 := by decide +kernel
private theorem b112_114 : walk 42 2048 114688 2580738605056 = 2456092239433 := by
  have split := walk_add 42 1024 1024 114688 2580738605056
  rw [b112, b113] at split
  exact split
private theorem b111_114 : walk 42 3072 113664 1147016186667 = 2456092239433 := by
  have split := walk_add 42 1024 2048 113664 1147016186667
  rw [b111, b112_114] at split
  exact split
private theorem b108_114 : walk 42 6144 110592 2250205006409 = 2456092239433 := by
  have split := walk_add 42 3072 3072 110592 2250205006409
  rw [b108_111, b111_114] at split
  exact split
private theorem b114 : walk 42 1024 116736 2456092239433 = 1648793717321 := by decide +kernel
private theorem b115 : walk 42 1024 117760 1648793717321 = 2321201437013 := by decide +kernel
private theorem b116 : walk 42 1024 118784 2321201437013 = 2319695511855 := by decide +kernel
private theorem b115_117 : walk 42 2048 117760 1648793717321 = 2319695511855 := by
  have split := walk_add 42 1024 1024 117760 1648793717321
  rw [b115, b116] at split
  exact split
private theorem b114_117 : walk 42 3072 116736 2456092239433 = 2319695511855 := by
  have split := walk_add 42 1024 2048 116736 2456092239433
  rw [b114, b115_117] at split
  exact split
private theorem b117 : walk 42 1024 119808 2319695511855 = 4356760275755 := by decide +kernel
private theorem b118 : walk 42 1024 120832 4356760275755 = 2640536272896 := by decide +kernel
private theorem b119 : walk 42 1024 121856 2640536272896 = 3471662609841 := by decide +kernel
private theorem b118_120 : walk 42 2048 120832 4356760275755 = 3471662609841 := by
  have split := walk_add 42 1024 1024 120832 4356760275755
  rw [b118, b119] at split
  exact split
private theorem b117_120 : walk 42 3072 119808 2319695511855 = 3471662609841 := by
  have split := walk_add 42 1024 2048 119808 2319695511855
  rw [b117, b118_120] at split
  exact split
private theorem b114_120 : walk 42 6144 116736 2456092239433 = 3471662609841 := by
  have split := walk_add 42 3072 3072 116736 2456092239433
  rw [b114_117, b117_120] at split
  exact split
private theorem b108_120 : walk 42 12288 110592 2250205006409 = 3471662609841 := by
  have split := walk_add 42 6144 6144 110592 2250205006409
  rw [b108_114, b114_120] at split
  exact split
theorem segment4 : walk 42 24576 98304 3691047846191 = 3471662609841 := by
  have split := walk_add 42 12288 12288 98304 3691047846191
  rw [b96_108, b108_120] at split
  exact split

#print axioms segment4

end W51.MassWindow
