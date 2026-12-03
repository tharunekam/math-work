namespace A187142Comparison

private def agrees (k : ℕ) : Bool :=
  decide (k = 0) || decide (A187142Cert.count k = A187142Minimum.count k)

private def checkBlock (b : ℕ) : Bool :=
  (List.range 8).all fun i => agrees (8 * b + i)

set_option maxRecDepth 8192 in
private theorem block0 : checkBlock 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block1 : checkBlock 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block2 : checkBlock 2 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block3 : checkBlock 3 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block4 : checkBlock 4 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block5 : checkBlock 5 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block6 : checkBlock 6 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block7 : checkBlock 7 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block8 : checkBlock 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block9 : checkBlock 9 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block10 : checkBlock 10 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block11 : checkBlock 11 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block12 : checkBlock 12 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block13 : checkBlock 13 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block14 : checkBlock 14 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block15 : checkBlock 15 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block16 : checkBlock 16 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block17 : checkBlock 17 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block18 : checkBlock 18 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block19 : checkBlock 19 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block20 : checkBlock 20 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block21 : checkBlock 21 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block22 : checkBlock 22 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block23 : checkBlock 23 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block24 : checkBlock 24 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block25 : checkBlock 25 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block26 : checkBlock 26 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block27 : checkBlock 27 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block28 : checkBlock 28 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block29 : checkBlock 29 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block30 : checkBlock 30 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block31 : checkBlock 31 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block32 : checkBlock 32 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block33 : checkBlock 33 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block34 : checkBlock 34 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block35 : checkBlock 35 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block36 : checkBlock 36 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block37 : checkBlock 37 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block38 : checkBlock 38 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block39 : checkBlock 39 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block40 : checkBlock 40 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block41 : checkBlock 41 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block42 : checkBlock 42 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block43 : checkBlock 43 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block44 : checkBlock 44 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block45 : checkBlock 45 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block46 : checkBlock 46 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block47 : checkBlock 47 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block48 : checkBlock 48 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block49 : checkBlock 49 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block50 : checkBlock 50 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block51 : checkBlock 51 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block52 : checkBlock 52 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block53 : checkBlock 53 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block54 : checkBlock 54 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block55 : checkBlock 55 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block56 : checkBlock 56 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block57 : checkBlock 57 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block58 : checkBlock 58 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block59 : checkBlock 59 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block60 : checkBlock 60 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block61 : checkBlock 61 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block62 : checkBlock 62 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block63 : checkBlock 63 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block64 : checkBlock 64 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block65 : checkBlock 65 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block66 : checkBlock 66 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block67 : checkBlock 67 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block68 : checkBlock 68 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block69 : checkBlock 69 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block70 : checkBlock 70 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block71 : checkBlock 71 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block72 : checkBlock 72 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block73 : checkBlock 73 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block74 : checkBlock 74 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block75 : checkBlock 75 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block76 : checkBlock 76 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block77 : checkBlock 77 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block78 : checkBlock 78 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block79 : checkBlock 79 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block80 : checkBlock 80 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block81 : checkBlock 81 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block82 : checkBlock 82 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block83 : checkBlock 83 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block84 : checkBlock 84 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block85 : checkBlock 85 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block86 : checkBlock 86 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block87 : checkBlock 87 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block88 : checkBlock 88 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block89 : checkBlock 89 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block90 : checkBlock 90 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block91 : checkBlock 91 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block92 : checkBlock 92 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block93 : checkBlock 93 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block94 : checkBlock 94 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block95 : checkBlock 95 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block96 : checkBlock 96 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block97 : checkBlock 97 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block98 : checkBlock 98 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block99 : checkBlock 99 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block100 : checkBlock 100 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block101 : checkBlock 101 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block102 : checkBlock 102 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block103 : checkBlock 103 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block104 : checkBlock 104 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block105 : checkBlock 105 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block106 : checkBlock 106 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block107 : checkBlock 107 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block108 : checkBlock 108 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block109 : checkBlock 109 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block110 : checkBlock 110 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block111 : checkBlock 111 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block112 : checkBlock 112 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block113 : checkBlock 113 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem block114 : checkBlock 114 = true := by decide +kernel

private theorem allBlocks (b : ℕ) (hb : b < 115) : checkBlock b = true := by
  interval_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67
  · exact block68
  · exact block69
  · exact block70
  · exact block71
  · exact block72
  · exact block73
  · exact block74
  · exact block75
  · exact block76
  · exact block77
  · exact block78
  · exact block79
  · exact block80
  · exact block81
  · exact block82
  · exact block83
  · exact block84
  · exact block85
  · exact block86
  · exact block87
  · exact block88
  · exact block89
  · exact block90
  · exact block91
  · exact block92
  · exact block93
  · exact block94
  · exact block95
  · exact block96
  · exact block97
  · exact block98
  · exact block99
  · exact block100
  · exact block101
  · exact block102
  · exact block103
  · exact block104
  · exact block105
  · exact block106
  · exact block107
  · exact block108
  · exact block109
  · exact block110
  · exact block111
  · exact block112
  · exact block113
  · exact block114

theorem counts_agree {k : ℕ} (hk : 1 ≤ k) (hmax : k ≤ 919) :
    A187142Cert.count k = A187142Minimum.count k := by
  have h := allBlocks (k / 8) (by omega)
  simp only [checkBlock, List.all_eq_true, List.mem_range] at h
  have hv := h (k % 8) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod k 8] at hv
  simpa only [agrees, show k ≠ 0 by omega, decide_false, Bool.false_or, decide_eq_true_eq] using hv

end A187142Comparison
