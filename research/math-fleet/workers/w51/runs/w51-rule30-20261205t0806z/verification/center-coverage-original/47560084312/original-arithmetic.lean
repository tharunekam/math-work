import W51CoverageBlock0
import W51CoverageBlock1
import W51CoverageBlock2
import W51CoverageBlock3
import W51CoverageBlock4
import W51CoverageBlock5
import W51CoverageBlock6
import W51CoverageBlock7
import W51CoverageBlock8
import W51CoverageBlock9
import W51CoverageBlock10
import W51CoverageBlock11
import W51CoverageBlock12
import W51CoverageBlock13
import W51CoverageBlock14
import W51CoverageBlock15

/-! Connect all 125 kernel-checked transitions into the exact full orbit. -/

namespace W51.CenterCoverage.Arithmetic
open W51.CenterCoverage W51.CenterCoverage.Chain

private theorem steps (i : Nat) (hi : i<125) : Good i := by
  match i with
  | 0 => exact W51.CenterCoverage.Block0.step0
  | 1 => exact W51.CenterCoverage.Block0.step1
  | 2 => exact W51.CenterCoverage.Block0.step2
  | 3 => exact W51.CenterCoverage.Block0.step3
  | 4 => exact W51.CenterCoverage.Block0.step4
  | 5 => exact W51.CenterCoverage.Block0.step5
  | 6 => exact W51.CenterCoverage.Block0.step6
  | 7 => exact W51.CenterCoverage.Block0.step7
  | 8 => exact W51.CenterCoverage.Block1.step8
  | 9 => exact W51.CenterCoverage.Block1.step9
  | 10 => exact W51.CenterCoverage.Block1.step10
  | 11 => exact W51.CenterCoverage.Block1.step11
  | 12 => exact W51.CenterCoverage.Block1.step12
  | 13 => exact W51.CenterCoverage.Block1.step13
  | 14 => exact W51.CenterCoverage.Block1.step14
  | 15 => exact W51.CenterCoverage.Block1.step15
  | 16 => exact W51.CenterCoverage.Block2.step16
  | 17 => exact W51.CenterCoverage.Block2.step17
  | 18 => exact W51.CenterCoverage.Block2.step18
  | 19 => exact W51.CenterCoverage.Block2.step19
  | 20 => exact W51.CenterCoverage.Block2.step20
  | 21 => exact W51.CenterCoverage.Block2.step21
  | 22 => exact W51.CenterCoverage.Block2.step22
  | 23 => exact W51.CenterCoverage.Block2.step23
  | 24 => exact W51.CenterCoverage.Block3.step24
  | 25 => exact W51.CenterCoverage.Block3.step25
  | 26 => exact W51.CenterCoverage.Block3.step26
  | 27 => exact W51.CenterCoverage.Block3.step27
  | 28 => exact W51.CenterCoverage.Block3.step28
  | 29 => exact W51.CenterCoverage.Block3.step29
  | 30 => exact W51.CenterCoverage.Block3.step30
  | 31 => exact W51.CenterCoverage.Block3.step31
  | 32 => exact W51.CenterCoverage.Block4.step32
  | 33 => exact W51.CenterCoverage.Block4.step33
  | 34 => exact W51.CenterCoverage.Block4.step34
  | 35 => exact W51.CenterCoverage.Block4.step35
  | 36 => exact W51.CenterCoverage.Block4.step36
  | 37 => exact W51.CenterCoverage.Block4.step37
  | 38 => exact W51.CenterCoverage.Block4.step38
  | 39 => exact W51.CenterCoverage.Block4.step39
  | 40 => exact W51.CenterCoverage.Block5.step40
  | 41 => exact W51.CenterCoverage.Block5.step41
  | 42 => exact W51.CenterCoverage.Block5.step42
  | 43 => exact W51.CenterCoverage.Block5.step43
  | 44 => exact W51.CenterCoverage.Block5.step44
  | 45 => exact W51.CenterCoverage.Block5.step45
  | 46 => exact W51.CenterCoverage.Block5.step46
  | 47 => exact W51.CenterCoverage.Block5.step47
  | 48 => exact W51.CenterCoverage.Block6.step48
  | 49 => exact W51.CenterCoverage.Block6.step49
  | 50 => exact W51.CenterCoverage.Block6.step50
  | 51 => exact W51.CenterCoverage.Block6.step51
  | 52 => exact W51.CenterCoverage.Block6.step52
  | 53 => exact W51.CenterCoverage.Block6.step53
  | 54 => exact W51.CenterCoverage.Block6.step54
  | 55 => exact W51.CenterCoverage.Block6.step55
  | 56 => exact W51.CenterCoverage.Block7.step56
  | 57 => exact W51.CenterCoverage.Block7.step57
  | 58 => exact W51.CenterCoverage.Block7.step58
  | 59 => exact W51.CenterCoverage.Block7.step59
  | 60 => exact W51.CenterCoverage.Block7.step60
  | 61 => exact W51.CenterCoverage.Block7.step61
  | 62 => exact W51.CenterCoverage.Block7.step62
  | 63 => exact W51.CenterCoverage.Block7.step63
  | 64 => exact W51.CenterCoverage.Block8.step64
  | 65 => exact W51.CenterCoverage.Block8.step65
  | 66 => exact W51.CenterCoverage.Block8.step66
  | 67 => exact W51.CenterCoverage.Block8.step67
  | 68 => exact W51.CenterCoverage.Block8.step68
  | 69 => exact W51.CenterCoverage.Block8.step69
  | 70 => exact W51.CenterCoverage.Block8.step70
  | 71 => exact W51.CenterCoverage.Block8.step71
  | 72 => exact W51.CenterCoverage.Block9.step72
  | 73 => exact W51.CenterCoverage.Block9.step73
  | 74 => exact W51.CenterCoverage.Block9.step74
  | 75 => exact W51.CenterCoverage.Block9.step75
  | 76 => exact W51.CenterCoverage.Block9.step76
  | 77 => exact W51.CenterCoverage.Block9.step77
  | 78 => exact W51.CenterCoverage.Block9.step78
  | 79 => exact W51.CenterCoverage.Block9.step79
  | 80 => exact W51.CenterCoverage.Block10.step80
  | 81 => exact W51.CenterCoverage.Block10.step81
  | 82 => exact W51.CenterCoverage.Block10.step82
  | 83 => exact W51.CenterCoverage.Block10.step83
  | 84 => exact W51.CenterCoverage.Block10.step84
  | 85 => exact W51.CenterCoverage.Block10.step85
  | 86 => exact W51.CenterCoverage.Block10.step86
  | 87 => exact W51.CenterCoverage.Block10.step87
  | 88 => exact W51.CenterCoverage.Block11.step88
  | 89 => exact W51.CenterCoverage.Block11.step89
  | 90 => exact W51.CenterCoverage.Block11.step90
  | 91 => exact W51.CenterCoverage.Block11.step91
  | 92 => exact W51.CenterCoverage.Block11.step92
  | 93 => exact W51.CenterCoverage.Block11.step93
  | 94 => exact W51.CenterCoverage.Block11.step94
  | 95 => exact W51.CenterCoverage.Block11.step95
  | 96 => exact W51.CenterCoverage.Block12.step96
  | 97 => exact W51.CenterCoverage.Block12.step97
  | 98 => exact W51.CenterCoverage.Block12.step98
  | 99 => exact W51.CenterCoverage.Block12.step99
  | 100 => exact W51.CenterCoverage.Block12.step100
  | 101 => exact W51.CenterCoverage.Block12.step101
  | 102 => exact W51.CenterCoverage.Block12.step102
  | 103 => exact W51.CenterCoverage.Block12.step103
  | 104 => exact W51.CenterCoverage.Block13.step104
  | 105 => exact W51.CenterCoverage.Block13.step105
  | 106 => exact W51.CenterCoverage.Block13.step106
  | 107 => exact W51.CenterCoverage.Block13.step107
  | 108 => exact W51.CenterCoverage.Block13.step108
  | 109 => exact W51.CenterCoverage.Block13.step109
  | 110 => exact W51.CenterCoverage.Block13.step110
  | 111 => exact W51.CenterCoverage.Block13.step111
  | 112 => exact W51.CenterCoverage.Block14.step112
  | 113 => exact W51.CenterCoverage.Block14.step113
  | 114 => exact W51.CenterCoverage.Block14.step114
  | 115 => exact W51.CenterCoverage.Block14.step115
  | 116 => exact W51.CenterCoverage.Block14.step116
  | 117 => exact W51.CenterCoverage.Block14.step117
  | 118 => exact W51.CenterCoverage.Block14.step118
  | 119 => exact W51.CenterCoverage.Block14.step119
  | 120 => exact W51.CenterCoverage.Block15.step120
  | 121 => exact W51.CenterCoverage.Block15.step121
  | 122 => exact W51.CenterCoverage.Block15.step122
  | 123 => exact W51.CenterCoverage.Block15.step123
  | 124 => exact W51.CenterCoverage.Block15.step124
  | j+125 => omega

theorem checked (i : Nat) (hi : i≤125) : run (age i) 0 initial=checkpoint i :=
  reaches i (fun j hj => steps j (by omega))

#print axioms checked
end W51.CenterCoverage.Arithmetic
