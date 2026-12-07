import NineCutPage00
import NineCutPage01
import NineCutPage02
import NineCutPage03
import NineCutPage04
import NineCutPage05
import NineCutPage06
import NineCutPage07

namespace Erdos132.NineCut
set_option maxRecDepth 8192

private theorem complete_pages (b : Fin 128) :
    ∀ j : Fin 64, fits (64*b.val+j.val) (witness (64*b.val+j.val)) = true := by
  rcases b with ⟨b,h⟩
  match b with
  | 0 => exact p0
  | 1 => exact p1
  | 2 => exact p2
  | 3 => exact p3
  | 4 => exact p4
  | 5 => exact p5
  | 6 => exact p6
  | 7 => exact p7
  | 8 => exact p8
  | 9 => exact p9
  | 10 => exact p10
  | 11 => exact p11
  | 12 => exact p12
  | 13 => exact p13
  | 14 => exact p14
  | 15 => exact p15
  | 16 => exact p16
  | 17 => exact p17
  | 18 => exact p18
  | 19 => exact p19
  | 20 => exact p20
  | 21 => exact p21
  | 22 => exact p22
  | 23 => exact p23
  | 24 => exact p24
  | 25 => exact p25
  | 26 => exact p26
  | 27 => exact p27
  | 28 => exact p28
  | 29 => exact p29
  | 30 => exact p30
  | 31 => exact p31
  | 32 => exact p32
  | 33 => exact p33
  | 34 => exact p34
  | 35 => exact p35
  | 36 => exact p36
  | 37 => exact p37
  | 38 => exact p38
  | 39 => exact p39
  | 40 => exact p40
  | 41 => exact p41
  | 42 => exact p42
  | 43 => exact p43
  | 44 => exact p44
  | 45 => exact p45
  | 46 => exact p46
  | 47 => exact p47
  | 48 => exact p48
  | 49 => exact p49
  | 50 => exact p50
  | 51 => exact p51
  | 52 => exact p52
  | 53 => exact p53
  | 54 => exact p54
  | 55 => exact p55
  | 56 => exact p56
  | 57 => exact p57
  | 58 => exact p58
  | 59 => exact p59
  | 60 => exact p60
  | 61 => exact p61
  | 62 => exact p62
  | 63 => exact p63
  | 64 => exact p64
  | 65 => exact p65
  | 66 => exact p66
  | 67 => exact p67
  | 68 => exact p68
  | 69 => exact p69
  | 70 => exact p70
  | 71 => exact p71
  | 72 => exact p72
  | 73 => exact p73
  | 74 => exact p74
  | 75 => exact p75
  | 76 => exact p76
  | 77 => exact p77
  | 78 => exact p78
  | 79 => exact p79
  | 80 => exact p80
  | 81 => exact p81
  | 82 => exact p82
  | 83 => exact p83
  | 84 => exact p84
  | 85 => exact p85
  | 86 => exact p86
  | 87 => exact p87
  | 88 => exact p88
  | 89 => exact p89
  | 90 => exact p90
  | 91 => exact p91
  | 92 => exact p92
  | 93 => exact p93
  | 94 => exact p94
  | 95 => exact p95
  | 96 => exact p96
  | 97 => exact p97
  | 98 => exact p98
  | 99 => exact p99
  | 100 => exact p100
  | 101 => exact p101
  | 102 => exact p102
  | 103 => exact p103
  | 104 => exact p104
  | 105 => exact p105
  | 106 => exact p106
  | 107 => exact p107
  | 108 => exact p108
  | 109 => exact p109
  | 110 => exact p110
  | 111 => exact p111
  | 112 => exact p112
  | 113 => exact p113
  | 114 => exact p114
  | 115 => exact p115
  | 116 => exact p116
  | 117 => exact p117
  | 118 => exact p118
  | 119 => exact p119
  | 120 => exact p120
  | 121 => exact p121
  | 122 => exact p122
  | 123 => exact p123
  | 124 => exact p124
  | 125 => exact p125
  | 126 => exact p126
  | 127 => exact p127
  | a+128 => omega

theorem exhaustive (q : Fin 8192) : fits q.val (witness q.val) = true := by
  let b : Fin 128 := ⟨q.val/64, by omega⟩
  let j : Fin 64 := ⟨q.val%64, by omega⟩
  have e : 64*b.val+j.val=q.val := by dsimp [b,j]; omega
  simpa only [e] using complete_pages b j

theorem chart_injective (q : Nat) : ∀ i j : Fin 9, vertex (witness q) i.val = vertex (witness q) j.val → i = j := by
  have h := every_permutation (recipeIndex q)
  exact of_decide_eq_true h

end Erdos132.NineCut
#print axioms Erdos132.NineCut.exhaustive
#print axioms Erdos132.NineCut.chart_injective
