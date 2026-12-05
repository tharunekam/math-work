import W51MixedChecks51

namespace W51.MixedBurstGate
open W51.Word13
private theorem row0 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 0 (nextPhase 0 q) x.val z := by
  have stop : atEnd 0=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p0 x z

private theorem row1 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 1 (nextPhase 1 q) x.val z := by
  have stop : atEnd 1=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p1 x z

private theorem row2 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 2 (nextPhase 2 q) x.val z := by
  have stop : atEnd 2=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p2 x z

private theorem row3 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 3 (nextPhase 3 q) x.val z := by
  have stop : atEnd 3=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p3 x z

private theorem row4 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 4 (nextPhase 4 q) x.val z := by
  have stop : atEnd 4=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p4 x z

private theorem row5 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 5 (nextPhase 5 q) x.val z := by
  have stop : atEnd 5=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p5 x z

private theorem row6 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 6 (nextPhase 6 q) x.val z := by
  have stop : atEnd 6=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p6 x z

private theorem row7 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 7 (nextPhase 7 q) x.val z := by
  have stop : atEnd 7=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p7 x z

private theorem row8 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 8 (nextPhase 8 q) x.val z := by
  have stop : atEnd 8=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p8 x z

private theorem row9 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 9 (nextPhase 9 q) x.val z := by
  have stop : atEnd 9=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p9 x z

private theorem row10 (q : Nat) (hq : q<10) (x : Fin 256) (z : Bool) : Good 10 (nextPhase 10 q) x.val z := by
  by_cases c0 : q=0
  · subst q
    exact p10c0 x z
  by_cases c1 : q=1
  · subst q
    exact p10c1 x z
  by_cases c2 : q=2
  · subst q
    exact p10c2 x z
  by_cases c3 : q=3
  · subst q
    exact p10c3 x z
  by_cases c4 : q=4
  · subst q
    exact p10c4 x z
  by_cases c5 : q=5
  · subst q
    exact p10c5 x z
  by_cases c6 : q=6
  · subst q
    exact p10c6 x z
  by_cases c7 : q=7
  · subst q
    exact p10c7 x z
  by_cases c8 : q=8
  · subst q
    exact p10c8 x z
  obtain rfl : q=9 := by omega
  exact p10c9 x z

private theorem row11 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 11 (nextPhase 11 q) x.val z := by
  have stop : atEnd 11=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p11 x z

private theorem row12 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 12 (nextPhase 12 q) x.val z := by
  have stop : atEnd 12=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p12 x z

private theorem row13 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 13 (nextPhase 13 q) x.val z := by
  have stop : atEnd 13=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p13 x z

private theorem row14 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 14 (nextPhase 14 q) x.val z := by
  have stop : atEnd 14=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p14 x z

private theorem row15 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 15 (nextPhase 15 q) x.val z := by
  have stop : atEnd 15=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p15 x z

private theorem row16 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 16 (nextPhase 16 q) x.val z := by
  have stop : atEnd 16=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p16 x z

private theorem row17 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 17 (nextPhase 17 q) x.val z := by
  have stop : atEnd 17=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p17 x z

private theorem row18 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 18 (nextPhase 18 q) x.val z := by
  have stop : atEnd 18=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p18 x z

private theorem row19 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 19 (nextPhase 19 q) x.val z := by
  have stop : atEnd 19=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p19 x z

private theorem row20 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 20 (nextPhase 20 q) x.val z := by
  have stop : atEnd 20=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p20 x z

private theorem row21 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 21 (nextPhase 21 q) x.val z := by
  have stop : atEnd 21=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p21 x z

private theorem row22 (q : Nat) (hq : q<10) (x : Fin 256) (z : Bool) : Good 22 (nextPhase 22 q) x.val z := by
  by_cases c0 : q=0
  · subst q
    exact p22c0 x z
  by_cases c1 : q=1
  · subst q
    exact p22c1 x z
  by_cases c2 : q=2
  · subst q
    exact p22c2 x z
  by_cases c3 : q=3
  · subst q
    exact p22c3 x z
  by_cases c4 : q=4
  · subst q
    exact p22c4 x z
  by_cases c5 : q=5
  · subst q
    exact p22c5 x z
  by_cases c6 : q=6
  · subst q
    exact p22c6 x z
  by_cases c7 : q=7
  · subst q
    exact p22c7 x z
  by_cases c8 : q=8
  · subst q
    exact p22c8 x z
  obtain rfl : q=9 := by omega
  exact p22c9 x z

private theorem row23 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 23 (nextPhase 23 q) x.val z := by
  have stop : atEnd 23=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p23 x z

private theorem row24 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 24 (nextPhase 24 q) x.val z := by
  have stop : atEnd 24=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p24 x z

private theorem row25 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 25 (nextPhase 25 q) x.val z := by
  have stop : atEnd 25=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p25 x z

private theorem row26 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 26 (nextPhase 26 q) x.val z := by
  have stop : atEnd 26=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p26 x z

private theorem row27 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 27 (nextPhase 27 q) x.val z := by
  have stop : atEnd 27=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p27 x z

private theorem row28 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 28 (nextPhase 28 q) x.val z := by
  have stop : atEnd 28=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p28 x z

private theorem row29 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 29 (nextPhase 29 q) x.val z := by
  have stop : atEnd 29=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p29 x z

private theorem row30 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 30 (nextPhase 30 q) x.val z := by
  have stop : atEnd 30=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p30 x z

private theorem row31 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 31 (nextPhase 31 q) x.val z := by
  have stop : atEnd 31=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p31 x z

private theorem row32 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 32 (nextPhase 32 q) x.val z := by
  have stop : atEnd 32=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p32 x z

private theorem row33 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 33 (nextPhase 33 q) x.val z := by
  have stop : atEnd 33=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p33 x z

private theorem row34 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 34 (nextPhase 34 q) x.val z := by
  have stop : atEnd 34=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p34 x z

private theorem row35 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 35 (nextPhase 35 q) x.val z := by
  have stop : atEnd 35=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p35 x z

private theorem row36 (q : Nat) (hq : q<10) (x : Fin 256) (z : Bool) : Good 36 (nextPhase 36 q) x.val z := by
  by_cases c0 : q=0
  · subst q
    exact p36c0 x z
  by_cases c1 : q=1
  · subst q
    exact p36c1 x z
  by_cases c2 : q=2
  · subst q
    exact p36c2 x z
  by_cases c3 : q=3
  · subst q
    exact p36c3 x z
  by_cases c4 : q=4
  · subst q
    exact p36c4 x z
  by_cases c5 : q=5
  · subst q
    exact p36c5 x z
  by_cases c6 : q=6
  · subst q
    exact p36c6 x z
  by_cases c7 : q=7
  · subst q
    exact p36c7 x z
  by_cases c8 : q=8
  · subst q
    exact p36c8 x z
  obtain rfl : q=9 := by omega
  exact p36c9 x z

private theorem row37 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 37 (nextPhase 37 q) x.val z := by
  have stop : atEnd 37=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p37 x z

private theorem row38 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 38 (nextPhase 38 q) x.val z := by
  have stop : atEnd 38=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p38 x z

private theorem row39 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 39 (nextPhase 39 q) x.val z := by
  have stop : atEnd 39=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p39 x z

private theorem row40 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 40 (nextPhase 40 q) x.val z := by
  have stop : atEnd 40=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p40 x z

private theorem row41 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 41 (nextPhase 41 q) x.val z := by
  have stop : atEnd 41=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p41 x z

private theorem row42 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 42 (nextPhase 42 q) x.val z := by
  have stop : atEnd 42=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p42 x z

private theorem row43 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 43 (nextPhase 43 q) x.val z := by
  have stop : atEnd 43=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p43 x z

private theorem row44 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 44 (nextPhase 44 q) x.val z := by
  have stop : atEnd 44=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p44 x z

private theorem row45 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 45 (nextPhase 45 q) x.val z := by
  have stop : atEnd 45=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p45 x z

private theorem row46 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 46 (nextPhase 46 q) x.val z := by
  have stop : atEnd 46=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p46 x z

private theorem row47 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 47 (nextPhase 47 q) x.val z := by
  have stop : atEnd 47=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p47 x z

private theorem row48 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 48 (nextPhase 48 q) x.val z := by
  have stop : atEnd 48=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p48 x z

private theorem row49 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 49 (nextPhase 49 q) x.val z := by
  have stop : atEnd 49=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p49 x z

private theorem row50 (q : Nat) (hq : q<10) (x : Fin 256) (z : Bool) : Good 50 (nextPhase 50 q) x.val z := by
  by_cases c0 : q=0
  · subst q
    exact p50c0 x z
  by_cases c1 : q=1
  · subst q
    exact p50c1 x z
  by_cases c2 : q=2
  · subst q
    exact p50c2 x z
  by_cases c3 : q=3
  · subst q
    exact p50c3 x z
  by_cases c4 : q=4
  · subst q
    exact p50c4 x z
  by_cases c5 : q=5
  · subst q
    exact p50c5 x z
  by_cases c6 : q=6
  · subst q
    exact p50c6 x z
  by_cases c7 : q=7
  · subst q
    exact p50c7 x z
  by_cases c8 : q=8
  · subst q
    exact p50c8 x z
  obtain rfl : q=9 := by omega
  exact p50c9 x z

private theorem row51 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 51 (nextPhase 51 q) x.val z := by
  have stop : atEnd 51=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p51 x z

private theorem row52 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 52 (nextPhase 52 q) x.val z := by
  have stop : atEnd 52=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p52 x z

private theorem row53 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 53 (nextPhase 53 q) x.val z := by
  have stop : atEnd 53=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p53 x z

private theorem row54 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 54 (nextPhase 54 q) x.val z := by
  have stop : atEnd 54=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p54 x z

private theorem row55 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 55 (nextPhase 55 q) x.val z := by
  have stop : atEnd 55=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p55 x z

private theorem row56 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 56 (nextPhase 56 q) x.val z := by
  have stop : atEnd 56=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p56 x z

private theorem row57 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 57 (nextPhase 57 q) x.val z := by
  have stop : atEnd 57=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p57 x z

private theorem row58 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 58 (nextPhase 58 q) x.val z := by
  have stop : atEnd 58=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p58 x z

private theorem row59 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 59 (nextPhase 59 q) x.val z := by
  have stop : atEnd 59=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p59 x z

private theorem row60 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 60 (nextPhase 60 q) x.val z := by
  have stop : atEnd 60=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p60 x z

private theorem row61 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 61 (nextPhase 61 q) x.val z := by
  have stop : atEnd 61=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p61 x z

private theorem row62 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 62 (nextPhase 62 q) x.val z := by
  have stop : atEnd 62=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p62 x z

private theorem row63 (q : Nat) (hq : q<10) (x : Fin 256) (z : Bool) : Good 63 (nextPhase 63 q) x.val z := by
  by_cases c0 : q=0
  · subst q
    exact p63c0 x z
  by_cases c1 : q=1
  · subst q
    exact p63c1 x z
  by_cases c2 : q=2
  · subst q
    exact p63c2 x z
  by_cases c3 : q=3
  · subst q
    exact p63c3 x z
  by_cases c4 : q=4
  · subst q
    exact p63c4 x z
  by_cases c5 : q=5
  · subst q
    exact p63c5 x z
  by_cases c6 : q=6
  · subst q
    exact p63c6 x z
  by_cases c7 : q=7
  · subst q
    exact p63c7 x z
  by_cases c8 : q=8
  · subst q
    exact p63c8 x z
  obtain rfl : q=9 := by omega
  exact p63c9 x z

private theorem row64 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 64 (nextPhase 64 q) x.val z := by
  have stop : atEnd 64=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p64 x z

private theorem row65 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 65 (nextPhase 65 q) x.val z := by
  have stop : atEnd 65=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p65 x z

private theorem row66 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 66 (nextPhase 66 q) x.val z := by
  have stop : atEnd 66=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p66 x z

private theorem row67 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 67 (nextPhase 67 q) x.val z := by
  have stop : atEnd 67=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p67 x z

private theorem row68 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 68 (nextPhase 68 q) x.val z := by
  have stop : atEnd 68=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p68 x z

private theorem row69 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 69 (nextPhase 69 q) x.val z := by
  have stop : atEnd 69=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p69 x z

private theorem row70 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 70 (nextPhase 70 q) x.val z := by
  have stop : atEnd 70=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p70 x z

private theorem row71 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 71 (nextPhase 71 q) x.val z := by
  have stop : atEnd 71=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p71 x z

private theorem row72 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 72 (nextPhase 72 q) x.val z := by
  have stop : atEnd 72=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p72 x z

private theorem row73 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 73 (nextPhase 73 q) x.val z := by
  have stop : atEnd 73=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p73 x z

private theorem row74 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 74 (nextPhase 74 q) x.val z := by
  have stop : atEnd 74=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p74 x z

private theorem row75 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 75 (nextPhase 75 q) x.val z := by
  have stop : atEnd 75=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p75 x z

private theorem row76 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 76 (nextPhase 76 q) x.val z := by
  have stop : atEnd 76=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p76 x z

private theorem row77 (q : Nat) (hq : q<10) (x : Fin 256) (z : Bool) : Good 77 (nextPhase 77 q) x.val z := by
  by_cases c0 : q=0
  · subst q
    exact p77c0 x z
  by_cases c1 : q=1
  · subst q
    exact p77c1 x z
  by_cases c2 : q=2
  · subst q
    exact p77c2 x z
  by_cases c3 : q=3
  · subst q
    exact p77c3 x z
  by_cases c4 : q=4
  · subst q
    exact p77c4 x z
  by_cases c5 : q=5
  · subst q
    exact p77c5 x z
  by_cases c6 : q=6
  · subst q
    exact p77c6 x z
  by_cases c7 : q=7
  · subst q
    exact p77c7 x z
  by_cases c8 : q=8
  · subst q
    exact p77c8 x z
  obtain rfl : q=9 := by omega
  exact p77c9 x z

private theorem row78 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 78 (nextPhase 78 q) x.val z := by
  have stop : atEnd 78=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p78 x z

private theorem row79 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 79 (nextPhase 79 q) x.val z := by
  have stop : atEnd 79=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p79 x z

private theorem row80 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 80 (nextPhase 80 q) x.val z := by
  have stop : atEnd 80=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p80 x z

private theorem row81 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 81 (nextPhase 81 q) x.val z := by
  have stop : atEnd 81=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p81 x z

private theorem row82 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 82 (nextPhase 82 q) x.val z := by
  have stop : atEnd 82=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p82 x z

private theorem row83 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 83 (nextPhase 83 q) x.val z := by
  have stop : atEnd 83=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p83 x z

private theorem row84 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 84 (nextPhase 84 q) x.val z := by
  have stop : atEnd 84=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p84 x z

private theorem row85 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 85 (nextPhase 85 q) x.val z := by
  have stop : atEnd 85=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p85 x z

private theorem row86 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 86 (nextPhase 86 q) x.val z := by
  have stop : atEnd 86=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p86 x z

private theorem row87 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 87 (nextPhase 87 q) x.val z := by
  have stop : atEnd 87=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p87 x z

private theorem row88 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 88 (nextPhase 88 q) x.val z := by
  have stop : atEnd 88=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p88 x z

private theorem row89 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 89 (nextPhase 89 q) x.val z := by
  have stop : atEnd 89=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p89 x z

private theorem row90 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 90 (nextPhase 90 q) x.val z := by
  have stop : atEnd 90=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p90 x z

private theorem row91 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 91 (nextPhase 91 q) x.val z := by
  have stop : atEnd 91=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p91 x z

private theorem row92 (q : Nat) (hq : q<10) (x : Fin 256) (z : Bool) : Good 92 (nextPhase 92 q) x.val z := by
  by_cases c0 : q=0
  · subst q
    exact p92c0 x z
  by_cases c1 : q=1
  · subst q
    exact p92c1 x z
  by_cases c2 : q=2
  · subst q
    exact p92c2 x z
  by_cases c3 : q=3
  · subst q
    exact p92c3 x z
  by_cases c4 : q=4
  · subst q
    exact p92c4 x z
  by_cases c5 : q=5
  · subst q
    exact p92c5 x z
  by_cases c6 : q=6
  · subst q
    exact p92c6 x z
  by_cases c7 : q=7
  · subst q
    exact p92c7 x z
  by_cases c8 : q=8
  · subst q
    exact p92c8 x z
  obtain rfl : q=9 := by omega
  exact p92c9 x z

private theorem row93 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 93 (nextPhase 93 q) x.val z := by
  have stop : atEnd 93=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p93 x z

private theorem row94 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 94 (nextPhase 94 q) x.val z := by
  have stop : atEnd 94=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p94 x z

private theorem row95 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 95 (nextPhase 95 q) x.val z := by
  have stop : atEnd 95=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p95 x z

private theorem row96 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 96 (nextPhase 96 q) x.val z := by
  have stop : atEnd 96=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p96 x z

private theorem row97 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 97 (nextPhase 97 q) x.val z := by
  have stop : atEnd 97=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p97 x z

private theorem row98 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 98 (nextPhase 98 q) x.val z := by
  have stop : atEnd 98=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p98 x z

private theorem row99 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 99 (nextPhase 99 q) x.val z := by
  have stop : atEnd 99=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p99 x z

private theorem row100 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 100 (nextPhase 100 q) x.val z := by
  have stop : atEnd 100=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p100 x z

private theorem row101 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 101 (nextPhase 101 q) x.val z := by
  have stop : atEnd 101=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p101 x z

private theorem row102 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 102 (nextPhase 102 q) x.val z := by
  have stop : atEnd 102=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p102 x z

private theorem row103 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 103 (nextPhase 103 q) x.val z := by
  have stop : atEnd 103=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p103 x z

private theorem row104 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 104 (nextPhase 104 q) x.val z := by
  have stop : atEnd 104=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p104 x z

private theorem row105 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 105 (nextPhase 105 q) x.val z := by
  have stop : atEnd 105=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p105 x z

private theorem row106 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 106 (nextPhase 106 q) x.val z := by
  have stop : atEnd 106=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p106 x z

private theorem row107 (q : Nat) (hq : q<10) (x : Fin 256) (z : Bool) : Good 107 (nextPhase 107 q) x.val z := by
  by_cases c0 : q=0
  · subst q
    exact p107c0 x z
  by_cases c1 : q=1
  · subst q
    exact p107c1 x z
  by_cases c2 : q=2
  · subst q
    exact p107c2 x z
  by_cases c3 : q=3
  · subst q
    exact p107c3 x z
  by_cases c4 : q=4
  · subst q
    exact p107c4 x z
  by_cases c5 : q=5
  · subst q
    exact p107c5 x z
  by_cases c6 : q=6
  · subst q
    exact p107c6 x z
  by_cases c7 : q=7
  · subst q
    exact p107c7 x z
  by_cases c8 : q=8
  · subst q
    exact p107c8 x z
  obtain rfl : q=9 := by omega
  exact p107c9 x z

private theorem row108 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 108 (nextPhase 108 q) x.val z := by
  have stop : atEnd 108=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p108 x z

private theorem row109 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 109 (nextPhase 109 q) x.val z := by
  have stop : atEnd 109=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p109 x z

private theorem row110 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 110 (nextPhase 110 q) x.val z := by
  have stop : atEnd 110=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p110 x z

private theorem row111 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 111 (nextPhase 111 q) x.val z := by
  have stop : atEnd 111=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p111 x z

private theorem row112 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 112 (nextPhase 112 q) x.val z := by
  have stop : atEnd 112=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p112 x z

private theorem row113 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 113 (nextPhase 113 q) x.val z := by
  have stop : atEnd 113=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p113 x z

private theorem row114 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 114 (nextPhase 114 q) x.val z := by
  have stop : atEnd 114=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p114 x z

private theorem row115 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 115 (nextPhase 115 q) x.val z := by
  have stop : atEnd 115=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p115 x z

private theorem row116 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 116 (nextPhase 116 q) x.val z := by
  have stop : atEnd 116=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p116 x z

private theorem row117 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 117 (nextPhase 117 q) x.val z := by
  have stop : atEnd 117=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p117 x z

private theorem row118 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 118 (nextPhase 118 q) x.val z := by
  have stop : atEnd 118=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p118 x z

private theorem row119 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 119 (nextPhase 119 q) x.val z := by
  have stop : atEnd 119=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p119 x z

private theorem row120 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 120 (nextPhase 120 q) x.val z := by
  have stop : atEnd 120=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p120 x z

private theorem row121 (q : Nat) (_hq : q<10) (x : Fin 256) (z : Bool) : Good 121 (nextPhase 121 q) x.val z := by
  have stop : atEnd 121=false := by decide
  simp only [nextPhase,stop,Bool.false_eq_true,if_false]
  exact p121 x z

private theorem row122 (q : Nat) (hq : q<10) (x : Fin 256) (z : Bool) : Good 122 (nextPhase 122 q) x.val z := by
  by_cases c0 : q=0
  · subst q
    exact p122c0 x z
  by_cases c1 : q=1
  · subst q
    exact p122c1 x z
  by_cases c2 : q=2
  · subst q
    exact p122c2 x z
  by_cases c3 : q=3
  · subst q
    exact p122c3 x z
  by_cases c4 : q=4
  · subst q
    exact p122c4 x z
  by_cases c5 : q=5
  · subst q
    exact p122c5 x z
  by_cases c6 : q=6
  · subst q
    exact p122c6 x z
  by_cases c7 : q=7
  · subst q
    exact p122c7 x z
  by_cases c8 : q=8
  · subst q
    exact p122c8 x z
  obtain rfl : q=9 := by omega
  exact p122c9 x z

set_option maxRecDepth 16000 in
theorem checked (i : Nat) (hi : i<123) (q : Nat) (hq : q<10) (x : Fin 256) (z : Bool) : Good i (nextPhase i q) x.val z := by
  match i with
  | 0 => exact row0 q hq x z
  | 1 => exact row1 q hq x z
  | 2 => exact row2 q hq x z
  | 3 => exact row3 q hq x z
  | 4 => exact row4 q hq x z
  | 5 => exact row5 q hq x z
  | 6 => exact row6 q hq x z
  | 7 => exact row7 q hq x z
  | 8 => exact row8 q hq x z
  | 9 => exact row9 q hq x z
  | 10 => exact row10 q hq x z
  | 11 => exact row11 q hq x z
  | 12 => exact row12 q hq x z
  | 13 => exact row13 q hq x z
  | 14 => exact row14 q hq x z
  | 15 => exact row15 q hq x z
  | 16 => exact row16 q hq x z
  | 17 => exact row17 q hq x z
  | 18 => exact row18 q hq x z
  | 19 => exact row19 q hq x z
  | 20 => exact row20 q hq x z
  | 21 => exact row21 q hq x z
  | 22 => exact row22 q hq x z
  | 23 => exact row23 q hq x z
  | 24 => exact row24 q hq x z
  | 25 => exact row25 q hq x z
  | 26 => exact row26 q hq x z
  | 27 => exact row27 q hq x z
  | 28 => exact row28 q hq x z
  | 29 => exact row29 q hq x z
  | 30 => exact row30 q hq x z
  | 31 => exact row31 q hq x z
  | 32 => exact row32 q hq x z
  | 33 => exact row33 q hq x z
  | 34 => exact row34 q hq x z
  | 35 => exact row35 q hq x z
  | 36 => exact row36 q hq x z
  | 37 => exact row37 q hq x z
  | 38 => exact row38 q hq x z
  | 39 => exact row39 q hq x z
  | 40 => exact row40 q hq x z
  | 41 => exact row41 q hq x z
  | 42 => exact row42 q hq x z
  | 43 => exact row43 q hq x z
  | 44 => exact row44 q hq x z
  | 45 => exact row45 q hq x z
  | 46 => exact row46 q hq x z
  | 47 => exact row47 q hq x z
  | 48 => exact row48 q hq x z
  | 49 => exact row49 q hq x z
  | 50 => exact row50 q hq x z
  | 51 => exact row51 q hq x z
  | 52 => exact row52 q hq x z
  | 53 => exact row53 q hq x z
  | 54 => exact row54 q hq x z
  | 55 => exact row55 q hq x z
  | 56 => exact row56 q hq x z
  | 57 => exact row57 q hq x z
  | 58 => exact row58 q hq x z
  | 59 => exact row59 q hq x z
  | 60 => exact row60 q hq x z
  | 61 => exact row61 q hq x z
  | 62 => exact row62 q hq x z
  | 63 => exact row63 q hq x z
  | 64 => exact row64 q hq x z
  | 65 => exact row65 q hq x z
  | 66 => exact row66 q hq x z
  | 67 => exact row67 q hq x z
  | 68 => exact row68 q hq x z
  | 69 => exact row69 q hq x z
  | 70 => exact row70 q hq x z
  | 71 => exact row71 q hq x z
  | 72 => exact row72 q hq x z
  | 73 => exact row73 q hq x z
  | 74 => exact row74 q hq x z
  | 75 => exact row75 q hq x z
  | 76 => exact row76 q hq x z
  | 77 => exact row77 q hq x z
  | 78 => exact row78 q hq x z
  | 79 => exact row79 q hq x z
  | 80 => exact row80 q hq x z
  | 81 => exact row81 q hq x z
  | 82 => exact row82 q hq x z
  | 83 => exact row83 q hq x z
  | 84 => exact row84 q hq x z
  | 85 => exact row85 q hq x z
  | 86 => exact row86 q hq x z
  | 87 => exact row87 q hq x z
  | 88 => exact row88 q hq x z
  | 89 => exact row89 q hq x z
  | 90 => exact row90 q hq x z
  | 91 => exact row91 q hq x z
  | 92 => exact row92 q hq x z
  | 93 => exact row93 q hq x z
  | 94 => exact row94 q hq x z
  | 95 => exact row95 q hq x z
  | 96 => exact row96 q hq x z
  | 97 => exact row97 q hq x z
  | 98 => exact row98 q hq x z
  | 99 => exact row99 q hq x z
  | 100 => exact row100 q hq x z
  | 101 => exact row101 q hq x z
  | 102 => exact row102 q hq x z
  | 103 => exact row103 q hq x z
  | 104 => exact row104 q hq x z
  | 105 => exact row105 q hq x z
  | 106 => exact row106 q hq x z
  | 107 => exact row107 q hq x z
  | 108 => exact row108 q hq x z
  | 109 => exact row109 q hq x z
  | 110 => exact row110 q hq x z
  | 111 => exact row111 q hq x z
  | 112 => exact row112 q hq x z
  | 113 => exact row113 q hq x z
  | 114 => exact row114 q hq x z
  | 115 => exact row115 q hq x z
  | 116 => exact row116 q hq x z
  | 117 => exact row117 q hq x z
  | 118 => exact row118 q hq x z
  | 119 => exact row119 q hq x z
  | 120 => exact row120 q hq x z
  | 121 => exact row121 q hq x z
  | 122 => exact row122 q hq x z
  | n+123 => omega

#print axioms checked
end W51.MixedBurstGate
