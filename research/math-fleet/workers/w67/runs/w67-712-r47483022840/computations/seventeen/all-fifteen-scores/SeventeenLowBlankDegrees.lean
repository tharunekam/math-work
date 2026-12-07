import Init

namespace SeventeenLowBlankDegrees

theorem required_removed_blanks (bi bj hi hj : Int) (mi : 2≤bi) (mj : 2≤bj)
    (it : bi=2 → hi≤1) (jt : bj=2 → hj≤1)
    (ir : bi=3 → hi≤5) (jr : bj=3 → hj≤5) (cover : 7≤hi+hj) :
    6≤bi+bj := by omega

theorem inherited_arc_floor (b c a t : Int) (cover : 6≤b+c) (arc : 0≤t)
    (formula : a=68+b+c+t) : 74≤a := by omega

theorem bad_deletion (num lost : Nat) (maxBlank : num≤31) (bad : 30<num-lost) :
    num=31 ∧ lost=0 := by omega

theorem bad_retains_holes (h loss : Int) (small : loss≤1) : h-1≤h-loss := by omega

theorem bad_271 (e h : Int) (edges : e≤218) (holes : 17≤h) : 2*e-h≤419 := by omega

theorem pair_of_deletions (g16 g17 : Int) (d16 : 13*g16≤16*523)
    (d17 : 14*g17≤17*g16) : g16≤643 ∧ g17≤780 := by omega

theorem tight_sixteens (k : Int) (upper : 14*780≤k*643+(17-k)*642) :
    6≤k := by omega

theorem tight_fifteens (k : Int) (upper : 13*643≤k*523+(16-k)*522) :
    7≤k := by omega

end SeventeenLowBlankDegrees
