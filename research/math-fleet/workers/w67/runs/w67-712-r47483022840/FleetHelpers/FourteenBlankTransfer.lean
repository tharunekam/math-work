import Init

namespace FourteenBlankTransfer

theorem upper_fourteen (e h : Int) (rank : e ≤ 218) (signed : e-h ≤ 203)
    (dense : e=218 → h≥18) : 2*e-h ≤ 420 := by omega

theorem tight_fourteen (e h : Int) (rank : e ≤ 218) (signed : e-h ≤ 203)
    (dense : e=218 → h≥18) (tight : 2*e-h=420) : e=217 ∧ h=14 := by omega

theorem fourteen_balances (p h : Int) (ordinary : p≥46) (signed : p-h≥43)
    (tight : p-46+(p-h-43)=1) :
    (p=46 ∧ h=2) ∨ (p=47 ∧ h=4) := by omega

theorem at_least_nine_high (k : Int) (count : 12*272 ≤ 218*k+217*(15-k)) : 9≤k := by omega

theorem bound_272 (k g : Int) (n : 9≤k) (count : 12*g ≤ 418*k+420*(15-k)) :
    g≤523 := by omega

theorem upper_fifteen (e h : Int) (ordinary : e≤275) (signed : e-h≤253)
    (one : e=271 → h≠18) (two : e=272 → 2*e-h≤523)
    (three : e=273 → h≥27) (four : e=274 → h≥30) (five : e=275 → h≥30) :
    2*e-h≤523 := by omega

theorem transfer_sixteen (g : Int) (h : 13*g≤16*523) : g≤643 := by omega
theorem transfer_seventeen (g : Int) (h : 14*g≤17*643) : g≤780 := by omega

end FourteenBlankTransfer
