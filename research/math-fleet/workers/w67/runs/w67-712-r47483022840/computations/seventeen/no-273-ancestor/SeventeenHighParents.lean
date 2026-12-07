import Init

namespace SeventeenHighParents

theorem two_vertex_hole_budget (x y both : Nat) (limit : x+y+both≤3) : x≤1 ∨ y≤1 := by omega

theorem two_vertex_four_holes (x y both : Nat) (limit : x+y+both≤4) : x≤2 ∨ y≤2 := by omega

theorem fifteen_row_deficit (n0 n1 n2 n3 n4 n5 n6 h : Int)
    (size : n0+n1+n2+n3+n4+n5+n6=15)
    (forks : n2+3*n3+6*n4+10*n5+15*n6=182-h) :
    10*(n0+n1)+9*n2+7*n3+4*n4=5*n6+h-32 := by omega

theorem degree_three_at_twenty_nine (n01 n2 n3 n4 n6 : Nat)
    (high : n6≤2) (eq : 10*n01+9*n2+7*n3+4*n4+3=5*n6) :
    n6=2 ∧ n3=1 ∧ n01=0 ∧ n2=0 ∧ n4=0 := by omega

theorem two_fours_at_thirty (n01 n2 n3 n4 n6 : Nat)
    (high : n6≤2) (eq : 10*n01+9*n2+7*n3+4*n4+2=5*n6) :
    n6=2 ∧ n4=2 ∧ n01=0 ∧ n2=0 ∧ n3=0 := by omega

theorem blank_budget (bx by_ both : Nat)
    (x : bx≤2) (y : by_≤2) (t : both≤1) : bx+by_+both≤5 := by omega

theorem at_thirty_one (p h t b : Int)
    (degree : 70≤p) (cap : p≤75) (holes : 0≤h ∧ h≤2)
    (low : 0≤t ∧ t≤2) (identity : p+h=55+5*b+t) : 3≤b ∧ b≤4 := by omega

theorem isolated_three (p t : Int) (h : p=55+5*3+t)
    (lo : 0≤t) (hi : t≤2) : 70≤p ∧ p≤72 := by omega

theorem single_hole_four (p t : Int) (h : p+1=55+5*4+t)
    (lo : 0≤t) (cap : p≤75) : 74≤p ∧ p≤75 := by omega

end SeventeenHighParents
