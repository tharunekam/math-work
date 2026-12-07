import Init.Omega

namespace TightFifteenIncidence

theorem tight_pair_weight (dy p h cut : Int) (hfull : cut = 104 + dy)
    (hkeep : cut - (2*p-h) = 90) : 2*p-h = 14+dy := by omega

theorem capped_three_deletion (dy t w e : Int)
    (inc : e = 524-104-104-(104+dy)+14+(14+dy)+(14+dy)-w)
    (cap : e ≤ 256) (hole : w = -1) (pos : 0 ≤ dy) :
    e=255+dy ∧ (dy=0 ∨ dy=1) := by omega

theorem tight_hole_pairs (x : Int) (pos : 1 ≤ x)
    (balanced : 4-x=2 ∨ 4-x=4) : x=2 := by omega

theorem root_score_192 (e h : Int) (score : 2*e-h=192)
    (tilt : e-2*h≤90) (hn : 0≤h) (hh : h≤8) :
    (e=98 ∧ h=4) ∨ (e=99 ∧ h=6) ∨ (e=100 ∧ h=8) := by omega

theorem root_edge_degree (e h p hv : Int) (score : 2*e-h=192)
    (count : p+e=132) (hole : hv+h=8)
    (regular : p=33) : hv=2 := by omega

theorem high_parent_lower (hi total : Int) (hscore : 255 ≤ hi)
    (s : total = 9*hi) : ¬ total ≤ 12*191 := by omega

theorem last_ten_root_count (n140 : Int) (bound : 8*192 ≤ 11*139+n140) :
    7≤n140 := by omega

theorem tied_100_parent (n140 : Int) (total : 7≤n140)
    (inc : 4*n140 ≤ 3*8) : False := by omega

end TightFifteenIncidence
