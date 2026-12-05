import Compact32Part000
import Compact32Part001
import Compact32Part002
import Compact32Part003
import Compact32Part004
import Compact32Part005
import Compact32Part006
import Compact32Part007
import Compact32Part008
import Compact32Part009
import Compact32Part010
import Compact32Part011

namespace FourTermInterval.AffineCover.Compact32

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem joined : ConditionalBranch verifiedBank 32 18 [] [] :=
  (branch_split 5 (branch_split 2 (branch_split 21 (branch_split 13 (branch_split 15 check0 (branch_split 18 check1 check2)) (branch_split 27 (branch_split 3 check3 (branch_split 25 check4 check5)) (branch_split 19 (branch_split 4 check6 check7) (branch_split 6 check8 check9)))) (branch_split 14 (branch_split 18 (branch_split 4 (branch_split 17 check10 check11) (branch_split 1 (branch_split 6 check12 check13) check14)) (branch_split 13 (branch_split 4 check15 (branch_split 25 check16 check17)) (branch_split 10 check18 (branch_split 16 check19 check20)))) (branch_split 13 (branch_split 28 (branch_split 10 check21 (branch_split 17 check22 check23)) (branch_split 19 check24 check25)) (branch_split 29 (branch_split 15 (branch_split 6 check26 check27) check28) check29)))) (branch_split 3 (branch_split 13 (branch_split 1 (branch_split 4 check30 check31) check32) (branch_split 14 (branch_split 8 check33 check34) (branch_split 4 check35 check36))) (branch_split 7 (branch_split 27 check37 check38) (branch_split 20 check39 (branch_split 19 check40 check41))))) (branch_split 20 (branch_split 14 (branch_split 19 check42 (branch_split 2 check43 check44)) (branch_split 15 (branch_split 16 (branch_split 13 check45 check46) (branch_split 2 (branch_split 21 check47 check48) check49)) (branch_split 28 (branch_split 10 check50 check51) (branch_split 23 check52 check53)))) (branch_split 22 (branch_split 15 (branch_split 21 check54 (branch_split 13 check55 check56)) (branch_split 18 (branch_split 2 (branch_split 10 check57 check58) check59) (branch_split 25 check60 check61))) (branch_split 13 (branch_split 25 (branch_split 9 check62 check63) check64) (branch_split 9 check65 (branch_split 27 check66 check67))))))

theorem upperBound {s : Nat → Bool} (h : Free s 32) : count s 0 32 ≤ 18 :=
  joined verifiedBank_sound s h (by simp) (by simp)

#print axioms joined

end FourTermInterval.AffineCover.Compact32
