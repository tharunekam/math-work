prelude
import Init.Omega
import Init.Data.List.Lemmas
import Init.TacticsExtra

namespace MO515077.MixedTerminal

theorem chain_score (a b d closed : Nat)
    (len : d ≤ a+2*b) (stars : 4+2*a+3*b ≤ closed) :
    8+3*d ≤ 2*closed := by omega

theorem cycle_score (a b closed : Nat)
    (sys : 43 ≤ a+2*b) (stars : 2*a+3*b ≤ closed) :
    65 ≤ closed := by omega

theorem opposite_chain (closed physical : Nat)
    (lower : 8+3*43 ≤ 2*closed) (signs : 2*closed ≤ physical+6) :
    132 ≤ physical := by omega

theorem paired_shadow (dist projects physical : Nat)
    (chain : 8+3*dist ≤ 2*projects) (oneSplit : 2*projects ≤ physical+3) :
    5+3*dist ≤ physical := by omega

theorem hexagon_transfer (base minimum m : Nat)
    (enough : 2*m ≤ 48+2*minimum) (embedded : minimum ≤ base) :
    2*m ≤ 48+2*base := by omega

#print axioms chain_score
#print axioms cycle_score
#print axioms opposite_chain
#print axioms paired_shadow
#print axioms hexagon_transfer

end MO515077.MixedTerminal
