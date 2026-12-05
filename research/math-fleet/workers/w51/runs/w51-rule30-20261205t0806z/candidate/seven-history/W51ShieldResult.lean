import W51ShieldPages0
import W51ShieldPages1
import W51ShieldPages2
import W51ShieldPages3
import W51ShieldPages4
import W51ShieldPages5
import W51ShieldPages6
import W51ShieldPages7
import W51ShieldPages8
import W51ShieldPages9
import W51ShieldPages10
import W51ShieldPages11
import W51ShieldPages12
import W51ShieldPages13
import W51ShieldPages14
import W51ShieldPages15
import W51ShieldIteration

namespace W51.SharpBlackShield
open W51.ShieldRank W51.ShieldTable W51.ShieldPages W51.ShieldIteration W51.SevenHistory

theorem complete : allIn (lawful rank) 18 0 = true :=
  (allIn_merge (allIn_merge (allIn_merge (allIn_merge bank0 bank1) (allIn_merge bank2 bank3)) (allIn_merge (allIn_merge bank4 bank5) (allIn_merge bank6 bank7))) (allIn_merge (allIn_merge (allIn_merge bank8 bank9) (allIn_merge bank10 bank11)) (allIn_merge (allIn_merge bank12 bank13) (allIn_merge bank14 bank15))))

theorem local_law (w : Nat) (hw : w<2^18) : lawful rank w=true :=
  allIn_elim _ 18 0 w complete (Nat.zero_le _) (by simpa only [Nat.zero_add] using hw)

theorem black_shield (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int)
    (n t : Nat) (enough : 44*n≤t) (black : ∀ d, d<t → s (A+d) c=true)
    (i : Nat) (hi : i<10*n) : s (A+t) (c+((i+1 : Nat) : Int))=(682 : Nat).testBit (i%10) :=
  blocks_of_certificate rank local_law s update A c n t enough black i hi

#print axioms complete
#print axioms local_law
#print axioms black_shield
end W51.SharpBlackShield
