import ExceptionalScoreScreen
namespace Erdos132.FieldTables.Exceptional.Signature.Data
open Erdos132.FieldTables.Exceptional.Signature
set_option maxRecDepth 500000
set_option maxHeartbeats 0

theorem checked_5483_0 : within scores7 word5483 (0 : Fin 7) (accepted5483 0) 0 4096=true :=
  from_screen heads7 scores7 cover7 word5483 (0 : Fin 7) (accepted5483 0) 0 4096 (by decide +kernel)
#print axioms checked_5483_0

theorem checked_5483_1 : within scores7 word5483 (1 : Fin 7) (accepted5483 1) 0 4096=true :=
  from_screen heads7 scores7 cover7 word5483 (1 : Fin 7) (accepted5483 1) 0 4096 (by decide +kernel)
#print axioms checked_5483_1

theorem checked_5483_2 : within scores7 word5483 (2 : Fin 7) (accepted5483 2) 0 4096=true :=
  from_screen heads7 scores7 cover7 word5483 (2 : Fin 7) (accepted5483 2) 0 4096 (by decide +kernel)
#print axioms checked_5483_2

theorem checked_5483_3 : within scores7 word5483 (3 : Fin 7) (accepted5483 3) 0 4096=true :=
  from_screen heads7 scores7 cover7 word5483 (3 : Fin 7) (accepted5483 3) 0 4096 (by decide +kernel)
#print axioms checked_5483_3

theorem checked_5483_4 : within scores7 word5483 (4 : Fin 7) (accepted5483 4) 0 4096=true :=
  from_screen heads7 scores7 cover7 word5483 (4 : Fin 7) (accepted5483 4) 0 4096 (by decide +kernel)
#print axioms checked_5483_4

theorem checked_5483_5 : within scores7 word5483 (5 : Fin 7) (accepted5483 5) 0 4096=true :=
  from_screen heads7 scores7 cover7 word5483 (5 : Fin 7) (accepted5483 5) 0 4096 (by decide +kernel)
#print axioms checked_5483_5

theorem checked_5483_6 : within scores7 word5483 (6 : Fin 7) (accepted5483 6) 0 4096=true :=
  from_screen heads7 scores7 cover7 word5483 (6 : Fin 7) (accepted5483 6) 0 4096 (by decide +kernel)
#print axioms checked_5483_6

theorem recognize_5483 (m : Fin 7) (code : Nat) (bounded : code<4096)
    (matchScore : score (replaced word5483 m code)∈scores7) : code∈accepted5483 m.val := by
  have checks : ∀ j : Fin 7,within scores7 word5483 j (accepted5483 j.val) 0 4096=true := by
    intro j
    by_cases e0 : j.val=0
    · have hj : j=(0 : Fin 7) := Fin.ext e0
      subst j
      exact checked_5483_0
    by_cases e1 : j.val=1
    · have hj : j=(1 : Fin 7) := Fin.ext e1
      subst j
      exact checked_5483_1
    by_cases e2 : j.val=2
    · have hj : j=(2 : Fin 7) := Fin.ext e2
      subst j
      exact checked_5483_2
    by_cases e3 : j.val=3
    · have hj : j=(3 : Fin 7) := Fin.ext e3
      subst j
      exact checked_5483_3
    by_cases e4 : j.val=4
    · have hj : j=(4 : Fin 7) := Fin.ext e4
      subst j
      exact checked_5483_4
    by_cases e5 : j.val=5
    · have hj : j=(5 : Fin 7) := Fin.ext e5
      subst j
      exact checked_5483_5
    by_cases e6 : j.val=6
    · have hj : j=(6 : Fin 7) := Fin.ext e6
      subst j
      exact checked_5483_6
    have h := j.isLt
    omega
  exact within_sound (checks m) (Nat.zero_le _) (by omega) matchScore
#print axioms recognize_5483
end Erdos132.FieldTables.Exceptional.Signature.Data
