import ExceptionalScoreScreen
namespace Erdos132.FieldTables.Exceptional.Signature.Data
open Erdos132.FieldTables.Exceptional.Signature
set_option maxRecDepth 500000
set_option maxHeartbeats 0

theorem checked_5471_0 : within scores7 word5471 (0 : Fin 7) (accepted5471 0) 0 4096=true :=
  from_screen heads7 scores7 cover7 word5471 (0 : Fin 7) (accepted5471 0) 0 4096 (by decide +kernel)
#print axioms checked_5471_0

theorem checked_5471_1 : within scores7 word5471 (1 : Fin 7) (accepted5471 1) 0 4096=true :=
  from_screen heads7 scores7 cover7 word5471 (1 : Fin 7) (accepted5471 1) 0 4096 (by decide +kernel)
#print axioms checked_5471_1

theorem checked_5471_2 : within scores7 word5471 (2 : Fin 7) (accepted5471 2) 0 4096=true :=
  from_screen heads7 scores7 cover7 word5471 (2 : Fin 7) (accepted5471 2) 0 4096 (by decide +kernel)
#print axioms checked_5471_2

theorem checked_5471_3 : within scores7 word5471 (3 : Fin 7) (accepted5471 3) 0 4096=true :=
  from_screen heads7 scores7 cover7 word5471 (3 : Fin 7) (accepted5471 3) 0 4096 (by decide +kernel)
#print axioms checked_5471_3

theorem checked_5471_4 : within scores7 word5471 (4 : Fin 7) (accepted5471 4) 0 4096=true :=
  from_screen heads7 scores7 cover7 word5471 (4 : Fin 7) (accepted5471 4) 0 4096 (by decide +kernel)
#print axioms checked_5471_4

theorem checked_5471_5 : within scores7 word5471 (5 : Fin 7) (accepted5471 5) 0 4096=true :=
  from_screen heads7 scores7 cover7 word5471 (5 : Fin 7) (accepted5471 5) 0 4096 (by decide +kernel)
#print axioms checked_5471_5

theorem checked_5471_6 : within scores7 word5471 (6 : Fin 7) (accepted5471 6) 0 4096=true :=
  from_screen heads7 scores7 cover7 word5471 (6 : Fin 7) (accepted5471 6) 0 4096 (by decide +kernel)
#print axioms checked_5471_6

theorem recognize_5471 (m : Fin 7) (code : Nat) (bounded : code<4096)
    (matchScore : score (replaced word5471 m code)∈scores7) : code∈accepted5471 m.val := by
  have checks : ∀ j : Fin 7,within scores7 word5471 j (accepted5471 j.val) 0 4096=true := by
    intro j
    by_cases e0 : j.val=0
    · have hj : j=(0 : Fin 7) := Fin.ext e0
      subst j
      exact checked_5471_0
    by_cases e1 : j.val=1
    · have hj : j=(1 : Fin 7) := Fin.ext e1
      subst j
      exact checked_5471_1
    by_cases e2 : j.val=2
    · have hj : j=(2 : Fin 7) := Fin.ext e2
      subst j
      exact checked_5471_2
    by_cases e3 : j.val=3
    · have hj : j=(3 : Fin 7) := Fin.ext e3
      subst j
      exact checked_5471_3
    by_cases e4 : j.val=4
    · have hj : j=(4 : Fin 7) := Fin.ext e4
      subst j
      exact checked_5471_4
    by_cases e5 : j.val=5
    · have hj : j=(5 : Fin 7) := Fin.ext e5
      subst j
      exact checked_5471_5
    by_cases e6 : j.val=6
    · have hj : j=(6 : Fin 7) := Fin.ext e6
      subst j
      exact checked_5471_6
    have h := j.isLt
    omega
  exact within_sound (checks m) (Nat.zero_le _) (by omega) matchScore
#print axioms recognize_5471
end Erdos132.FieldTables.Exceptional.Signature.Data
