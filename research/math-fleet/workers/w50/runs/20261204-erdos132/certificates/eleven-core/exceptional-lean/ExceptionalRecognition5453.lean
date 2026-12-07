import ExceptionalScoreScreen
namespace Erdos132.FieldTables.Exceptional.Signature.Data
open Erdos132.FieldTables.Exceptional.Signature
set_option maxRecDepth 500000
set_option maxHeartbeats 0

theorem checked_5453_0 : within scores6 word5453 (0 : Fin 6) (accepted5453 0) 0 1024=true :=
  from_screen heads6 scores6 cover6 word5453 (0 : Fin 6) (accepted5453 0) 0 1024 (by decide +kernel)
#print axioms checked_5453_0

theorem checked_5453_1 : within scores6 word5453 (1 : Fin 6) (accepted5453 1) 0 1024=true :=
  from_screen heads6 scores6 cover6 word5453 (1 : Fin 6) (accepted5453 1) 0 1024 (by decide +kernel)
#print axioms checked_5453_1

theorem checked_5453_2 : within scores6 word5453 (2 : Fin 6) (accepted5453 2) 0 1024=true :=
  from_screen heads6 scores6 cover6 word5453 (2 : Fin 6) (accepted5453 2) 0 1024 (by decide +kernel)
#print axioms checked_5453_2

theorem checked_5453_3 : within scores6 word5453 (3 : Fin 6) (accepted5453 3) 0 1024=true :=
  from_screen heads6 scores6 cover6 word5453 (3 : Fin 6) (accepted5453 3) 0 1024 (by decide +kernel)
#print axioms checked_5453_3

theorem checked_5453_4 : within scores6 word5453 (4 : Fin 6) (accepted5453 4) 0 1024=true :=
  from_screen heads6 scores6 cover6 word5453 (4 : Fin 6) (accepted5453 4) 0 1024 (by decide +kernel)
#print axioms checked_5453_4

theorem checked_5453_5 : within scores6 word5453 (5 : Fin 6) (accepted5453 5) 0 1024=true :=
  from_screen heads6 scores6 cover6 word5453 (5 : Fin 6) (accepted5453 5) 0 1024 (by decide +kernel)
#print axioms checked_5453_5

theorem recognize_5453 (m : Fin 6) (code : Nat) (bounded : code<1024)
    (matchScore : score (replaced word5453 m code)∈scores6) : code∈accepted5453 m.val := by
  have checks : ∀ j : Fin 6,within scores6 word5453 j (accepted5453 j.val) 0 1024=true := by
    intro j
    by_cases e0 : j.val=0
    · have hj : j=(0 : Fin 6) := Fin.ext e0
      subst j
      exact checked_5453_0
    by_cases e1 : j.val=1
    · have hj : j=(1 : Fin 6) := Fin.ext e1
      subst j
      exact checked_5453_1
    by_cases e2 : j.val=2
    · have hj : j=(2 : Fin 6) := Fin.ext e2
      subst j
      exact checked_5453_2
    by_cases e3 : j.val=3
    · have hj : j=(3 : Fin 6) := Fin.ext e3
      subst j
      exact checked_5453_3
    by_cases e4 : j.val=4
    · have hj : j=(4 : Fin 6) := Fin.ext e4
      subst j
      exact checked_5453_4
    by_cases e5 : j.val=5
    · have hj : j=(5 : Fin 6) := Fin.ext e5
      subst j
      exact checked_5453_5
    have h := j.isLt
    omega
  exact within_sound (checks m) (Nat.zero_le _) (by omega) matchScore
#print axioms recognize_5453
end Erdos132.FieldTables.Exceptional.Signature.Data
