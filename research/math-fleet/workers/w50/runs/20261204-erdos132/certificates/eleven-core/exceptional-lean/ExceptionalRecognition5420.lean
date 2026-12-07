import ExceptionalScoreScreen
namespace Erdos132.FieldTables.Exceptional.Signature.Data
open Erdos132.FieldTables.Exceptional.Signature
set_option maxRecDepth 500000
set_option maxHeartbeats 0

theorem checked_5420_0 : within scores6 word5420 (0 : Fin 6) (accepted5420 0) 0 1024=true :=
  from_screen heads6 scores6 cover6 word5420 (0 : Fin 6) (accepted5420 0) 0 1024 (by decide +kernel)
#print axioms checked_5420_0

theorem checked_5420_1 : within scores6 word5420 (1 : Fin 6) (accepted5420 1) 0 1024=true :=
  from_screen heads6 scores6 cover6 word5420 (1 : Fin 6) (accepted5420 1) 0 1024 (by decide +kernel)
#print axioms checked_5420_1

theorem checked_5420_2 : within scores6 word5420 (2 : Fin 6) (accepted5420 2) 0 1024=true :=
  from_screen heads6 scores6 cover6 word5420 (2 : Fin 6) (accepted5420 2) 0 1024 (by decide +kernel)
#print axioms checked_5420_2

theorem checked_5420_3 : within scores6 word5420 (3 : Fin 6) (accepted5420 3) 0 1024=true :=
  from_screen heads6 scores6 cover6 word5420 (3 : Fin 6) (accepted5420 3) 0 1024 (by decide +kernel)
#print axioms checked_5420_3

theorem checked_5420_4 : within scores6 word5420 (4 : Fin 6) (accepted5420 4) 0 1024=true :=
  from_screen heads6 scores6 cover6 word5420 (4 : Fin 6) (accepted5420 4) 0 1024 (by decide +kernel)
#print axioms checked_5420_4

theorem checked_5420_5 : within scores6 word5420 (5 : Fin 6) (accepted5420 5) 0 1024=true :=
  from_screen heads6 scores6 cover6 word5420 (5 : Fin 6) (accepted5420 5) 0 1024 (by decide +kernel)
#print axioms checked_5420_5

theorem recognize_5420 (m : Fin 6) (code : Nat) (bounded : code<1024)
    (matchScore : score (replaced word5420 m code)∈scores6) : code∈accepted5420 m.val := by
  have checks : ∀ j : Fin 6,within scores6 word5420 j (accepted5420 j.val) 0 1024=true := by
    intro j
    by_cases e0 : j.val=0
    · have hj : j=(0 : Fin 6) := Fin.ext e0
      subst j
      exact checked_5420_0
    by_cases e1 : j.val=1
    · have hj : j=(1 : Fin 6) := Fin.ext e1
      subst j
      exact checked_5420_1
    by_cases e2 : j.val=2
    · have hj : j=(2 : Fin 6) := Fin.ext e2
      subst j
      exact checked_5420_2
    by_cases e3 : j.val=3
    · have hj : j=(3 : Fin 6) := Fin.ext e3
      subst j
      exact checked_5420_3
    by_cases e4 : j.val=4
    · have hj : j=(4 : Fin 6) := Fin.ext e4
      subst j
      exact checked_5420_4
    by_cases e5 : j.val=5
    · have hj : j=(5 : Fin 6) := Fin.ext e5
      subst j
      exact checked_5420_5
    have h := j.isLt
    omega
  exact within_sound (checks m) (Nat.zero_le _) (by omega) matchScore
#print axioms recognize_5420
end Erdos132.FieldTables.Exceptional.Signature.Data
