import Lean.Elab.Tactic.Omega
namespace W67.SignedRowTangents

theorem seventeen_three (e a f : Int) (signed : 2*e+f-680 ≤ 372)
    (forks : 6*a-357 ≤ f) : e+3*a ≤ 704 := by omega

theorem seventeen_two (e a : Int) (one : e+a ≤ 503) (three : e+3*a ≤ 704) :
    e+2*a ≤ 603 := by omega

theorem seventeen_equality (e a f : Int) (one : e+a ≤ 503)
    (atTop : e+2*a = 603) (forks : 5*a-255 ≤ f) (signed : 2*e+f-680 ≤ 372) :
    (e=403 ∧ a=100) ∨ (e=401 ∧ a=101 ∧ f=5*a-255 ∧ 2*e+f-680=372) := by omega

theorem eighteen_three (e a f : Int) (signed : 2*e+f-816 ≤ 446)
    (forks : 6*a-378 ≤ f) : e+3*a ≤ 820 := by omega

theorem eighteen_two (e a : Int) (one : e+a ≤ 595) (three : e+3*a ≤ 820) :
    e+2*a ≤ 707 := by omega

theorem eighteen_equality (e a f : Int) (one : e+a ≤ 595) (atTop : e+2*a=707)
    (forks : 6*a-378 ≤ f) (signed : 2*e+f-816 ≤ 446) :
    (e=483 ∧ a=112) ∨ (e=481 ∧ a=113 ∧ f=6*a-378 ∧ 2*e+f-816=446) := by omega

theorem eighteen_additive_equality (e a f : Int) (top : e+a=595) (high : 485 ≤ e → a≤108)
    (ordinary : e≤486) (forks : 6*a-378 ≤ f) (signed : 2*e+f-816 ≤ 446) :
    (e=483 ∧ a=112) ∨ (e=484 ∧ a=111) := by omega

theorem nineteen_three (e a f : Int) (signed : 2*e+f-969 ≤ 529)
    (forks : 6*a-399 ≤ f) : e+3*a ≤ 948 := by omega

theorem nineteen_two (e a : Int) (one : e+a ≤ 697 ∨ (e=574 ∧ a=124))
    (three : e+3*a ≤ 948) : e+2*a ≤ 822 := by omega

theorem nineteen_equality (e a : Int) (one : e+a ≤ 697 ∨ (e=574 ∧ a=124))
    (atTop : e+2*a=822) (three : e+3*a ≤ 948) :
    (e=570 ∧ a=126) ∨ (e=572 ∧ a=125) ∨ (e=574 ∧ a=124) := by omega
end W67.SignedRowTangents
