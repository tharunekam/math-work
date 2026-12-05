import DecimalRegistration
import Seven

namespace A087597.W125.TerminalDigits

/-- Exact membership in the original OMA set at all seven elementary repdigit-index families. -/
theorem registered_seven_complete (d k : ℕ)
    (hd : d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=9) (hk : 0<k) :
    tri (rep d k) ∈ OMA.S_oeis_a087597.a087597Set ↔
      (k=1 ∧ d≠5) ∨ (k=2 ∧ (d=3 ∨ d=6)) :=
  (registered_tri_iff _).trans (seven_complete d k hd hk)

#print axioms registered_seven_complete
end A087597.W125.TerminalDigits
