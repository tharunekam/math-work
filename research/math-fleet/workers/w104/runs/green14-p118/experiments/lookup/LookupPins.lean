import CheckedLookup
namespace Green14Lookup

def everyPoint : Nat := 0x11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111
def blank : State := ⟨everyPoint,0,0,0,0,0⟩
def fitsPins (c : Nat → Bool) (ps : List (Fin 218 × Bool)) : Prop := ∀ q ∈ ps, c q.1.val = q.2

def putPins : List (Fin 218 × Bool) → State → State
  | [], s => s
  | (p,v)::more, s => putPins more (if v then choose s p.val else erase s p.val)

theorem blank_good (c : Nat → Bool) : Compatible blank c := by
  constructor
  · intro p hr
    have table : ∀ t : Fin 218, everyPoint.testBit (stride*t.val) = true := by decide +kernel
    exact table ⟨p,hr.1⟩
  all_goals simp [blank]

theorem putPins_good {c : Nat → Bool} (nr : NoRedTriples c)
    (ps : List (Fin 218 × Bool)) (s : State) (fits : fitsPins c ps) (good : Compatible s c) :
    Compatible (putPins ps s) c := by
  induction ps generalizing s with
  | nil => exact good
  | cons entry rest ih =>
    rcases entry with ⟨p,v⟩
    have atp : c p.val = v := fits (p,v) (by simp)
    have more : fitsPins c rest := fun t h => fits t (List.mem_cons_of_mem _ h)
    cases v with
    | true => exact ih _ more (choose_compatible good nr ⟨p.isLt, atp⟩)
    | false => exact ih _ more (erase_compatible good (fun hit => Bool.noConfusion (atp.symm.trans hit.2)))

theorem solve_pins (ps : List (Fin 218 × Bool)) (plan : Array Nat) (fuel : Nat)
    (tested : visit (selected plan) fuel (putPins ps blank) 0 = true) :
    ∀ c : Nat → Bool, NoRedTriples c → NoBlueRuns c → fitsPins c ps → False := by
  intro c nr nb fits
  exact visit_sound plan fuel _ 0 tested c nr nb (putPins_good nr ps blank fits (blank_good c))
#print axioms solve_pins
end Green14Lookup
