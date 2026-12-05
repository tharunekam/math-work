module
public import SquareCoreLeast
public import SquareLibraryBridge
@[expose] public section
namespace A154258.SquareProgression

def SquareRepresented (m r : Nat) : Prop :=
  ∃ p t : Nat, p.Prime ∧ 2 ≤ t ∧ (p+Nat.fib t^2)%m=r

theorem represented_iff (m r : Nat) : CoreSquareRep m r ↔ SquareRepresented m r := by
  simp only [CoreSquareRep, SquareRepresented, PrimeByFactors, standard_pair, standard_prime]

theorem every_smaller_class {m r : Nat} (small : m<966) (hr : r<m) :
    ∃ p t : Nat, p.Prime ∧ p≤16381 ∧ 2≤t ∧ t≤72 ∧ (p+Nat.fib t^2)%m=r := by
  simpa only [PrimeByFactors, standard_pair, standard_prime] using every_small_core small hr

theorem five_classes :
    ¬ SquareRepresented 966 142 ∧ ¬ SquareRepresented 966 427 ∧
    ¬ SquareRepresented 966 667 ∧ ¬ SquareRepresented 966 855 ∧
    ¬ SquareRepresented 966 952 := by
  simpa only [represented_iff] using five_core_classes

theorem least_obstruction :
    IsLeast {m : Nat | ∃ r<m, ¬ SquareRepresented m r} 966 := by
  refine ⟨⟨142,by decide,five_classes.1⟩,?_⟩
  intro m hm
  obtain ⟨r,hr,no⟩ := hm
  exact least_core_obstruction.2 m r hr (fun h => no ((represented_iff m r).mp h))

end A154258.SquareProgression
#print axioms A154258.SquareProgression.every_smaller_class
#print axioms A154258.SquareProgression.five_classes
#print axioms A154258.SquareProgression.least_obstruction
