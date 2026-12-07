module

prelude
public import LeastPeriodicRow0
public import LeastPeriodicRow3
public import LeastPeriodicRow6
public import LeastPeriodicRow9
public import LeastPeriodicRow12
public import LeastPeriodicRow15
public import LeastPeriodicRow18
public import LeastPeriodicRow21
public import LeastPeriodicRow24
import Init.RCases

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace A154258.ResidueCertificate.Core.LeastPeriodicLower

theorem finite : ∀ s : Fin 27, ∀ t : Fin 15,
    2 ≤ s.val → 2 ≤ t.val → (fib s.val%2=1 ∨ fib t.val%2=1) →
    let h := fib s.val+fib t.val^2
    h≤142131 → h%2=0 → ∃ i, Trial h i := by
  intro s t
  rcases Classical.em (s.val < 3) with bound0 | bound0
  · let u : Fin 3 := ⟨s.val-0,by omega⟩
    have eq : 0+u.val=s.val := by dsimp [u]; omega
    simpa only [eq] using rows_from_0 u t
  rcases Classical.em (s.val < 6) with bound3 | bound3
  · let u : Fin 3 := ⟨s.val-3,by omega⟩
    have eq : 3+u.val=s.val := by dsimp [u]; omega
    simpa only [eq] using rows_from_3 u t
  rcases Classical.em (s.val < 9) with bound6 | bound6
  · let u : Fin 3 := ⟨s.val-6,by omega⟩
    have eq : 6+u.val=s.val := by dsimp [u]; omega
    simpa only [eq] using rows_from_6 u t
  rcases Classical.em (s.val < 12) with bound9 | bound9
  · let u : Fin 3 := ⟨s.val-9,by omega⟩
    have eq : 9+u.val=s.val := by dsimp [u]; omega
    simpa only [eq] using rows_from_9 u t
  rcases Classical.em (s.val < 15) with bound12 | bound12
  · let u : Fin 3 := ⟨s.val-12,by omega⟩
    have eq : 12+u.val=s.val := by dsimp [u]; omega
    simpa only [eq] using rows_from_12 u t
  rcases Classical.em (s.val < 18) with bound15 | bound15
  · let u : Fin 3 := ⟨s.val-15,by omega⟩
    have eq : 15+u.val=s.val := by dsimp [u]; omega
    simpa only [eq] using rows_from_15 u t
  rcases Classical.em (s.val < 21) with bound18 | bound18
  · let u : Fin 3 := ⟨s.val-18,by omega⟩
    have eq : 18+u.val=s.val := by dsimp [u]; omega
    simpa only [eq] using rows_from_18 u t
  rcases Classical.em (s.val < 24) with bound21 | bound21
  · let u : Fin 3 := ⟨s.val-21,by omega⟩
    have eq : 21+u.val=s.val := by dsimp [u]; omega
    simpa only [eq] using rows_from_21 u t
  rcases Classical.em (s.val < 27) with bound24 | bound24
  · let u : Fin 3 := ⟨s.val-24,by omega⟩
    have eq : 24+u.val=s.val := by dsimp [u]; omega
    simpa only [eq] using rows_from_24 u t
  have h := s.isLt
  omega

end A154258.ResidueCertificate.Core.LeastPeriodicLower
