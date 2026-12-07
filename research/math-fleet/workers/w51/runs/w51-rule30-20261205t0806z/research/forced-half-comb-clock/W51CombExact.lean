import W51CombPart0
import W51CombPart1
import W51CombPart2
import W51CombPart3

namespace W51.CanonicalComb

theorem all_rows (i : Nat) (bound : i<1024) : Checked record i := by
  by_cases a : i<256
  · exact part0 i (by omega) a
  by_cases b : i<512
  · exact part1 i (by omega) b
  by_cases c : i<768
  · exact part2 i (by omega) c
  exact part3 i (by omega) bound

def excess (q : Nat) := delay record (q%1024)

/-- The first actual canonical R2.H2 witness for every finite seven-spaced western row. -/
theorem exact_first (q : Nat) (u : Nat → Nat → Bool) (law : Law u) (initial : ∀ j, u 0 j=seed q j) :
    FirstHit u (7*q+excess q) := first_from_certificate record origin all_rows q u law initial

/-- Direct specialization of the two forced-half equations as written in R2.H2. -/
theorem canonical_instance (q : Nat) (w : Nat → Bool) (X : Nat → Nat → Bool)
    (driver : ∀ t, w t=clock t) (initial : ∀ j, X 0 j=seed q j)
    (edge : ∀ t, X (t+1) 0=xor (X t 1) (X t 0 || w t))
    (inside : ∀ t j, X (t+1) (j+1)=xor (X t (j+2)) (X t (j+1) || X t j)) :
    (w (7*q+excess q)=true ∧ X (7*q+excess q) 0=w (7*q+excess q+1)) ∧
    ∀ t < 7*q+excess q, ¬ (w t=true ∧ X t 0=w (t+1)) := by
  have convert (a b c : Bool) : xor a (b || c)=W51.Rule30Line.rule a b c := by
    cases a <;> cases b <;> cases c <;> rfl
  have law : Law X := by
    constructor
    · intro t
      rw [edge,driver,convert]
    · intro t j
      rw [inside,convert]
  simpa only [FirstHit,Hit,driver] using exact_first q X law initial

theorem sharp_excess (q : Nat) : excess q ≤ 17 ∧ (excess q=17 ↔ q%1024=202 ∨ q%1024=586) := by
  have e := all_rows (q%1024) (by omega)
  exact ⟨e.2.1,e.2.2.1⟩

theorem sharp_infinitely (k : Nat) :
    FirstHit (western (seed (1024*k+202))) (7*(1024*k+202)+17) := by
  have c := exact_first (1024*k+202) (western (seed (1024*k+202))) (western_law _) (fun _ => rfl)
  have e := (sharp_excess (1024*k+202)).2.mpr (Or.inl (by omega))
  simpa only [e] using c

/-- Each candidate shift up to 1023 fails on an explicit finite table entry.
The 1024-step shift itself is a period by the definition of excess. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem primitive : ∀ p : Fin 1024, 0<p.val →
    ∃ i : Fin 1024, excess (i.val+p.val) ≠ excess i.val := by decide +kernel

theorem least_period : (∀ q, excess (q+1024)=excess q) ∧
    ∀ p, 0<p → p<1024 → ∃ q, excess (q+p)≠excess q := by
  constructor
  · intro q
    simp only [excess,show (q+1024)%1024=q%1024 by omega]
  · intro p positive small
    obtain ⟨i,h⟩ := primitive ⟨p,small⟩ positive
    exact ⟨i.val,h⟩

#print axioms exact_first
#print axioms canonical_instance
#print axioms sharp_excess
#print axioms sharp_infinitely
#print axioms least_period
end W51.CanonicalComb
