import FiberBound

namespace Erdos142Interval90.Fibers

open FourTermInterval FourTermInterval.Extrema

private def finiteFree (m : Nat) := ∀ a : Fin 90, ∀ d : Fin 30,
  0 < d.val → a.val + 3*d.val < 90 →
    ¬ (m.testBit a.val = true ∧ m.testBit (a.val+d.val) = true ∧
      m.testBit (a.val+2*d.val) = true ∧ m.testBit (a.val+3*d.val) = true)

private instance (m : Nat) : Decidable (finiteFree m) := by
  unfold finiteFree
  infer_instance

private theorem free_of_finite {m : Nat} (h : finiteFree m) : Free m.testBit 90 := by
  intro a d hd hl h0 h1 h2 h3
  exact h ⟨a, by omega⟩ ⟨d, by omega⟩ hd hl ⟨h0, h1, h2, h3⟩

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem sharp0 : ∃ s : Nat → Bool, Free s 90 ∧
    mask (fun j => s (2*j)) 0 45 = 31804531573431 ∧ count s 0 90 = 39 := by
  refine ⟨(1066671382365074306063812407 : Nat).testBit, free_of_finite (by decide +kernel), ?_, ?_⟩ <;> decide +kernel

theorem sharp1 : ∃ s : Nat → Bool, Free s 90 ∧
    mask (fun j => s (2*j)) 0 45 = 32608170874599 ∧ count s 0 90 = 39 := by
  refine ⟨(562522543402605241691853981 : Nat).testBit, free_of_finite (by decide +kernel), ?_, ?_⟩ <;> decide +kernel

end Erdos142Interval90.Fibers
