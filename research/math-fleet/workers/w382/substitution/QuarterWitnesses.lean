import Extrema

namespace Erdos142Interval90.QuarterWitnesses
open FourTermInterval FourTermInterval.Extrema
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private def valid (m : Nat) : Prop := ∀ a : Fin 90, ∀ d : Fin 30,
  0 < d.val → a.val + 3*d.val < 90 →
    ¬ (m.testBit a.val = true ∧ m.testBit (a.val+d.val) = true ∧
      m.testBit (a.val+2*d.val) = true ∧ m.testBit (a.val+3*d.val) = true)
private instance (m : Nat) : Decidable (valid m) := by unfold valid; infer_instance
private theorem original {m : Nat} (h : valid m) : Free m.testBit 90 := by
  intro a d hd hi h0 h1 h2 h3
  exact h ⟨a,by omega⟩ ⟨d,by omega⟩ hd hi ⟨h0,h1,h2,h3⟩

theorem reaches7769799 : ∃ s : Nat → Bool, Free s 90 ∧ count s 0 90 = 40 ∧
    count (fun i => s (4*i)) 0 23 = 14 ∧ mask (fun i => s (4*i)) 0 23 = 7769799 := by
  refine ⟨(1118878297979481088227937179 : Nat).testBit, original (by decide +kernel), ?_, ?_, ?_⟩ <;> decide +kernel
#print axioms reaches7769799

theorem reaches7744967 : ∃ s : Nat → Bool, Free s 90 ∧ count s 0 90 = 40 ∧
    count (fun i => s (4*i)) 0 23 = 14 ∧ mask (fun i => s (4*i)) 0 23 = 7744967 := by
  refine ⟨(1145500170226002863271578427 : Nat).testBit, original (by decide +kernel), ?_, ?_, ?_⟩ <;> decide +kernel
#print axioms reaches7744967
end Erdos142Interval90.QuarterWitnesses
