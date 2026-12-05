import OrderedRun
import EndpointWitness

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace W241Bounds.Extremal

open W40Coloring OrderedRun W241EndpointWitness

abbrev paint (bits : Nat) : Coloring := fun a b c => colorFor bits a.val b.val c.val

abbrev NoTrueFive (h : Coloring) : Prop :=
  ∀ a b, a < b → ∀ c, b < c → ∀ d, c < d → ∀ e, d < e →
    ¬ (h a b c = true ∧ h b c d = true ∧ h c d e = true)

abbrev NoFalseSix (h : Coloring) : Prop :=
  ∀ a b, a < b → ∀ c, b < c → ∀ d, c < d → ∀ e, d < e → ∀ f, e < f →
    ¬ (h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false)

theorem noFiveRun {h : Coloring} (forbid : NoTrueFive h) (xs : List Point)
    (n : xs.length = 5) (run : OrderedMonochromatic h true xs) : False :=
  forbid (entry xs 0) (entry xs 1) (run.1 0 1 (by decide) (by omega))
    (entry xs 2) (run.1 1 2 (by decide) (by omega))
    (entry xs 3) (run.1 2 3 (by decide) (by omega))
    (entry xs 4) (run.1 3 4 (by decide) (by omega))
    ⟨run.2 0 1 2 (by decide) (by decide) (by omega),
     run.2 1 2 3 (by decide) (by decide) (by omega),
     run.2 2 3 4 (by decide) (by decide) (by omega)⟩

theorem noSixRun {h : Coloring} (forbid : NoFalseSix h) (xs : List Point)
    (n : xs.length = 6) (run : OrderedMonochromatic h false xs) : False :=
  forbid (entry xs 0) (entry xs 1) (run.1 0 1 (by decide) (by omega))
    (entry xs 2) (run.1 1 2 (by decide) (by omega))
    (entry xs 3) (run.1 2 3 (by decide) (by omega))
    (entry xs 4) (run.1 3 4 (by decide) (by omega))
    (entry xs 5) (run.1 4 5 (by decide) (by omega))
    ⟨run.2 0 1 2 (by decide) (by decide) (by omega),
     run.2 1 2 3 (by decide) (by decide) (by omega),
     run.2 2 3 4 (by decide) (by decide) (by omega),
     run.2 3 4 5 (by decide) (by decide) (by omega)⟩

abbrev Signs (h : Coloring) : Prop :=
  h 6 7 8 = true ∧ h 7 8 9 = false ∧ h 6 7 9 = true ∧ h 6 8 9 = true ∧
  h 3 4 5 = false ∧ h 10 11 12 = true ∧ h 7 9 10 = false

def Instance (h : Coloring) : Prop :=
  Packet h ∧ Signs h ∧
    (∀ xs : List Point, xs.length = 5 → ¬ OrderedMonochromatic h true xs) ∧
    (∃ xs : List Point, xs.length = 5 ∧ OrderedMonochromatic h false xs) ∧
    (∀ xs : List Point, xs.length = 6 → ¬ OrderedMonochromatic h false xs)

private theorem fiveRun {h : Coloring} (packet : Packet h) {a b c d e : Point}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (t₁ : h a b c = false) (t₂ : h b c d = false) (t₃ : h c d e = false) :
    OrderedMonochromatic h false [a,b,c,d,e] := by
  apply ordered_of_steps packet
  · intro i hi
    have hbound : i + 1 < 5 := hi
    have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases positions with rfl | rfl | rfl | rfl
    · exact ab
    · exact bc
    · exact cd
    · exact de
  · intro i hi
    have hbound : i + 2 < 5 := hi
    have positions : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases positions with rfl | rfl | rfl
    · exact t₁
    · exact t₂
    · exact t₃

private theorem firstPacket : Packet (paint colorBits) := by
  unfold Packet
  decide +kernel
private theorem secondPacket : Packet (paint fourBits) := by
  unfold Packet
  decide +kernel

theorem firstInstance : Instance (paint colorBits) := by
  refine ⟨firstPacket, by decide +kernel, noFiveRun (by decide +kernel), ?_, noSixRun (by decide +kernel)⟩
  refine ⟨[11,12,13,14,15], rfl, fiveRun firstPacket ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

theorem secondInstance : Instance (paint fourBits) := by
  refine ⟨secondPacket, by decide +kernel, noFiveRun (by decide +kernel), ?_, noSixRun (by decide +kernel)⟩
  refine ⟨[3,5,7,11,12], rfl, fiveRun secondPacket ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

#print axioms firstInstance
#print axioms secondInstance

end W241Bounds.Extremal
