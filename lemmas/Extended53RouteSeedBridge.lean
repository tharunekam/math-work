prelude
import Extended53Routes
import ExtendedSeed53

/-! Ordered correspondence between the 263 route certificates and the canonical modular seed table. -/
namespace Extended53RouteSeedBridge

open Level18RouteCriterion Extended53Routes

set_option maxRecDepth 24000
set_option maxHeartbeats 0

/-- Each route records the multiplier and prime in the same order as the modular certificates. -/
theorem seed_table :
    rows.map (fun w => (w.multiplier, w.seed)) = ExtendedSeed53.seeds := rfl

/-- The seed attached to any certified successor route divides its actual Fermat-type component. -/
theorem component {w : Row} (hw : w ∈ rows) : w.seed ∣ 53 ^ (262144 * w.multiplier) + 1 := by
  apply ExtendedSeed53.seed_dvd
  rw [← seed_table]
  exact List.mem_map.mpr ⟨w, hw, rfl⟩

/-- Exclude every canonical modular seed when its residue forces its presence and the successor rules hold. -/
theorem excludes {E P : Nat → Prop} (rules : Rules E P)
    (ordinary : ∀ w ∈ rows, ∀ p ∈ localVertices w, E p) (e : Nat)
    (force : ∀ (d q : Nat), E q → q ∣ 53 ^ (262144 * d) + 1 →
      e % (2 * (262144 * d)) = 262144 * d → P q) {d q : Nat}
    (entry : (d, q) ∈ ExtendedSeed53.seeds) : e % (2 * (262144 * d)) ≠ 262144 * d := by
  rw [← seed_table] at entry
  obtain ⟨w, hw, pair⟩ := List.mem_map.mp entry
  cases pair
  intro level
  exact Extended53Routes.excludes rules ordinary w hw
    (force w.multiplier w.seed (ordinary w hw w.seed (.head _)) (component hw) level)

end Extended53RouteSeedBridge
