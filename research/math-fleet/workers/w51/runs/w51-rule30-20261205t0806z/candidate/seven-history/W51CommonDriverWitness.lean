import W51DriverExtension

/-! Two genuine Rule 30 trajectories share their center driver for all
time. After 35 black ticks and one white endpoint, their eastern cells
agree at ages 35 through 50 and differ at age 51. This concerns general
two-sided initial data. The reconstructed western half may be infinite. -/

namespace W51.CommonDriverWitness
open W51.SevenHistory W51.DriverExtension

def word : Nat := 6493990551551

def initial (b : Bool) : Nat := if b then 64755 else 0

def diagram (b : Bool) := full (half word (initial b))

theorem physical (b : Bool) : Evolves (diagram b) :=
  (prescribed_driver word (initial b)).1

theorem common_center (t : Nat) : diagram false t 0=diagram true t 0 := by
  change full (half word 0) t 0=full (half word 64755) t 0
  rw [east_value,east_value]
  rfl

theorem center_prefix : ∀ t : Fin 35, word.testBit t.val=true := by decide +kernel

theorem white_endpoint : word.testBit 35=false := by decide +kernel

theorem black_then_white (b : Bool) :
    (∀ t, t<35 → diagram b t 0=true) ∧ diagram b 35 0=false := by
  refine ⟨?_,?_⟩
  · intro t ht
    exact ((prescribed_driver word (initial b)).2.1 t).trans (center_prefix ⟨t,ht⟩)
  · exact ((prescribed_driver word (initial b)).2.1 35).trans white_endpoint

private theorem packed_agreement : ∀ j : Fin 16,
    (east word 0 (35+j.val)).testBit 0=(east word 64755 (35+j.val)).testBit 0 := by decide +kernel

private theorem packed_difference :
    (east word 0 51).testBit 0=false ∧ (east word 64755 51).testBit 0=true := by decide +kernel

theorem eastern_agreement (j : Fin 16) :
    diagram false (35+j.val) 1=diagram true (35+j.val) 1 := by
  change full (half word 0) (35+j.val) 1=full (half word 64755) (35+j.val) 1
  rw [east_value,east_value]
  exact packed_agreement j

theorem eastern_difference : diagram false 51 1≠diagram true 51 1 := by
  change full (half word 0) 51 1≠full (half word 64755) 51 1
  rw [east_value,east_value]
  change (east word 0 51).testBit 0≠(east word 64755 51).testBit 0
  rw [packed_difference.1,packed_difference.2]
  decide

theorem sharp_horizon :
    ∃ s v : Nat → Int → Bool, Evolves s ∧ Evolves v ∧
      (∀ t, s t 0=v t 0) ∧
      (∀ t, t<35 → s t 0=true) ∧ s 35 0=false ∧
      (∀ j : Fin 16, s (35+j.val) 1=v (35+j.val) 1) ∧ s 51 1≠v 51 1 := by
  exact ⟨diagram false,diagram true,physical false,physical true,common_center,
    (black_then_white false).1,(black_then_white false).2,eastern_agreement,eastern_difference⟩

#print axioms physical
#print axioms common_center
#print axioms center_prefix
#print axioms white_endpoint
#print axioms black_then_white
#print axioms eastern_agreement
#print axioms eastern_difference
#print axioms sharp_horizon
end W51.CommonDriverWitness
