module
public import Lean.Environment

open Lean

private structure Group where
  officialFile : String
  nativeFile : String
  strictDefinition : Bool
  names : List String

private def groups : List Group := [
  ⟨"OMAStatements/S_oeis_a401119.olean", "NativeDirectTransfer.olean", true, ["OMA.S_oeis_a401119.diffUnif"]⟩,
  ⟨"OMAStatements/S_oeis_a401119.olean", "NativeSigned.olean", true, ["OMA.S_oeis_a401119.orbit", "OMA.S_oeis_a401119.a"]⟩,
  ⟨"OMAReductions/R_oeis_a401119_R1_H4_R1.olean", "NativeRunStep.olean", true, ["OMA.R_oeis_a401119_R1_H4_R1.H2"]⟩,
  ⟨"FleetResearch/W23/A401119/FiberScaling.olean", "NativeDirectTransfer.olean", false, ["MathFleet.W23.A401119.differenceFiber", "MathFleet.W23.A401119.ncard_differenceFiber_le_diffUnif", "MathFleet.W23.A401119.asTraceSum", "MathFleet.W23.A401119.as_square_add", "MathFleet.W23.A401119.as_frob_succ", "MathFleet.W23.A401119.asTraceSum_succ", "MathFleet.W23.A401119.asTraceSum_shift", "MathFleet.W23.A401119.asTraceSum_square", "MathFleet.W23.A401119.asTraceSum_artinSchreier", "MathFleet.W23.A401119.asTraceSum_add_length", "MathFleet.W23.A401119.asTraceSum_double_of_fixed", "MathFleet.W23.A401119.asWeighted", "MathFleet.W23.A401119.as_weight_step", "MathFleet.W23.A401119.asWeighted_artinSchreier", "MathFleet.W23.A401119.exists_artinSchreier_iff_trace_zero", "MathFleet.W23.A401119.algebraMap_trace_eq_asTraceSum", "MathFleet.W23.A401119.galoisField_artinSchreier_iff"]⟩,
  ⟨"FleetResearch/W23/A401119/Subfield.olean", "NativeDirectTransfer.olean", false, ["MathFleet.W23.A401119.galoisField_subfield_embeds"]⟩,
  ⟨"FleetResearch/W23/A401119/FiberScaling.olean", "NativeSigned.olean", false, ["MathFleet.W23.A401119.difference_scale", "MathFleet.W23.A401119.fiberScalingEquiv", "MathFleet.W23.A401119.ncard_differenceFiber_scale", "MathFleet.W23.A401119.ncard_differenceFiber_normalize", "MathFleet.W23.A401119.diffUnif_eq_normalized", "MathFleet.W23.A401119.diffUnif_le_card", "MathFleet.W23.A401119.diffUnif_le_pow", "MathFleet.W23.A401119.difference_frobenius", "MathFleet.W23.A401119.differenceFiber_frobenius", "MathFleet.W23.A401119.diffUnif_frobenius", "MathFleet.W23.A401119.diffUnif_congr", "MathFleet.W23.A401119.galoisField_pow_mod", "MathFleet.W23.A401119.diffUnif_mod", "MathFleet.W23.A401119.diffUnif_shift_mod", "MathFleet.W23.A401119.inversePowerFiberEquiv", "MathFleet.W23.A401119.power_injective_of_inverse", "MathFleet.W23.A401119.differenceFiber_zero_eq_empty_of_injective", "MathFleet.W23.A401119.diffUnif_le_of_power_inverse", "MathFleet.W23.A401119.diffUnif_eq_of_power_inverse", "MathFleet.W23.A401119.power_comp_mod_inverse", "MathFleet.W23.A401119.diffUnif_eq_of_mod_inverse"]⟩,
  ⟨"FleetResearch/W23/A401119/Subfield.olean", "NativeSigned.olean", false, ["MathFleet.W23.A401119.diffUnif_linear"]⟩,
  ⟨"FleetResearch/W23/A401119/Inverse.olean", "NativeSigned.olean", false, ["MathFleet.W23.A401119.three_dvd_mersenne_of_even", "MathFleet.W23.A401119.inverse_power", "MathFleet.W23.A401119.add_one_ne_zero_of_ne_one", "MathFleet.W23.A401119.inverse_derivative_eq", "MathFleet.W23.A401119.inverse_derivative_same_pair", "MathFleet.W23.A401119.inverse_fiber_ncard_le", "MathFleet.W23.A401119.inverse_fiber_one_ncard_eq_four_of_cube_root", "MathFleet.W23.A401119.exists_nontrivial_cube_root", "MathFleet.W23.A401119.inverse_power_fiber_ncard_le", "MathFleet.W23.A401119.inverse_power_fiber_one_ncard", "MathFleet.W23.A401119.diffUnif_inverse"]⟩,
  ⟨"FleetResearch/W23/A401119/Orbit.olean", "NativeSigned.olean", false, ["MathFleet.W23.A401119.power_lt_modulus", "MathFleet.W23.A401119.power_period", "MathFleet.W23.A401119.power_index_remainder", "MathFleet.W23.A401119.shift_comp", "MathFleet.W23.A401119.orbit_mod_base", "MathFleet.W23.A401119.orbit_subset_of_mem", "MathFleet.W23.A401119.orbit_eq_of_mem", "MathFleet.W23.A401119.two_coprime_mersenne", "MathFleet.W23.A401119.inverse_exponent_gcd"]⟩,
  ⟨"FleetResearch/W23/A401119/WitnessLift.olean", "NativeSigned.olean", false, ["MathFleet.W23.A401119.diffUnif_eq_of_frobenius_or_inverse_residue"]⟩
]

private def declaration (d : ModuleData) (s : String) : IO ConstantInfo :=
  match d.constants.find? (fun c => c.name == s.toName) with
  | some c => pure c
  | none => throw (IO.userError ("missing compiled declaration " ++ s))

public def main (args : List String) : IO UInt32 := do
  let [source, target] := args |
    throw (IO.userError "expected the original compiled-sources and the native module directories")
  let mut count := 0
  for group in groups do
    let left ← readModuleData (System.FilePath.mk source / group.officialFile)
    let right ← readModuleData (System.FilePath.mk target / group.nativeFile)
    for n in group.names do
      let x ← declaration left.1 n
      let y ← declaration right.1 n
      let types := x.type == y.type && x.levelParams == y.levelParams
      let strictType := x.type.equal y.type && x.levelParams == y.levelParams
      let strictValue := match x.value? true, y.value? true with
        | some a, some b => a.equal b
        | _, _ => false
      IO.println s!"{n} type={types} strict_type={strictType} strict_value={strictValue}"
      unless types && (!group.strictDefinition || (strictType && strictValue)) do
        throw (IO.userError ("compiled expression mismatch in " ++ n))
      count := count + 1
  IO.println s!"accepted {count} compiled declarations"
  return 0
