import ExtensionTargets

example : EricksonFamily.extensionTargets = [8,14,22,23,35,38,46,51,59,84,103,106,113,146,188,189,224,251,252,299,434] := by rfl

example : ∀ c m : Nat, m ∈ ([8,14,22,23,35,38,46,51,59,84,103,106,113,146,188,189,224,251,252,299,434] : List Nat) → m < c →
    ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  intro c m h greater
  exact EricksonFamily.avoid_extension_targets h greater

#print axioms EricksonFamily.avoid_extension_targets
