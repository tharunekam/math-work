import lemmas.SunCoreSurvivorsA639

/-!
# Exact unconditional contracts required from the Sun core assembly
-/

namespace SunCoreSurvivorsA639Contract

/-- The natural residues do not repeat. -/
theorem seeds_nodup (forbidden : Nat → Nat) :
    (SunCoreSurvivorsA639.coreSeeds forbidden).Nodup :=
  SunCoreSurvivorsA639.coreSeeds_nodup forbidden

/-- Every forbidden assignment leaves at least 735 distinct seeds. -/
theorem seeds_length_lower (forbidden : Nat → Nat) :
    735 ≤ (SunCoreSurvivorsA639.coreSeeds forbidden).length :=
  SunCoreSurvivorsA639.coreSeeds_length_lower forbidden

/-- Every returned natural residue is bounded and avoids every original row. -/
theorem seeds_safe (forbidden : Nat → Nat) (b : Nat)
    (hb : b ∈ SunCoreSurvivorsA639.coreSeeds forbidden) :
    b < 2027025 ∧
      ∀ row ∈ SunPeelingCertificateA639.coreRows,
        b % row.2 ≠ forbidden row.1 % row.2 :=
  SunCoreSurvivorsA639.coreSeeds_safe forbidden b hb

end SunCoreSurvivorsA639Contract
