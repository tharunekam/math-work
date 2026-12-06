import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1

/-!
A free half of length 45 contains at most 24 points. At the two possible
densities above 22, the remaining half must have at most 17 or 16 points,
respectively. All counts refer to the two original contiguous halves.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1_H3_R1

open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1.FourTermInterval

def H1 : Prop := ∀ s : ℕ → Bool, Free s 45 → count s 0 45 ≤ 24

def H2 : Prop :=
  ∀ s : ℕ → Bool, Free s 90 → count s 0 45 = 23 → count s 45 45 ≤ 17

def H3 : Prop :=
  ∀ s : ℕ → Bool, Free s 90 → count s 0 45 = 24 → count s 45 45 ≤ 16

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1.H3 := by
  intro halfBound case23 case24 s free lower
  have half : Free s 45 := by
    intro a d pos last
    exact free a d pos (by omega)
  have upper := halfBound s half
  have total : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  rcases (show count s 0 45 = 23 ∨ count s 0 45 = 24 by omega) with exact23 | exact24
  · have bound := case23 s free exact23
    omega
  · have bound := case24 s free exact24
    omega

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R1_H3_R1
