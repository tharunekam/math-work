import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1
import OrbitInduction

namespace EFL11.Registered
open EFL11.Cyclic

/-- A verified palette for each partial Steiner triple system on eleven points
colors the original registered eleven-point block family. -/
theorem of_packing_palettes (cert : ∀ P, packing P → hasPalette P) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro L low lin _cover _core _size _triples rank
  exact palette_completes L low lin (cert _ (extracted_packing L lin rank))

#print axioms of_packing_palettes
end EFL11.Registered
