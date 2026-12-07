import NineExtension
import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1
import OMAReductions.R_Erdos107_erdos_107_R2_H2_R1_H2_R1

namespace EightPentagon.Extension

/-- Exact registered signatures for the reduction from the previously certified
nine-point signotope pentagon theorem to the new eight-point target. -/
theorem registered_eight_from_registered_nine
    (previous : OMA.R_Erdos107_erdos_107_R1_H1_R1.H1) :
    OMA.R_Erdos107_erdos_107_R2_H2_R1_H2_R1.H1 := by
  intro o legal noCap _noCup
  exact eight_of_nine previous o legal noCap

end EightPentagon.Extension

#print axioms EightPentagon.Extension.registered_eight_from_registered_nine
