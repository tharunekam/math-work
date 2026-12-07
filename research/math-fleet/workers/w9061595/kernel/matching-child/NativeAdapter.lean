import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H2_R1
import UpTo6Certified
import IntersectCompletion

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro L low linear rank geometry
  rcases geometry with small | meet
  · exact EFL11.Checked6.color_all_families L low linear rank small
  · exact EFL11.Cyclic.palette_completes L low linear
      (EFL11.Intersecting.every_intersecting_packing_hasPalette (EFL11.Cyclic.triples L)
        (EFL11.Cyclic.extracted_packing L linear rank) meet)
