import TenAxialPage0
import TenAxialPage1
import TenAxialPage2

namespace Erdos132.ElevenAxialCharts

def tenTriangularWords : List Nat := [21554424119877811190690109192775,
  7096286054349068021499431774025,
  21318159181427892877623347433380,
  4585921428728886672807779211305,
  28330546975986062133928627186430,
  7109836893468419047843570057180,
  7123812307963291088691452859805,
  13992651675531347162362094359805,
  21356324308204123328883987919805,
  28417745237134253521866033388555,
  28419080763070399120113442935430,
  21318459144217423258483511092305,
  7100116120326674983269642852930,
  28394377636662685747039192165430]

/-- Each physical realization of any of the fourteen ten-site words has a
shortest equilateral frame and its five squared lengths are in its palette. -/
theorem frame_of_ten_word (w : Nat) (hw : w ∈ tenTriangularWords) (r : Configuration 10 w) :
    Framed r := by
  simp only [tenTriangularWords,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tenChart23 r
  · exact tenChart24 r
  · exact tenChart48 r
  · exact tenChart77 r
  · exact tenChart108 r
  · exact tenChart116 r
  · exact tenChart131 r
  · exact tenChart133 r
  · exact tenChart145 r
  · exact tenChart146 r
  · exact tenChart147 r
  · exact tenChart157 r
  · exact tenChart189 r
  · exact tenChart191 r

end Erdos132.ElevenAxialCharts

#print axioms Erdos132.ElevenAxialCharts.frame_of_ten_word
