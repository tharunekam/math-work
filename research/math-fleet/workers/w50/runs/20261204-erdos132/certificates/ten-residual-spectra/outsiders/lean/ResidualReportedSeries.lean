import ResidualCarrierRealization

namespace Erdos132.ReportedResidualSpectra

def series (x : ℝ) : List ℚ → ℝ
  | []=>0
  | a::s=>(a:ℝ)+x*series x s

structure Projective where
  hueCount : ℕ
  generator : ℕ
  primitive : List ℚ
  hues : Array (List ℚ)

end Erdos132.ReportedResidualSpectra
