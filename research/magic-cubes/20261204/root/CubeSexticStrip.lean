import CubeGridReduction

namespace CubeGridResearch

/-- The positive six distinct roots obtained at t=1/4 on the pure sextic.
    This is a 3-by-2 additive strip; no third column is asserted. -/
theorem pure_sextic_quarter_strip : certifiedStrip
    12597 6122883 5556265 7374679 734973 6126411 := by
  unfold certifiedStrip
  decide

#print axioms pure_sextic_quarter_strip

end CubeGridResearch
