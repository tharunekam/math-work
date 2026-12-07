import ElevenAxialCharts

namespace Erdos132.ElevenAxialCharts

theorem chart21 (r : Realization 120792184474182418530571961136814638555) : Framed r := by
  let m := Model.start r 0 6 10 (by decide +kernel)
  have p0 : m.Loc 0 (0,0) := m.first
  have p6 : m.Loc 6 (1,0) := m.second
  have p10 : m.Loc 10 (0,1) := m.third
  have p3 : m.Loc 3 (1,1) :=
    m.reflect_at p6 p10 p0 (by decide +kernel)
  have p8 : m.Loc 8 (2,-1) :=
    m.reflect_at p0 p6 p3 (by decide +kernel)
  have p4 : m.Loc 4 (3,0) :=
    m.reflect_at p3 p8 p0 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨3,m.seen_colour p10 p8 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p10 p4 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p8 p4 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p0 p4 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p10 p3 (by decide +kernel)⟩

theorem chart22 (r : Realization 164757021933680037949371849747654482305) : Framed r := by
  let m := Model.start r 1 2 8 (by decide +kernel)
  have p1 : m.Loc 1 (0,0) := m.first
  have p2 : m.Loc 2 (1,0) := m.second
  have p8 : m.Loc 8 (0,1) := m.third
  have p7 : m.Loc 7 (1,1) :=
    m.reflect_at p2 p8 p1 (by decide +kernel)
  have p6 : m.Loc 6 (-1,2) :=
    m.reflect_at p1 p8 p7 (by decide +kernel)
  have p5 : m.Loc 5 (0,3) :=
    m.reflect_at p7 p6 p1 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨3,m.seen_colour p8 p5 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p2 p5 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p6 p5 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p1 p5 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p8 p6 (by decide +kernel)⟩

theorem chart23 (r : Realization 266446383844225660726292799816478091680) : Framed r := by
  let m := Model.start r 1 5 7 (by decide +kernel)
  have p1 : m.Loc 1 (0,0) := m.first
  have p5 : m.Loc 5 (1,0) := m.second
  have p7 : m.Loc 7 (0,1) := m.third
  have p4 : m.Loc 4 (1,1) :=
    m.reflect_at p5 p7 p1 (by decide +kernel)
  have p8 : m.Loc 8 (0,2) :=
    m.reflect_at p7 p4 p5 (by decide +kernel)
  have p9 : m.Loc 9 (-1,2) :=
    m.reflect_at p1 p7 p4 (by decide +kernel)
  have p0 : m.Loc 0 (0,3) :=
    m.reflect_at p4 p8 p9 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨5,m.seen_colour p1 p0 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p5 p0 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p7 p0 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p9 p0 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p8 p0 (by decide +kernel)⟩

theorem chart24 (r : Realization 166085769451086169862611948833817935430) : Framed r := by
  let m := Model.start r 2 3 9 (by decide +kernel)
  have p2 : m.Loc 2 (0,0) := m.first
  have p3 : m.Loc 3 (1,0) := m.second
  have p9 : m.Loc 9 (0,1) := m.third
  have p6 : m.Loc 6 (1,1) :=
    m.reflect_at p3 p9 p2 (by decide +kernel)
  have p7 : m.Loc 7 (-1,2) :=
    m.reflect_at p2 p9 p6 (by decide +kernel)
  have p10 : m.Loc 10 (0,3) :=
    m.reflect_at p6 p7 p2 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨5,m.seen_colour p2 p10 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p3 p10 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p9 p10 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p7 p10 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p9 p7 (by decide +kernel)⟩

theorem chart25 (r : Realization 262789825151751095138283036649731795430) : Framed r := by
  let m := Model.start r 0 4 9 (by decide +kernel)
  have p0 : m.Loc 0 (0,0) := m.first
  have p4 : m.Loc 4 (1,0) := m.second
  have p9 : m.Loc 9 (0,1) := m.third
  have p7 : m.Loc 7 (1,1) :=
    m.reflect_at p4 p9 p0 (by decide +kernel)
  have p6 : m.Loc 6 (-1,2) :=
    m.reflect_at p0 p9 p7 (by decide +kernel)
  have p1 : m.Loc 1 (0,3) :=
    m.reflect_at p7 p6 p0 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨5,m.seen_colour p0 p1 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p9 p1 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p4 p1 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p9 p6 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p6 p1 (by decide +kernel)⟩

end Erdos132.ElevenAxialCharts
#print axioms Erdos132.ElevenAxialCharts.chart21
#print axioms Erdos132.ElevenAxialCharts.chart22
#print axioms Erdos132.ElevenAxialCharts.chart23
#print axioms Erdos132.ElevenAxialCharts.chart24
#print axioms Erdos132.ElevenAxialCharts.chart25
