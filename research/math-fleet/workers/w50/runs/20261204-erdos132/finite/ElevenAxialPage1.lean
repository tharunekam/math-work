import ElevenAxialCharts

namespace Erdos132.ElevenAxialCharts

theorem chart05 (r : Realization 162425662785098164887647676690954855255) : Framed r := by
  let m := Model.start r 0 6 10 (by decide +kernel)
  have p0 : m.Loc 0 (0,0) := m.first
  have p6 : m.Loc 6 (1,0) := m.second
  have p10 : m.Loc 10 (0,1) := m.third
  have p5 : m.Loc 5 (1,-1) :=
    m.reflect_at p0 p6 p10 (by decide +kernel)
  have p8 : m.Loc 8 (2,0) :=
    m.reflect_at p6 p5 p10 (by decide +kernel)
  have p3 : m.Loc 3 (3,-2) :=
    m.reflect_at p5 p8 p10 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨4,m.seen_colour p0 p3 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p10 p3 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p6 p3 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p6 p8 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p8 p3 (by decide +kernel)⟩

theorem chart06 (r : Realization 1698817513178289406205931787915930055) : Framed r := by
  let m := Model.start r 2 6 9 (by decide +kernel)
  have p2 : m.Loc 2 (0,0) := m.first
  have p6 : m.Loc 6 (1,0) := m.second
  have p9 : m.Loc 9 (0,1) := m.third
  have p5 : m.Loc 5 (1,1) :=
    m.reflect_at p6 p9 p2 (by decide +kernel)
  have p8 : m.Loc 8 (-1,2) :=
    m.reflect_at p2 p9 p5 (by decide +kernel)
  have p0 : m.Loc 0 (0,3) :=
    m.reflect_at p5 p8 p2 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨1,m.seen_colour p9 p8 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p2 p0 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p6 p0 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p8 p0 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p9 p0 (by decide +kernel)⟩

theorem chart07 (r : Realization 1698794768535253136064322596017492555) : Framed r := by
  let m := Model.start r 2 6 9 (by decide +kernel)
  have p2 : m.Loc 2 (0,0) := m.first
  have p6 : m.Loc 6 (1,0) := m.second
  have p9 : m.Loc 9 (0,1) := m.third
  have p5 : m.Loc 5 (1,1) :=
    m.reflect_at p6 p9 p2 (by decide +kernel)
  have p8 : m.Loc 8 (-1,2) :=
    m.reflect_at p2 p9 p5 (by decide +kernel)
  have p0 : m.Loc 0 (0,3) :=
    m.reflect_at p5 p8 p2 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨1,m.seen_colour p9 p8 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p2 p0 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p6 p0 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p8 p0 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p9 p0 (by decide +kernel)⟩

theorem chart08 (r : Realization 164748546934459231905605522853586170805) : Framed r := by
  let m := Model.start r 2 8 9 (by decide +kernel)
  have p2 : m.Loc 2 (0,0) := m.first
  have p8 : m.Loc 8 (1,0) := m.second
  have p9 : m.Loc 9 (0,1) := m.third
  have p5 : m.Loc 5 (-1,1) :=
    m.reflect_at p2 p9 p8 (by decide +kernel)
  have p3 : m.Loc 3 (0,2) :=
    m.reflect_at p8 p9 p5 (by decide +kernel)
  have p0 : m.Loc 0 (2,1) :=
    m.reflect_at p8 p3 p5 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨3,m.seen_colour p9 p0 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p2 p0 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p3 p0 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p5 p0 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p9 p3 (by decide +kernel)⟩

theorem chart09 (r : Realization 122115988471376466672088818294265858305) : Framed r := by
  let m := Model.start r 2 8 9 (by decide +kernel)
  have p2 : m.Loc 2 (0,0) := m.first
  have p8 : m.Loc 8 (1,0) := m.second
  have p9 : m.Loc 9 (0,1) := m.third
  have p5 : m.Loc 5 (-1,1) :=
    m.reflect_at p2 p9 p8 (by decide +kernel)
  have p3 : m.Loc 3 (0,2) :=
    m.reflect_at p8 p9 p5 (by decide +kernel)
  have p0 : m.Loc 0 (2,1) :=
    m.reflect_at p8 p3 p5 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨3,m.seen_colour p9 p0 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p2 p0 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p3 p0 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p5 p0 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p9 p3 (by decide +kernel)⟩

end Erdos132.ElevenAxialCharts
#print axioms Erdos132.ElevenAxialCharts.chart05
#print axioms Erdos132.ElevenAxialCharts.chart06
#print axioms Erdos132.ElevenAxialCharts.chart07
#print axioms Erdos132.ElevenAxialCharts.chart08
#print axioms Erdos132.ElevenAxialCharts.chart09
