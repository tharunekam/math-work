import ElevenAxialCharts

namespace Erdos132.ElevenAxialCharts

theorem chart00 (r : Realization 58727103144623174460395020060637007650) : Framed r := by
  let m := Model.start r 5 9 10 (by decide +kernel)
  have p5 : m.Loc 5 (0,0) := m.first
  have p9 : m.Loc 9 (1,0) := m.second
  have p10 : m.Loc 10 (0,1) := m.third
  have p2 : m.Loc 2 (-1,1) :=
    m.reflect_at p5 p10 p9 (by decide +kernel)
  have p0 : m.Loc 0 (0,2) :=
    m.reflect_at p9 p10 p2 (by decide +kernel)
  have p1 : m.Loc 1 (2,1) :=
    m.reflect_at p9 p0 p2 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨2,m.seen_colour p0 p1 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p10 p0 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p10 p1 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p5 p1 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p2 p1 (by decide +kernel)⟩

theorem chart01 (r : Realization 80046932244944221469922699503996382650) : Framed r := by
  let m := Model.start r 6 9 10 (by decide +kernel)
  have p6 : m.Loc 6 (0,0) := m.first
  have p9 : m.Loc 9 (1,0) := m.second
  have p10 : m.Loc 10 (0,1) := m.third
  have p1 : m.Loc 1 (-1,1) :=
    m.reflect_at p6 p10 p9 (by decide +kernel)
  have p0 : m.Loc 0 (0,2) :=
    m.reflect_at p9 p10 p1 (by decide +kernel)
  have p2 : m.Loc 2 (2,1) :=
    m.reflect_at p9 p0 p1 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨2,m.seen_colour p0 p2 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p10 p0 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p10 p2 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p6 p2 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p1 p2 (by decide +kernel)⟩

theorem chart02 (r : Realization 68951813000825539064487213667814586525) : Framed r := by
  let m := Model.start r 2 7 8 (by decide +kernel)
  have p2 : m.Loc 2 (0,0) := m.first
  have p7 : m.Loc 7 (1,0) := m.second
  have p8 : m.Loc 8 (0,1) := m.third
  have p9 : m.Loc 9 (1,1) :=
    m.reflect_at p7 p8 p2 (by decide +kernel)
  have p0 : m.Loc 0 (-1,2) :=
    m.reflect_at p2 p8 p9 (by decide +kernel)
  have p1 : m.Loc 1 (0,3) :=
    m.reflect_at p9 p0 p2 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨2,m.seen_colour p0 p1 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p8 p0 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p7 p1 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p8 p1 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p2 p1 (by decide +kernel)⟩

theorem chart03 (r : Realization 179970568441280469128569363173429820900) : Framed r := by
  let m := Model.start r 2 7 8 (by decide +kernel)
  have p2 : m.Loc 2 (0,0) := m.first
  have p7 : m.Loc 7 (1,0) := m.second
  have p8 : m.Loc 8 (0,1) := m.third
  have p9 : m.Loc 9 (1,1) :=
    m.reflect_at p7 p8 p2 (by decide +kernel)
  have p0 : m.Loc 0 (-1,2) :=
    m.reflect_at p2 p8 p9 (by decide +kernel)
  have p1 : m.Loc 1 (0,3) :=
    m.reflect_at p9 p0 p2 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨2,m.seen_colour p0 p1 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p8 p0 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p7 p1 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p8 p1 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p2 p1 (by decide +kernel)⟩

theorem chart04 (r : Realization 263233902052378490187149099573036886505) : Framed r := by
  let m := Model.start r 1 2 8 (by decide +kernel)
  have p1 : m.Loc 1 (0,0) := m.first
  have p2 : m.Loc 2 (1,0) := m.second
  have p8 : m.Loc 8 (0,1) := m.third
  have p7 : m.Loc 7 (1,1) :=
    m.reflect_at p2 p8 p1 (by decide +kernel)
  have p6 : m.Loc 6 (-1,2) :=
    m.reflect_at p1 p8 p7 (by decide +kernel)
  have p4 : m.Loc 4 (0,3) :=
    m.reflect_at p7 p6 p1 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨4,m.seen_colour p2 p4 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p1 p4 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p8 p4 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p8 p6 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p6 p4 (by decide +kernel)⟩

end Erdos132.ElevenAxialCharts
#print axioms Erdos132.ElevenAxialCharts.chart00
#print axioms Erdos132.ElevenAxialCharts.chart01
#print axioms Erdos132.ElevenAxialCharts.chart02
#print axioms Erdos132.ElevenAxialCharts.chart03
#print axioms Erdos132.ElevenAxialCharts.chart04
