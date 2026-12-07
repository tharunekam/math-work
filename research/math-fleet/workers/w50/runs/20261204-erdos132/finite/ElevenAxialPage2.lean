import ElevenAxialCharts

namespace Erdos132.ElevenAxialCharts

theorem chart10 (r : Realization 258571001692607572216772355611894275930) : Framed r := by
  let m := Model.start r 1 3 9 (by decide +kernel)
  have p1 : m.Loc 1 (0,0) := m.first
  have p3 : m.Loc 3 (1,0) := m.second
  have p9 : m.Loc 9 (0,1) := m.third
  have p4 : m.Loc 4 (-1,1) :=
    m.reflect_at p1 p9 p3 (by decide +kernel)
  have p6 : m.Loc 6 (-1,2) :=
    m.reflect_at p9 p4 p1 (by decide +kernel)
  have p7 : m.Loc 7 (1,1) :=
    m.reflect_at p1 p9 p6 (by decide +kernel)
  have p0 : m.Loc 0 (0,3) :=
    m.reflect_at p6 p7 p1 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨5,m.seen_colour p1 p0 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p4 p6 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p4 p0 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p7 p0 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p4 p7 (by decide +kernel)⟩

theorem chart11 (r : Realization 258130470875321577216171540792558338430) : Framed r := by
  let m := Model.start r 0 2 8 (by decide +kernel)
  have p0 : m.Loc 0 (0,0) := m.first
  have p2 : m.Loc 2 (1,0) := m.second
  have p8 : m.Loc 8 (0,1) := m.third
  have p5 : m.Loc 5 (-1,1) :=
    m.reflect_at p0 p8 p2 (by decide +kernel)
  have p6 : m.Loc 6 (-1,2) :=
    m.reflect_at p8 p5 p0 (by decide +kernel)
  have p7 : m.Loc 7 (1,1) :=
    m.reflect_at p0 p8 p6 (by decide +kernel)
  have p1 : m.Loc 1 (0,3) :=
    m.reflect_at p6 p7 p0 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨5,m.seen_colour p0 p1 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p5 p6 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p5 p1 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p7 p1 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p5 p7 (by decide +kernel)⟩

theorem chart12 (r : Realization 214162092072647336782001779134839588430) : Framed r := by
  let m := Model.start r 0 2 8 (by decide +kernel)
  have p0 : m.Loc 0 (0,0) := m.first
  have p2 : m.Loc 2 (1,0) := m.second
  have p8 : m.Loc 8 (0,1) := m.third
  have p5 : m.Loc 5 (-1,1) :=
    m.reflect_at p0 p8 p2 (by decide +kernel)
  have p6 : m.Loc 6 (-1,2) :=
    m.reflect_at p8 p5 p0 (by decide +kernel)
  have p7 : m.Loc 7 (1,1) :=
    m.reflect_at p0 p8 p6 (by decide +kernel)
  have p1 : m.Loc 1 (0,3) :=
    m.reflect_at p6 p7 p0 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨5,m.seen_colour p0 p1 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p5 p6 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p5 p1 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p7 p1 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p5 p7 (by decide +kernel)⟩

theorem chart13 (r : Realization 213721538525269289417051599081128650930) : Framed r := by
  let m := Model.start r 0 2 8 (by decide +kernel)
  have p0 : m.Loc 0 (0,0) := m.first
  have p2 : m.Loc 2 (1,0) := m.second
  have p8 : m.Loc 8 (0,1) := m.third
  have p5 : m.Loc 5 (-1,1) :=
    m.reflect_at p0 p8 p2 (by decide +kernel)
  have p6 : m.Loc 6 (-1,2) :=
    m.reflect_at p8 p5 p0 (by decide +kernel)
  have p7 : m.Loc 7 (1,1) :=
    m.reflect_at p0 p8 p6 (by decide +kernel)
  have p1 : m.Loc 1 (0,3) :=
    m.reflect_at p6 p7 p0 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨5,m.seen_colour p0 p1 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p5 p6 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p5 p1 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p7 p1 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p5 p7 (by decide +kernel)⟩

theorem chart14 (r : Realization 258134249161722881967804820135732156680) : Framed r := by
  let m := Model.start r 0 2 8 (by decide +kernel)
  have p0 : m.Loc 0 (0,0) := m.first
  have p2 : m.Loc 2 (1,0) := m.second
  have p8 : m.Loc 8 (0,1) := m.third
  have p7 : m.Loc 7 (1,1) :=
    m.reflect_at p2 p8 p0 (by decide +kernel)
  have p4 : m.Loc 4 (-1,2) :=
    m.reflect_at p0 p8 p7 (by decide +kernel)
  have p3 : m.Loc 3 (0,3) :=
    m.reflect_at p7 p4 p0 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨4,m.seen_colour p2 p3 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p8 p4 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p0 p3 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p4 p3 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p8 p3 (by decide +kernel)⟩

end Erdos132.ElevenAxialCharts
#print axioms Erdos132.ElevenAxialCharts.chart10
#print axioms Erdos132.ElevenAxialCharts.chart11
#print axioms Erdos132.ElevenAxialCharts.chart12
#print axioms Erdos132.ElevenAxialCharts.chart13
#print axioms Erdos132.ElevenAxialCharts.chart14
