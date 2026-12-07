import ElevenAxialCharts

namespace Erdos132.ElevenAxialCharts

theorem chart26 (r : Realization 218380892801699156580658215940505232930) : Framed r := by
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

theorem chart27 (r : Realization 70284132391539245302404110226388946680) : Framed r := by
  let m := Model.start r 0 2 10 (by decide +kernel)
  have p0 : m.Loc 0 (0,0) := m.first
  have p2 : m.Loc 2 (1,0) := m.second
  have p10 : m.Loc 10 (0,1) := m.third
  have p4 : m.Loc 4 (1,1) :=
    m.reflect_at p2 p10 p0 (by decide +kernel)
  have p8 : m.Loc 8 (-1,2) :=
    m.reflect_at p0 p10 p4 (by decide +kernel)
  have p5 : m.Loc 5 (0,3) :=
    m.reflect_at p4 p8 p0 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨3,m.seen_colour p10 p5 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p10 p8 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p2 p5 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p8 p5 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p0 p5 (by decide +kernel)⟩

theorem chart28 (r : Realization 179970625877691043002332386288400665430) : Framed r := by
  let m := Model.start r 1 3 8 (by decide +kernel)
  have p1 : m.Loc 1 (0,0) := m.first
  have p3 : m.Loc 3 (1,0) := m.second
  have p8 : m.Loc 8 (0,1) := m.third
  have p7 : m.Loc 7 (1,1) :=
    m.reflect_at p3 p8 p1 (by decide +kernel)
  have p9 : m.Loc 9 (0,2) :=
    m.reflect_at p8 p7 p3 (by decide +kernel)
  have p5 : m.Loc 5 (1,2) :=
    m.reflect_at p7 p9 p8 (by decide +kernel)
  have p6 : m.Loc 6 (0,3) :=
    m.reflect_at p9 p5 p7 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨3,m.seen_colour p8 p6 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p5 p6 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p3 p6 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p7 p6 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p1 p6 (by decide +kernel)⟩

theorem chart29 (r : Realization 188726818197878070062991864621010524805) : Framed r := by
  let m := Model.start r 0 5 8 (by decide +kernel)
  have p0 : m.Loc 0 (0,0) := m.first
  have p5 : m.Loc 5 (1,0) := m.second
  have p8 : m.Loc 8 (0,1) := m.third
  have p9 : m.Loc 9 (1,1) :=
    m.reflect_at p5 p8 p0 (by decide +kernel)
  have p2 : m.Loc 2 (-1,2) :=
    m.reflect_at p0 p8 p9 (by decide +kernel)
  have p1 : m.Loc 1 (0,3) :=
    m.reflect_at p9 p2 p0 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨5,m.seen_colour p0 p1 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p2 p1 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p5 p1 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p8 p1 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p8 p2 (by decide +kernel)⟩

theorem chart30 (r : Realization 220704788340057238823768376767010524805) : Framed r := by
  let m := Model.start r 0 5 8 (by decide +kernel)
  have p0 : m.Loc 0 (0,0) := m.first
  have p5 : m.Loc 5 (1,0) := m.second
  have p8 : m.Loc 8 (0,1) := m.third
  have p9 : m.Loc 9 (1,1) :=
    m.reflect_at p5 p8 p0 (by decide +kernel)
  have p2 : m.Loc 2 (-1,2) :=
    m.reflect_at p0 p8 p9 (by decide +kernel)
  have p1 : m.Loc 1 (0,3) :=
    m.reflect_at p9 p2 p0 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨5,m.seen_colour p0 p1 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p2 p1 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p5 p1 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p8 p1 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p8 p2 (by decide +kernel)⟩

end Erdos132.ElevenAxialCharts
#print axioms Erdos132.ElevenAxialCharts.chart26
#print axioms Erdos132.ElevenAxialCharts.chart27
#print axioms Erdos132.ElevenAxialCharts.chart28
#print axioms Erdos132.ElevenAxialCharts.chart29
#print axioms Erdos132.ElevenAxialCharts.chart30
