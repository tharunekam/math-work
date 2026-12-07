import ElevenAxialCharts

namespace Erdos132.ElevenAxialCharts

theorem tenChart23 (r : Configuration 10 21554424119877811190690109192775) : Framed r := by
  let m := Model.start r 0 5 7 (by decide +kernel)
  have p0 : m.Loc 0 (0,0) := m.first
  have p5 : m.Loc 5 (1,0) := m.second
  have p7 : m.Loc 7 (0,1) := m.third
  have p9 : m.Loc 9 (1,1) :=
    m.reflect_at p5 p7 p0 (by decide +kernel)
  have p3 : m.Loc 3 (0,2) :=
    m.reflect_at p7 p9 p5 (by decide +kernel)
  have p4 : m.Loc 4 (2,1) :=
    m.reflect_at p5 p9 p3 (by decide +kernel)
  have p2 : m.Loc 2 (0,3) :=
    m.reflect_at p3 p4 p7 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨5,m.seen_colour p0 p2 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p2 p4 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p2 p5 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p2 p3 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p2 p9 (by decide +kernel)⟩

theorem tenChart24 (r : Configuration 10 7096286054349068021499431774025) : Framed r := by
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
  · exact ⟨2,m.seen_colour p1 p9 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p0 p8 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p1 p7 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p1 p8 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p1 p2 (by decide +kernel)⟩

theorem tenChart48 (r : Configuration 10 21318159181427892877623347433380) : Framed r := by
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
  · exact ⟨3,m.seen_colour p4 p8 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p6 p8 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p4 p6 (by decide +kernel)⟩

theorem tenChart77 (r : Configuration 10 4585921428728886672807779211305) : Framed r := by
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
  · exact ⟨1,m.seen_colour p8 p9 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p0 p2 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p0 p6 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p0 p8 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p0 p9 (by decide +kernel)⟩

theorem tenChart108 (r : Configuration 10 28330546975986062133928627186430) : Framed r := by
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
  · exact ⟨3,m.seen_colour p0 p9 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p0 p2 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p0 p3 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p0 p5 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p3 p9 (by decide +kernel)⟩

end Erdos132.ElevenAxialCharts
#print axioms Erdos132.ElevenAxialCharts.tenChart23
#print axioms Erdos132.ElevenAxialCharts.tenChart24
#print axioms Erdos132.ElevenAxialCharts.tenChart48
#print axioms Erdos132.ElevenAxialCharts.tenChart77
#print axioms Erdos132.ElevenAxialCharts.tenChart108
