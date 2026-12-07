import ElevenAxialCharts

namespace Erdos132.ElevenAxialCharts

theorem tenChart116 (r : Configuration 10 7109836893468419047843570057180) : Framed r := by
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
  · exact ⟨1,m.seen_colour p7 p8 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p1 p5 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p1 p7 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p1 p8 (by decide +kernel)⟩

theorem tenChart131 (r : Configuration 10 7123812307963291088691452859805) : Framed r := by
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
  · exact ⟨1,m.seen_colour p4 p8 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p0 p3 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p3 p4 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p3 p8 (by decide +kernel)⟩

theorem tenChart133 (r : Configuration 10 13992651675531347162362094359805) : Framed r := by
  let m := Model.start r 4 8 9 (by decide +kernel)
  have p4 : m.Loc 4 (0,0) := m.first
  have p8 : m.Loc 8 (1,0) := m.second
  have p9 : m.Loc 9 (0,1) := m.third
  have p5 : m.Loc 5 (-1,1) :=
    m.reflect_at p4 p9 p8 (by decide +kernel)
  have p6 : m.Loc 6 (0,2) :=
    m.reflect_at p8 p9 p5 (by decide +kernel)
  have p2 : m.Loc 2 (2,1) :=
    m.reflect_at p8 p6 p5 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨4,m.seen_colour p2 p4 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p2 p9 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p6 p9 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p2 p6 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p2 p5 (by decide +kernel)⟩

theorem tenChart145 (r : Configuration 10 21356324308204123328883987919805) : Framed r := by
  let m := Model.start r 1 5 9 (by decide +kernel)
  have p1 : m.Loc 1 (0,0) := m.first
  have p5 : m.Loc 5 (1,0) := m.second
  have p9 : m.Loc 9 (0,1) := m.third
  have p3 : m.Loc 3 (1,1) :=
    m.reflect_at p5 p9 p1 (by decide +kernel)
  have p7 : m.Loc 7 (0,2) :=
    m.reflect_at p9 p3 p5 (by decide +kernel)
  have p8 : m.Loc 8 (-1,2) :=
    m.reflect_at p1 p9 p3 (by decide +kernel)
  have p0 : m.Loc 0 (-2,1) :=
    m.reflect_at p1 p8 p3 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨2,m.seen_colour p0 p8 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p0 p7 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p0 p3 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p8 p9 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p0 p9 (by decide +kernel)⟩

theorem tenChart146 (r : Configuration 10 28417745237134253521866033388555) : Framed r := by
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
  · exact ⟨3,m.seen_colour p5 p8 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p2 p5 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p5 p6 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p1 p5 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p6 p8 (by decide +kernel)⟩

end Erdos132.ElevenAxialCharts
#print axioms Erdos132.ElevenAxialCharts.tenChart116
#print axioms Erdos132.ElevenAxialCharts.tenChart131
#print axioms Erdos132.ElevenAxialCharts.tenChart133
#print axioms Erdos132.ElevenAxialCharts.tenChart145
#print axioms Erdos132.ElevenAxialCharts.tenChart146
