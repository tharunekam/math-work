import ElevenAxialCharts

namespace Erdos132.ElevenAxialCharts

theorem chart15 (r : Realization 181740258296978472051999960974349344180) : Framed r := by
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

theorem chart16 (r : Realization 193376118554636333331951674084643187930) : Framed r := by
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
  · exact ⟨4,m.seen_colour p4 p2 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p9 p2 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p9 p6 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p6 p2 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p5 p2 (by decide +kernel)⟩

theorem chart17 (r : Realization 139204340382105168152341414074879516055) : Framed r := by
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
  · exact ⟨4,m.seen_colour p4 p2 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p9 p2 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p9 p6 (by decide +kernel)⟩
  · exact ⟨2,m.seen_colour p6 p2 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p5 p2 (by decide +kernel)⟩

theorem chart19 (r : Realization 206824499651988691961987585582048466680) : Framed r := by
  let m := Model.start r 0 4 10 (by decide +kernel)
  have p0 : m.Loc 0 (0,0) := m.first
  have p4 : m.Loc 4 (1,0) := m.second
  have p10 : m.Loc 10 (0,1) := m.third
  have p8 : m.Loc 8 (1,1) :=
    m.reflect_at p4 p10 p0 (by decide +kernel)
  have p1 : m.Loc 1 (-1,2) :=
    m.reflect_at p0 p10 p8 (by decide +kernel)
  have p3 : m.Loc 3 (0,3) :=
    m.reflect_at p8 p1 p0 (by decide +kernel)
  apply m.finish
  intro h
  fin_cases h
  · exact ⟨2,m.seen_colour p1 p3 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p4 p3 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p0 p3 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p10 p1 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p10 p3 (by decide +kernel)⟩

theorem chart20 (r : Realization 51840940859905866283400625743181279180) : Framed r := by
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
  · exact ⟨2,m.seen_colour p8 p0 (by decide +kernel)⟩
  · exact ⟨4,m.seen_colour p7 p0 (by decide +kernel)⟩
  · exact ⟨5,m.seen_colour p3 p0 (by decide +kernel)⟩
  · exact ⟨1,m.seen_colour p7 p8 (by decide +kernel)⟩
  · exact ⟨3,m.seen_colour p9 p0 (by decide +kernel)⟩

end Erdos132.ElevenAxialCharts
#print axioms Erdos132.ElevenAxialCharts.chart15
#print axioms Erdos132.ElevenAxialCharts.chart16
#print axioms Erdos132.ElevenAxialCharts.chart17
#print axioms Erdos132.ElevenAxialCharts.chart19
#print axioms Erdos132.ElevenAxialCharts.chart20
