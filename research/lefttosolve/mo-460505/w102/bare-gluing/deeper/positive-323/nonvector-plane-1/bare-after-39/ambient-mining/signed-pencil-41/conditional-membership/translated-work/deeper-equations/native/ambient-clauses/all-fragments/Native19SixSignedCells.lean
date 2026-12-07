import Native19Catalogue
import Native19Row2815
import Native19Row4225

namespace PlaneTranslateCertificate.JunctionFamily

/-- Under the original signed catalogue on native mark 19, the marked
incidences in four of the original fragments exclude two complete long orbits. -/
theorem native19_six_signed_cells {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (native : Native19Catalogue.Realizes D) (P : Nat → Plane)
    (p100_356 : I.member (P 100) 356) (p100_2164 : I.member (P 100) 2164)
    (p590_2145 : I.member (P 590) 2145)
    (link2815 : I.member (P 100) 244 ↔ I.member (P 590) 395)
    (out2815 : ¬ I.member (P 590) 739)
    (p28_0 : I.member (P 28) 0) (p28_2019 : I.member (P 28) 2019)
    (p28_1758 : I.member (P 28) 1758) (p155_0 : I.member (P 155) 0)
    (linkA : I.member (P 28) 2153 ↔ I.member (P 28) 584)
    (linkB : I.member (P 28) 748 ↔ I.member (P 155) 2019)
    (out4225 : ¬ I.member (P 155) 2153) :
    D 112 ≠ 1708 ∧ D 1329 ≠ 1708 ∧ D 1432 ≠ 1708 ∧
    D 112 ≠ 1148 ∧ D 1014 ≠ 1148 ∧ D 1117 ≠ 1148 := by
  have short := NativeBinary.native19_row2815_impossible I D C E (P 100) (P 590)
    p100_356 p100_2164 p590_2145 link2815 out2815
  have long := native19_row4225_impossible I D C E (P 28) (P 155)
    p28_0 p28_2019 p28_1758 p155_0 linkA linkB out4225
  obtain ⟨no1708,no1148⟩ := Native19Catalogue.excluded_native_totals D native short long
  refine ⟨no1708, ?_, ?_, no1148, ?_, ?_⟩
  · intro h
    exact no1708 (orbit_sides I D C E 1329 1432 1329 1708 112 1432 h (by decide)).1
  · intro h
    exact no1708 (orbit_sides I D C E 1432 1329 1432 1708 112 1329 h (by decide)).1
  · intro h
    exact no1148 (orbit_sides I D C E 1014 224 1014 1148 1117 112 h (by decide)).2
  · intro h
    exact no1148 (orbit_sides I D C E 1117 112 1117 1148 1014 112 h (by decide)).2

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.native19_six_signed_cells
