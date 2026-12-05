import FinitePalettes

namespace Erickson.Homogeneous

/-- An elimination rule for the nineteen stored rows, in their actual order. -/
theorem table_of_explicit (Q : Nat → Nat → Prop)
    (h11 : Q 11 6)
    (h12 : Q 12 6)
    (h13 : Q 13 7)
    (h14 : Q 14 8)
    (h20 : Q 20 10)
    (h22 : Q 22 11)
    (h23 : Q 23 12)
    (h24 : Q 24 12)
    (h35 : Q 35 18)
    (h48 : Q 48 24)
    (h60 : Q 60 30)
    (h61 : Q 61 31)
    (h74 : Q 74 38)
    (h109 : Q 109 55)
    (h110 : Q 110 56)
    (h168 : Q 168 84)
    (h180 : Q 180 90)
    (h181 : Q 181 91)
    (h420 : Q 420 210) :
    ∀ j : Fin 19, let w := OMA.EricksonBoundary.homogeneousCases[j.val]!
      Q w.c w.m := by
  refine Fin.cases h11 ?_
  refine Fin.cases h12 ?_
  refine Fin.cases h13 ?_
  refine Fin.cases h14 ?_
  refine Fin.cases h20 ?_
  refine Fin.cases h22 ?_
  refine Fin.cases h23 ?_
  refine Fin.cases h24 ?_
  refine Fin.cases h35 ?_
  refine Fin.cases h48 ?_
  refine Fin.cases h60 ?_
  refine Fin.cases h61 ?_
  refine Fin.cases h74 ?_
  refine Fin.cases h109 ?_
  refine Fin.cases h110 ?_
  refine Fin.cases h168 ?_
  refine Fin.cases h180 ?_
  refine Fin.cases h181 ?_
  refine Fin.cases h420 ?_
  exact fun j => j.elim0

end Erickson.Homogeneous
