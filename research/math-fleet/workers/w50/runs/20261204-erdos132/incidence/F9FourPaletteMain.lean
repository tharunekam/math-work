import F9FourPaletteShard0
import F9FourPaletteShard1
import F9FourPaletteShard2
import F9FourPaletteShard3
import F9FourPaletteShard4
import F9FourPaletteShard5
import F9FourPaletteShard6

namespace W50.F9FourPalette
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def catalogue : Fin 70 → Finset (Fin 9) :=
  ![{1,2,3,4},
    {1,2,3,5},
    {1,2,3,6},
    {1,2,3,7},
    {1,2,3,8},
    {1,2,4,5},
    {1,2,4,6},
    {1,2,4,7},
    {1,2,4,8},
    {1,2,5,6},
    {1,2,5,7},
    {1,2,5,8},
    {1,2,6,7},
    {1,2,6,8},
    {1,2,7,8},
    {1,3,4,5},
    {1,3,4,6},
    {1,3,4,7},
    {1,3,4,8},
    {1,3,5,6},
    {1,3,5,7},
    {1,3,5,8},
    {1,3,6,7},
    {1,3,6,8},
    {1,3,7,8},
    {1,4,5,6},
    {1,4,5,7},
    {1,4,5,8},
    {1,4,6,7},
    {1,4,6,8},
    {1,4,7,8},
    {1,5,6,7},
    {1,5,6,8},
    {1,5,7,8},
    {1,6,7,8},
    {2,3,4,5},
    {2,3,4,6},
    {2,3,4,7},
    {2,3,4,8},
    {2,3,5,6},
    {2,3,5,7},
    {2,3,5,8},
    {2,3,6,7},
    {2,3,6,8},
    {2,3,7,8},
    {2,4,5,6},
    {2,4,5,7},
    {2,4,5,8},
    {2,4,6,7},
    {2,4,6,8},
    {2,4,7,8},
    {2,5,6,7},
    {2,5,6,8},
    {2,5,7,8},
    {2,6,7,8},
    {3,4,5,6},
    {3,4,5,7},
    {3,4,5,8},
    {3,4,6,7},
    {3,4,6,8},
    {3,4,7,8},
    {3,5,6,7},
    {3,5,6,8},
    {3,5,7,8},
    {3,6,7,8},
    {4,5,6,7},
    {4,5,6,8},
    {4,5,7,8},
    {4,6,7,8},
    {5,6,7,8}]

theorem cover : ∀ P : Finset (Fin 9), 0∉P → P.card≤4 → ∃ i : Fin 70, P⊆catalogue i := by decide

theorem catalog_bound (i : Fin 70) (A : Finset Point) (hA : IsPalette A (catalogue i)) :
    A.card ≤ 9 := by
  fin_cases i
  · exact palette0 A hA
  · exact palette1 A hA
  · exact palette2 A hA
  · exact palette3 A hA
  · exact palette4 A hA
  · exact palette5 A hA
  · exact palette6 A hA
  · exact palette7 A hA
  · exact palette8 A hA
  · exact palette9 A hA
  · exact palette10 A hA
  · exact palette11 A hA
  · exact palette12 A hA
  · exact palette13 A hA
  · exact palette14 A hA
  · exact palette15 A hA
  · exact palette16 A hA
  · exact palette17 A hA
  · exact palette18 A hA
  · exact palette19 A hA
  · exact palette20 A hA
  · exact palette21 A hA
  · exact palette22 A hA
  · exact palette23 A hA
  · exact palette24 A hA
  · exact palette25 A hA
  · exact palette26 A hA
  · exact palette27 A hA
  · exact palette28 A hA
  · exact palette29 A hA
  · exact palette30 A hA
  · exact palette31 A hA
  · exact palette32 A hA
  · exact palette33 A hA
  · exact palette34 A hA
  · exact palette35 A hA
  · exact palette36 A hA
  · exact palette37 A hA
  · exact palette38 A hA
  · exact palette39 A hA
  · exact palette40 A hA
  · exact palette41 A hA
  · exact palette42 A hA
  · exact palette43 A hA
  · exact palette44 A hA
  · exact palette45 A hA
  · exact palette46 A hA
  · exact palette47 A hA
  · exact palette48 A hA
  · exact palette49 A hA
  · exact palette50 A hA
  · exact palette51 A hA
  · exact palette52 A hA
  · exact palette53 A hA
  · exact palette54 A hA
  · exact palette55 A hA
  · exact palette56 A hA
  · exact palette57 A hA
  · exact palette58 A hA
  · exact palette59 A hA
  · exact palette60 A hA
  · exact palette61 A hA
  · exact palette62 A hA
  · exact palette63 A hA
  · exact palette64 A hA
  · exact palette65 A hA
  · exact palette66 A hA
  · exact palette67 A hA
  · exact palette68 A hA
  · exact palette69 A hA

theorem four_palette_bound (A : Finset Point) (P : Finset (Fin 9))
    (h0 : 0∉P) (hp : P.card≤4) (hA : IsPalette A P) : A.card≤9 := by
  obtain ⟨i,hi⟩ := cover P h0 hp
  apply catalog_bound i A
  intro a ha b hb hab
  exact hi (hA a ha b hb hab)

end W50.F9FourPalette

#print axioms W50.F9FourPalette.cover
#print axioms W50.F9FourPalette.catalog_bound
#print axioms W50.F9FourPalette.four_palette_bound
