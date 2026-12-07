import FourEdgeCase02
import FourEdgeCase04

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def labelled070 : Chart :=
  [[0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 0, 3, 3, 3, 1, 0],
   [0, 0, 0, 1, 0, 2, 1, 1, 2, 3, 0, 0],
   [0, 0, 1, 0, 2, 0, 1, 4, 3, 2, 3, 2],
   [0, 1, 0, 2, 0, 1, 3, 0, 0, 2, 1, 2],
   [0, 1, 2, 0, 1, 0, 3, 3, 2, 0, 4, 3],
   [2, 0, 1, 1, 3, 3, 0, 5, 5, 4, 2, 0],
   [2, 3, 1, 4, 0, 3, 5, 0, 0, 3, 2, 3],
   [1, 3, 2, 3, 0, 2, 5, 0, 0, 1, 3, 4],
   [1, 3, 3, 2, 2, 0, 4, 3, 1, 0, 5, 5],
   [2, 1, 0, 3, 1, 4, 2, 2, 3, 5, 0, 0],
   [1, 0, 0, 2, 2, 3, 0, 3, 4, 5, 0, 0]]

theorem noLabelled070 : Impossible labelled070 := by
  let site : Site → Site := ![1, 2, 0, 11, 3, 6, 4, 10, 5, 7, 8, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled071 : Chart :=
  [[0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 0, 3, 3, 3, 1, 0],
   [0, 0, 0, 1, 0, 2, 1, 4, 3, 2, 3, 2],
   [0, 0, 1, 0, 2, 0, 1, 1, 2, 3, 0, 0],
   [0, 1, 0, 2, 0, 1, 3, 3, 2, 0, 4, 3],
   [0, 1, 2, 0, 1, 0, 3, 0, 0, 2, 1, 2],
   [2, 0, 1, 1, 3, 3, 0, 5, 5, 4, 2, 0],
   [2, 3, 4, 1, 3, 0, 5, 0, 0, 3, 2, 3],
   [1, 3, 3, 2, 2, 0, 5, 0, 0, 1, 3, 4],
   [1, 3, 2, 3, 0, 2, 4, 3, 1, 0, 5, 5],
   [2, 1, 3, 0, 4, 1, 2, 2, 3, 5, 0, 0],
   [1, 0, 2, 0, 3, 2, 0, 3, 4, 5, 0, 0]]

theorem noLabelled071 : Impossible labelled071 := by
  let site : Site → Site := ![1, 3, 0, 11, 2, 6, 5, 10, 4, 7, 8, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled072 : Chart :=
  [[0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 0, 4, 4, 4, 1, 0],
   [0, 0, 0, 1, 0, 2, 1, 1, 2, 4, 0, 0],
   [0, 0, 1, 0, 2, 0, 1, 3, 4, 2, 4, 2],
   [0, 1, 0, 2, 0, 1, 4, 0, 0, 2, 1, 2],
   [0, 1, 2, 0, 1, 0, 4, 4, 2, 0, 3, 4],
   [2, 0, 1, 1, 4, 4, 0, 5, 5, 3, 2, 0],
   [2, 4, 1, 3, 0, 4, 5, 0, 0, 4, 2, 4],
   [1, 4, 2, 4, 0, 2, 5, 0, 0, 1, 4, 3],
   [1, 4, 4, 2, 2, 0, 3, 4, 1, 0, 5, 5],
   [2, 1, 0, 4, 1, 3, 2, 2, 4, 5, 0, 0],
   [1, 0, 0, 2, 2, 4, 0, 4, 3, 5, 0, 0]]

theorem noLabelled072 : Impossible labelled072 := by
  let site : Site → Site := ![1, 2, 0, 11, 3, 6, 4, 10, 5, 7, 8, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled073 : Chart :=
  [[0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 0, 4, 4, 4, 1, 0],
   [0, 0, 0, 1, 0, 2, 1, 3, 4, 2, 4, 2],
   [0, 0, 1, 0, 2, 0, 1, 1, 2, 4, 0, 0],
   [0, 1, 0, 2, 0, 1, 4, 4, 2, 0, 3, 4],
   [0, 1, 2, 0, 1, 0, 4, 0, 0, 2, 1, 2],
   [2, 0, 1, 1, 4, 4, 0, 5, 5, 3, 2, 0],
   [2, 4, 3, 1, 4, 0, 5, 0, 0, 4, 2, 4],
   [1, 4, 4, 2, 2, 0, 5, 0, 0, 1, 4, 3],
   [1, 4, 2, 4, 0, 2, 3, 4, 1, 0, 5, 5],
   [2, 1, 4, 0, 3, 1, 2, 2, 4, 5, 0, 0],
   [1, 0, 2, 0, 4, 2, 0, 4, 3, 5, 0, 0]]

theorem noLabelled073 : Impossible labelled073 := by
  let site : Site → Site := ![1, 3, 0, 11, 2, 6, 5, 10, 4, 7, 8, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled074 : Chart :=
  [[0, 0, 0, 0, 1, 2, 1, 1, 2, 3, 0, 0],
   [0, 0, 0, 0, 2, 1, 3, 0, 0, 1, 1, 2],
   [0, 0, 0, 1, 0, 0, 2, 2, 1, 2, 2, 1],
   [0, 0, 1, 0, 3, 3, 3, 0, 1, 3, 0, 1],
   [1, 2, 0, 3, 0, 0, 1, 4, 3, 3, 3, 2],
   [2, 1, 0, 3, 0, 0, 3, 3, 2, 1, 4, 3],
   [1, 3, 2, 3, 1, 3, 0, 5, 5, 4, 2, 0],
   [1, 0, 2, 0, 4, 3, 5, 0, 0, 2, 2, 3],
   [2, 0, 1, 1, 3, 2, 5, 0, 0, 0, 3, 4],
   [3, 1, 2, 3, 3, 1, 4, 2, 0, 0, 5, 5],
   [0, 1, 2, 0, 3, 4, 2, 2, 3, 5, 0, 0],
   [0, 2, 1, 1, 2, 3, 0, 3, 4, 5, 0, 0]]

theorem noLabelled074 : Impossible labelled074 := by
  let site : Site → Site := ![0, 3, 1, 10, 2, 11, 7, 4, 6, 8, 5, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart04) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude04

def labelled075 : Chart :=
  [[0, 0, 0, 0, 1, 2, 1, 1, 2, 3, 0, 0],
   [0, 0, 0, 0, 2, 1, 3, 0, 0, 1, 2, 1],
   [0, 0, 0, 1, 0, 0, 2, 2, 1, 2, 1, 2],
   [0, 0, 1, 0, 3, 3, 3, 0, 1, 3, 1, 0],
   [1, 2, 0, 3, 0, 0, 1, 4, 3, 3, 2, 3],
   [2, 1, 0, 3, 0, 0, 3, 3, 2, 1, 3, 4],
   [1, 3, 2, 3, 1, 3, 0, 5, 5, 4, 0, 2],
   [1, 0, 2, 0, 4, 3, 5, 0, 0, 2, 3, 2],
   [2, 0, 1, 1, 3, 2, 5, 0, 0, 0, 4, 3],
   [3, 1, 2, 3, 3, 1, 4, 2, 0, 0, 5, 5],
   [0, 2, 1, 1, 2, 3, 0, 3, 4, 5, 0, 0],
   [0, 1, 2, 0, 3, 4, 2, 2, 3, 5, 0, 0]]

theorem noLabelled075 : Impossible labelled075 := by
  let site : Site → Site := ![0, 3, 1, 11, 2, 10, 7, 4, 6, 8, 5, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart04) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude04

def labelled076 : Chart :=
  [[0, 0, 0, 0, 1, 2, 1, 2, 1, 3, 0, 0],
   [0, 0, 0, 0, 2, 1, 3, 0, 0, 1, 1, 2],
   [0, 0, 0, 1, 0, 0, 2, 1, 2, 2, 2, 1],
   [0, 0, 1, 0, 3, 3, 3, 1, 0, 3, 0, 1],
   [1, 2, 0, 3, 0, 0, 1, 3, 4, 3, 3, 2],
   [2, 1, 0, 3, 0, 0, 3, 2, 3, 1, 4, 3],
   [1, 3, 2, 3, 1, 3, 0, 5, 5, 4, 2, 0],
   [2, 0, 1, 1, 3, 2, 5, 0, 0, 0, 3, 4],
   [1, 0, 2, 0, 4, 3, 5, 0, 0, 2, 2, 3],
   [3, 1, 2, 3, 3, 1, 4, 0, 2, 0, 5, 5],
   [0, 1, 2, 0, 3, 4, 2, 3, 2, 5, 0, 0],
   [0, 2, 1, 1, 2, 3, 0, 4, 3, 5, 0, 0]]

theorem noLabelled076 : Impossible labelled076 := by
  let site : Site → Site := ![0, 3, 1, 10, 2, 11, 8, 4, 6, 7, 5, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart04) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude04

def labelled077 : Chart :=
  [[0, 0, 0, 0, 1, 2, 1, 2, 1, 3, 0, 0],
   [0, 0, 0, 0, 2, 1, 3, 0, 0, 1, 2, 1],
   [0, 0, 0, 1, 0, 0, 2, 1, 2, 2, 1, 2],
   [0, 0, 1, 0, 3, 3, 3, 1, 0, 3, 1, 0],
   [1, 2, 0, 3, 0, 0, 1, 3, 4, 3, 2, 3],
   [2, 1, 0, 3, 0, 0, 3, 2, 3, 1, 3, 4],
   [1, 3, 2, 3, 1, 3, 0, 5, 5, 4, 0, 2],
   [2, 0, 1, 1, 3, 2, 5, 0, 0, 0, 4, 3],
   [1, 0, 2, 0, 4, 3, 5, 0, 0, 2, 3, 2],
   [3, 1, 2, 3, 3, 1, 4, 0, 2, 0, 5, 5],
   [0, 2, 1, 1, 2, 3, 0, 4, 3, 5, 0, 0],
   [0, 1, 2, 0, 3, 4, 2, 3, 2, 5, 0, 0]]

theorem noLabelled077 : Impossible labelled077 := by
  let site : Site → Site := ![0, 3, 1, 11, 2, 10, 8, 4, 6, 7, 5, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart04) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude04

def labelled078 : Chart :=
  [[0, 0, 0, 0, 1, 2, 3, 0, 0, 1, 1, 2],
   [0, 0, 0, 0, 2, 1, 1, 1, 2, 3, 0, 0],
   [0, 0, 0, 1, 0, 0, 2, 2, 1, 2, 2, 1],
   [0, 0, 1, 0, 3, 3, 3, 0, 1, 3, 0, 1],
   [1, 2, 0, 3, 0, 0, 3, 3, 2, 1, 4, 3],
   [2, 1, 0, 3, 0, 0, 1, 4, 3, 3, 3, 2],
   [3, 1, 2, 3, 3, 1, 0, 5, 5, 4, 2, 0],
   [0, 1, 2, 0, 3, 4, 5, 0, 0, 2, 2, 3],
   [0, 2, 1, 1, 2, 3, 5, 0, 0, 0, 3, 4],
   [1, 3, 2, 3, 1, 3, 4, 2, 0, 0, 5, 5],
   [1, 0, 2, 0, 4, 3, 2, 2, 3, 5, 0, 0],
   [2, 0, 1, 1, 3, 2, 0, 3, 4, 5, 0, 0]]

theorem noLabelled078 : Impossible labelled078 := by
  let site : Site → Site := ![0, 3, 1, 7, 2, 8, 10, 4, 9, 11, 5, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart04) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude04

def labelled079 : Chart :=
  [[0, 0, 0, 0, 1, 2, 3, 0, 0, 1, 1, 2],
   [0, 0, 0, 0, 2, 1, 1, 2, 1, 3, 0, 0],
   [0, 0, 0, 1, 0, 0, 2, 1, 2, 2, 2, 1],
   [0, 0, 1, 0, 3, 3, 3, 1, 0, 3, 0, 1],
   [1, 2, 0, 3, 0, 0, 3, 2, 3, 1, 4, 3],
   [2, 1, 0, 3, 0, 0, 1, 3, 4, 3, 3, 2],
   [3, 1, 2, 3, 3, 1, 0, 5, 5, 4, 2, 0],
   [0, 2, 1, 1, 2, 3, 5, 0, 0, 0, 3, 4],
   [0, 1, 2, 0, 3, 4, 5, 0, 0, 2, 2, 3],
   [1, 3, 2, 3, 1, 3, 4, 0, 2, 0, 5, 5],
   [1, 0, 2, 0, 4, 3, 2, 3, 2, 5, 0, 0],
   [2, 0, 1, 1, 3, 2, 0, 4, 3, 5, 0, 0]]

theorem noLabelled079 : Impossible labelled079 := by
  let site : Site → Site := ![0, 3, 1, 8, 2, 7, 10, 4, 9, 11, 5, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart04) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude04

end Erdos132.FourEdgeObstructions
