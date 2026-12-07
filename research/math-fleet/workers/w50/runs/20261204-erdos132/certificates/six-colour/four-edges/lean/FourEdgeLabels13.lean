import FourEdgeCase07
import FourEdgeCase18
import FourEdgeCase24
import FourEdgeCase27
import FourEdgeCase36
import FourEdgeCase46
import FourEdgeCase48
import FourEdgeCase64

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def labelled130 : Chart :=
  [[0, 0, 0, 1, 3, 2, 2, 4, 1, 3, 2, 4],
   [0, 0, 1, 0, 3, 4, 4, 2, 2, 4, 1, 3],
   [0, 1, 0, 2, 4, 1, 1, 3, 0, 3, 4, 2],
   [1, 0, 2, 0, 4, 3, 3, 1, 4, 2, 0, 3],
   [3, 3, 4, 4, 0, 1, 1, 1, 2, 0, 2, 0],
   [2, 4, 1, 3, 1, 0, 5, 5, 0, 2, 3, 0],
   [2, 4, 1, 3, 1, 5, 0, 4, 0, 2, 3, 0],
   [4, 2, 3, 1, 1, 5, 4, 0, 3, 0, 0, 2],
   [1, 2, 0, 4, 2, 0, 0, 3, 0, 5, 3, 1],
   [3, 4, 3, 2, 0, 2, 2, 0, 5, 0, 1, 1],
   [2, 1, 4, 0, 2, 3, 3, 0, 3, 1, 0, 5],
   [4, 3, 2, 3, 0, 0, 0, 2, 1, 1, 5, 0]]

theorem noLabelled130 : Impossible labelled130 := by
  let site : Site → Site := ![10, 8, 5, 6, 7, 3, 11, 2, 9, 1, 0, 4]
  let hue : Fin 6 → Fin 6 := ![3, 0, 5, 4, 1, 2]
  apply impossible_of_relabelling (new := chart18) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude18

def labelled131 : Chart :=
  [[0, 0, 0, 1, 3, 3, 1, 3, 2, 4, 2, 4],
   [0, 0, 1, 0, 3, 4, 2, 4, 1, 3, 4, 2],
   [0, 1, 0, 2, 4, 3, 0, 3, 4, 2, 1, 3],
   [1, 0, 2, 0, 4, 2, 4, 2, 0, 3, 3, 1],
   [3, 3, 4, 4, 0, 0, 2, 0, 2, 0, 1, 1],
   [3, 4, 3, 2, 0, 0, 5, 5, 1, 1, 2, 0],
   [1, 2, 0, 4, 2, 5, 0, 4, 3, 1, 0, 3],
   [3, 4, 3, 2, 0, 5, 4, 0, 1, 1, 2, 0],
   [2, 1, 4, 0, 2, 1, 3, 1, 0, 5, 3, 0],
   [4, 3, 2, 3, 0, 1, 1, 1, 5, 0, 0, 2],
   [2, 4, 1, 3, 1, 2, 0, 2, 3, 0, 0, 5],
   [4, 2, 3, 1, 1, 0, 3, 0, 0, 2, 5, 0]]

theorem noLabelled131 : Impossible labelled131 := by
  let site : Site → Site := ![9, 5, 7, 6, 8, 0, 1, 3, 2, 11, 10, 4]
  let hue : Fin 6 → Fin 6 := ![1, 5, 4, 3, 2, 0]
  apply impossible_of_relabelling (new := chart07) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude07

def labelled132 : Chart :=
  [[0, 0, 0, 1, 3, 3, 2, 3, 1, 2, 4, 4],
   [0, 0, 1, 0, 4, 2, 1, 2, 2, 3, 3, 4],
   [0, 1, 0, 2, 2, 4, 3, 4, 0, 1, 4, 3],
   [1, 0, 2, 0, 4, 1, 0, 1, 3, 4, 2, 3],
   [3, 4, 2, 4, 0, 2, 3, 2, 1, 0, 1, 0],
   [3, 2, 4, 1, 2, 0, 5, 5, 4, 3, 0, 1],
   [2, 1, 3, 0, 3, 5, 0, 0, 4, 4, 1, 2],
   [3, 2, 4, 1, 2, 5, 0, 0, 4, 3, 0, 1],
   [1, 2, 0, 3, 1, 4, 4, 4, 0, 5, 3, 2],
   [2, 3, 1, 4, 0, 3, 4, 3, 5, 0, 2, 1],
   [4, 3, 4, 2, 1, 0, 1, 0, 3, 2, 0, 5],
   [4, 4, 3, 3, 0, 1, 2, 1, 2, 1, 5, 0]]

theorem noLabelled132 : Impossible labelled132 := by
  let site : Site → Site := ![0, 4, 5, 7, 6, 9, 2, 1, 11, 10, 3, 8]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart24) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude24

def labelled133 : Chart :=
  [[0, 0, 0, 1, 3, 3, 2, 4, 1, 2, 4, 4],
   [0, 0, 1, 0, 4, 2, 1, 3, 2, 3, 4, 4],
   [0, 1, 0, 2, 2, 4, 3, 4, 0, 1, 3, 3],
   [1, 0, 2, 0, 4, 1, 0, 2, 3, 4, 3, 3],
   [3, 4, 2, 4, 0, 2, 3, 1, 1, 0, 0, 0],
   [3, 2, 4, 1, 2, 0, 5, 5, 4, 3, 1, 1],
   [2, 1, 3, 0, 3, 5, 0, 1, 4, 4, 2, 2],
   [4, 3, 4, 2, 1, 5, 1, 0, 3, 2, 0, 0],
   [1, 2, 0, 3, 1, 4, 4, 3, 0, 5, 2, 2],
   [2, 3, 1, 4, 0, 3, 4, 2, 5, 0, 1, 1],
   [4, 4, 3, 3, 0, 1, 2, 0, 2, 1, 0, 5],
   [4, 4, 3, 3, 0, 1, 2, 0, 2, 1, 5, 0]]

theorem noLabelled133 : Impossible labelled133 := by
  let site : Site → Site := ![6, 0, 10, 11, 9, 8, 5, 7, 1, 4, 2, 3]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 3, 0]
  apply impossible_of_relabelling (new := chart48) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude48

def labelled134 : Chart :=
  [[0, 0, 0, 1, 3, 4, 1, 2, 2, 4, 3, 3],
   [0, 0, 1, 0, 4, 4, 2, 1, 3, 3, 2, 2],
   [0, 1, 0, 2, 2, 3, 0, 3, 1, 4, 4, 4],
   [1, 0, 2, 0, 4, 3, 3, 0, 4, 2, 1, 1],
   [3, 4, 2, 4, 0, 0, 1, 3, 0, 1, 2, 2],
   [4, 4, 3, 3, 0, 0, 5, 5, 1, 0, 1, 1],
   [1, 2, 0, 3, 1, 5, 0, 4, 0, 3, 4, 4],
   [2, 1, 3, 0, 3, 5, 4, 0, 4, 1, 0, 0],
   [2, 3, 1, 4, 0, 1, 0, 4, 0, 5, 3, 3],
   [4, 3, 4, 2, 1, 0, 3, 1, 5, 0, 0, 0],
   [3, 2, 4, 1, 2, 1, 4, 0, 3, 0, 0, 5],
   [3, 2, 4, 1, 2, 1, 4, 0, 3, 0, 5, 0]]

theorem noLabelled134 : Impossible labelled134 := by
  let site : Site → Site := ![9, 5, 10, 11, 4, 7, 8, 3, 6, 1, 2, 0]
  let hue : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]
  apply impossible_of_relabelling (new := chart27) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude27

def labelled135 : Chart :=
  [[0, 0, 0, 1, 3, 4, 2, 3, 1, 1, 2, 4],
   [0, 0, 1, 0, 3, 2, 1, 4, 2, 2, 4, 3],
   [0, 1, 0, 2, 4, 3, 4, 3, 0, 0, 1, 2],
   [1, 0, 2, 0, 4, 1, 0, 2, 4, 4, 3, 3],
   [3, 3, 4, 4, 0, 1, 2, 0, 2, 2, 1, 0],
   [4, 2, 3, 1, 1, 0, 5, 5, 3, 3, 4, 2],
   [2, 1, 4, 0, 2, 5, 0, 1, 3, 3, 3, 4],
   [3, 4, 3, 2, 0, 5, 1, 0, 4, 4, 2, 1],
   [1, 2, 0, 4, 2, 3, 3, 4, 0, 5, 0, 1],
   [1, 2, 0, 4, 2, 3, 3, 4, 5, 0, 0, 1],
   [2, 4, 1, 3, 1, 4, 3, 2, 0, 0, 0, 5],
   [4, 3, 2, 3, 0, 2, 4, 1, 1, 1, 5, 0]]

theorem noLabelled135 : Impossible labelled135 := by
  let site : Site → Site := ![7, 1, 8, 9, 10, 3, 5, 4, 0, 2, 11, 6]
  let hue : Fin 6 → Fin 6 := ![4, 2, 5, 0, 3, 1]
  apply impossible_of_relabelling (new := chart64) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude64

def labelled136 : Chart :=
  [[0, 0, 0, 1, 3, 4, 2, 3, 1, 1, 2, 4],
   [0, 0, 1, 0, 4, 4, 3, 2, 2, 2, 1, 3],
   [0, 1, 0, 2, 2, 3, 1, 4, 0, 0, 3, 4],
   [1, 0, 2, 0, 4, 3, 4, 1, 3, 3, 0, 2],
   [3, 4, 2, 4, 0, 0, 0, 2, 1, 1, 3, 1],
   [4, 4, 3, 3, 0, 0, 5, 5, 2, 2, 2, 0],
   [2, 3, 1, 4, 0, 5, 0, 3, 0, 0, 4, 2],
   [3, 2, 4, 1, 2, 5, 3, 0, 4, 4, 0, 0],
   [1, 2, 0, 3, 1, 2, 0, 4, 0, 5, 4, 3],
   [1, 2, 0, 3, 1, 2, 0, 4, 5, 0, 4, 3],
   [2, 1, 3, 0, 3, 2, 4, 0, 4, 4, 0, 5],
   [4, 3, 4, 2, 1, 0, 2, 0, 3, 3, 5, 0]]

theorem noLabelled136 : Impossible labelled136 := by
  let site : Site → Site := ![1, 7, 8, 9, 4, 5, 2, 10, 3, 0, 11, 6]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart46) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude46

def labelled137 : Chart :=
  [[0, 0, 0, 1, 3, 4, 2, 3, 1, 2, 4, 4],
   [0, 0, 1, 0, 3, 2, 1, 4, 2, 4, 3, 3],
   [0, 1, 0, 2, 4, 3, 4, 3, 0, 1, 2, 2],
   [1, 0, 2, 0, 4, 1, 0, 2, 4, 3, 3, 3],
   [3, 3, 4, 4, 0, 1, 2, 0, 2, 1, 0, 0],
   [4, 2, 3, 1, 1, 0, 5, 5, 3, 4, 2, 2],
   [2, 1, 4, 0, 2, 5, 0, 1, 3, 3, 4, 4],
   [3, 4, 3, 2, 0, 5, 1, 0, 4, 2, 1, 1],
   [1, 2, 0, 4, 2, 3, 3, 4, 0, 5, 1, 1],
   [2, 4, 1, 3, 1, 4, 3, 2, 5, 0, 0, 0],
   [4, 3, 2, 3, 0, 2, 4, 1, 1, 0, 0, 5],
   [4, 3, 2, 3, 0, 2, 4, 1, 1, 0, 5, 0]]

theorem noLabelled137 : Impossible labelled137 := by
  let site : Site → Site := ![0, 5, 10, 11, 9, 6, 1, 2, 7, 4, 8, 3]
  let hue : Fin 6 → Fin 6 := ![4, 2, 5, 0, 3, 1]
  apply impossible_of_relabelling (new := chart36) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude36

def labelled138 : Chart :=
  [[0, 0, 0, 1, 3, 4, 2, 4, 1, 3, 2, 4],
   [0, 0, 1, 0, 3, 2, 4, 2, 2, 4, 1, 3],
   [0, 1, 0, 2, 4, 3, 1, 3, 0, 3, 4, 2],
   [1, 0, 2, 0, 4, 1, 3, 1, 4, 2, 0, 3],
   [3, 3, 4, 4, 0, 1, 1, 1, 2, 0, 2, 0],
   [4, 2, 3, 1, 1, 0, 5, 5, 3, 0, 0, 2],
   [2, 4, 1, 3, 1, 5, 0, 4, 0, 2, 3, 0],
   [4, 2, 3, 1, 1, 5, 4, 0, 3, 0, 0, 2],
   [1, 2, 0, 4, 2, 3, 0, 3, 0, 5, 3, 1],
   [3, 4, 3, 2, 0, 0, 2, 0, 5, 0, 1, 1],
   [2, 1, 4, 0, 2, 0, 3, 0, 3, 1, 0, 5],
   [4, 3, 2, 3, 0, 2, 0, 2, 1, 1, 5, 0]]

theorem noLabelled138 : Impossible labelled138 := by
  let site : Site → Site := ![8, 10, 5, 7, 6, 2, 9, 3, 11, 0, 1, 4]
  let hue : Fin 6 → Fin 6 := ![3, 0, 5, 4, 1, 2]
  apply impossible_of_relabelling (new := chart18) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude18

def labelled139 : Chart :=
  [[0, 0, 0, 1, 3, 4, 2, 4, 1, 3, 2, 4],
   [0, 0, 1, 0, 3, 3, 1, 3, 2, 4, 4, 2],
   [0, 1, 0, 2, 4, 2, 4, 2, 0, 3, 1, 3],
   [1, 0, 2, 0, 4, 3, 0, 3, 4, 2, 3, 1],
   [3, 3, 4, 4, 0, 0, 2, 0, 2, 0, 1, 1],
   [4, 3, 2, 3, 0, 0, 5, 5, 1, 1, 0, 2],
   [2, 1, 4, 0, 2, 5, 0, 4, 3, 1, 3, 0],
   [4, 3, 2, 3, 0, 5, 4, 0, 1, 1, 0, 2],
   [1, 2, 0, 4, 2, 1, 3, 1, 0, 5, 0, 3],
   [3, 4, 3, 2, 0, 1, 1, 1, 5, 0, 2, 0],
   [2, 4, 1, 3, 1, 0, 3, 0, 0, 2, 0, 5],
   [4, 2, 3, 1, 1, 2, 0, 2, 3, 0, 5, 0]]

theorem noLabelled139 : Impossible labelled139 := by
  let site : Site → Site := ![9, 5, 7, 6, 8, 1, 0, 2, 3, 10, 11, 4]
  let hue : Fin 6 → Fin 6 := ![1, 5, 4, 3, 2, 0]
  apply impossible_of_relabelling (new := chart07) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude07

end Erdos132.FourEdgeObstructions
