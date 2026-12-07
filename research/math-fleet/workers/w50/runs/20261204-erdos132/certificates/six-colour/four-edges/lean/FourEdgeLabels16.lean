import FourEdgeCase34
import FourEdgeCase35
import FourEdgeCase51
import FourEdgeCase65

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def labelled160 : Chart :=
  [[0, 0, 0, 2, 4, 2, 1, 3, 1, 1, 3, 4],
   [0, 0, 1, 1, 4, 3, 2, 4, 0, 0, 2, 3],
   [0, 1, 0, 3, 3, 1, 0, 2, 2, 2, 4, 4],
   [2, 1, 3, 0, 2, 4, 4, 3, 0, 0, 0, 1],
   [4, 4, 3, 2, 0, 1, 2, 0, 3, 3, 1, 0],
   [2, 3, 1, 4, 1, 0, 5, 5, 4, 4, 3, 2],
   [1, 2, 0, 4, 2, 5, 0, 1, 3, 3, 4, 3],
   [3, 4, 2, 3, 0, 5, 1, 0, 4, 4, 2, 1],
   [1, 0, 2, 0, 3, 4, 3, 4, 0, 5, 1, 2],
   [1, 0, 2, 0, 3, 4, 3, 4, 5, 0, 1, 2],
   [3, 2, 4, 0, 1, 3, 4, 2, 1, 1, 0, 5],
   [4, 3, 4, 1, 0, 2, 3, 1, 2, 2, 5, 0]]

theorem noLabelled160 : Impossible labelled160 := by
  let site : Site → Site := ![2, 7, 8, 9, 10, 11, 1, 5, 6, 0, 4, 3]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart51) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude51

def labelled161 : Chart :=
  [[0, 0, 0, 2, 4, 3, 1, 4, 1, 3, 2, 2],
   [0, 0, 1, 1, 4, 4, 2, 3, 0, 2, 3, 3],
   [0, 1, 0, 3, 3, 2, 0, 4, 2, 4, 1, 1],
   [2, 1, 3, 0, 2, 3, 4, 1, 0, 0, 4, 4],
   [4, 4, 3, 2, 0, 0, 2, 0, 3, 1, 1, 1],
   [3, 4, 2, 3, 0, 0, 5, 5, 4, 2, 0, 0],
   [1, 2, 0, 4, 2, 5, 0, 3, 3, 4, 0, 0],
   [4, 3, 4, 1, 0, 5, 3, 0, 2, 0, 2, 2],
   [1, 0, 2, 0, 3, 4, 3, 2, 0, 5, 4, 4],
   [3, 2, 4, 0, 1, 2, 4, 0, 5, 0, 3, 3],
   [2, 3, 1, 4, 1, 0, 0, 2, 4, 3, 0, 5],
   [2, 3, 1, 4, 1, 0, 0, 2, 4, 3, 5, 0]]

theorem noLabelled161 : Impossible labelled161 := by
  let site : Site → Site := ![3, 6, 10, 11, 9, 8, 2, 5, 7, 1, 0, 4]
  let hue : Fin 6 → Fin 6 := ![4, 0, 5, 3, 1, 2]
  apply impossible_of_relabelling (new := chart51) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude51

def labelled162 : Chart :=
  [[0, 0, 0, 2, 4, 4, 1, 2, 1, 1, 3, 3],
   [0, 0, 1, 1, 4, 3, 0, 3, 2, 2, 2, 4],
   [0, 1, 0, 3, 3, 4, 2, 1, 0, 0, 4, 2],
   [2, 1, 3, 0, 2, 1, 0, 4, 4, 4, 0, 3],
   [4, 4, 3, 2, 0, 0, 3, 1, 2, 2, 1, 0],
   [4, 3, 4, 1, 0, 0, 5, 5, 3, 3, 0, 1],
   [1, 0, 2, 0, 3, 5, 0, 4, 3, 3, 1, 4],
   [2, 3, 1, 4, 1, 5, 4, 0, 0, 0, 3, 0],
   [1, 2, 0, 4, 2, 3, 3, 0, 0, 5, 4, 1],
   [1, 2, 0, 4, 2, 3, 3, 0, 5, 0, 4, 1],
   [3, 2, 4, 0, 1, 0, 1, 3, 4, 4, 0, 5],
   [3, 4, 2, 3, 0, 1, 4, 0, 1, 1, 5, 0]]

theorem noLabelled162 : Impossible labelled162 := by
  let site : Site → Site := ![0, 6, 8, 9, 10, 11, 4, 5, 7, 3, 2, 1]
  let hue : Fin 6 → Fin 6 := ![1, 3, 5, 4, 2, 0]
  apply impossible_of_relabelling (new := chart51) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude51

def labelled163 : Chart :=
  [[0, 0, 1, 2, 0, 0, 1, 4, 2, 3, 3, 4],
   [0, 0, 2, 1, 1, 1, 0, 2, 4, 3, 4, 3],
   [1, 2, 0, 3, 0, 0, 4, 3, 0, 2, 4, 1],
   [2, 1, 3, 0, 4, 4, 0, 0, 3, 2, 1, 4],
   [0, 1, 0, 4, 0, 5, 2, 3, 1, 4, 3, 2],
   [0, 1, 0, 4, 5, 0, 2, 3, 1, 4, 3, 2],
   [1, 0, 4, 0, 2, 2, 0, 5, 3, 4, 2, 3],
   [4, 2, 3, 0, 3, 3, 5, 0, 4, 1, 0, 2],
   [2, 4, 0, 3, 1, 1, 3, 4, 0, 5, 2, 0],
   [3, 3, 2, 2, 4, 4, 4, 1, 5, 0, 0, 0],
   [3, 4, 4, 1, 3, 3, 2, 0, 2, 0, 0, 5],
   [4, 3, 1, 4, 2, 2, 3, 2, 0, 0, 5, 0]]

theorem noLabelled163 : Impossible labelled163 := by
  let site : Site → Site := ![11, 7, 4, 5, 1, 6, 10, 2, 9, 8, 3, 0]
  let hue : Fin 6 → Fin 6 := ![2, 3, 5, 1, 0, 4]
  apply impossible_of_relabelling (new := chart34) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude34

def labelled164 : Chart :=
  [[0, 0, 1, 2, 0, 1, 2, 3, 3, 3, 4, 4],
   [0, 0, 2, 1, 1, 0, 4, 4, 3, 3, 2, 3],
   [1, 2, 0, 3, 0, 4, 0, 4, 2, 2, 3, 1],
   [2, 1, 3, 0, 4, 0, 3, 1, 2, 2, 0, 4],
   [0, 1, 0, 4, 0, 5, 1, 3, 4, 4, 3, 2],
   [1, 0, 4, 0, 5, 0, 3, 2, 4, 4, 1, 3],
   [2, 4, 0, 3, 1, 3, 0, 5, 1, 1, 4, 0],
   [3, 4, 4, 1, 3, 2, 5, 0, 0, 0, 0, 1],
   [3, 3, 2, 2, 4, 4, 1, 0, 0, 5, 1, 0],
   [3, 3, 2, 2, 4, 4, 1, 0, 5, 0, 1, 0],
   [4, 2, 3, 0, 3, 1, 4, 0, 1, 1, 0, 5],
   [4, 3, 1, 4, 2, 3, 0, 1, 0, 0, 5, 0]]

theorem noLabelled164 : Impossible labelled164 := by
  let site : Site → Site := ![7, 10, 8, 9, 3, 11, 6, 5, 1, 2, 0, 4]
  let hue : Fin 6 → Fin 6 := ![0, 1, 5, 2, 4, 3]
  apply impossible_of_relabelling (new := chart35) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude35

def labelled165 : Chart :=
  [[0, 0, 1, 2, 0, 2, 1, 1, 3, 4, 3, 4],
   [0, 0, 2, 1, 1, 4, 0, 0, 3, 2, 4, 3],
   [1, 2, 0, 3, 0, 0, 4, 4, 2, 3, 4, 1],
   [2, 1, 3, 0, 4, 3, 0, 0, 2, 0, 1, 4],
   [0, 1, 0, 4, 0, 5, 2, 2, 4, 3, 3, 2],
   [2, 4, 0, 3, 5, 0, 3, 3, 1, 4, 2, 0],
   [1, 0, 4, 0, 2, 3, 0, 5, 4, 1, 2, 3],
   [1, 0, 4, 0, 2, 3, 5, 0, 4, 1, 2, 3],
   [3, 3, 2, 2, 4, 1, 4, 4, 0, 5, 0, 0],
   [4, 2, 3, 0, 3, 4, 1, 1, 5, 0, 0, 2],
   [3, 4, 4, 1, 3, 2, 2, 2, 0, 0, 0, 5],
   [4, 3, 1, 4, 2, 0, 3, 3, 0, 2, 5, 0]]

theorem noLabelled165 : Impossible labelled165 := by
  let site : Site → Site := ![10, 5, 6, 7, 0, 4, 11, 3, 8, 9, 2, 1]
  let hue : Fin 6 → Fin 6 := ![2, 3, 5, 1, 0, 4]
  apply impossible_of_relabelling (new := chart34) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude34

def labelled166 : Chart :=
  [[0, 0, 1, 2, 0, 2, 1, 4, 3, 3, 3, 4],
   [0, 0, 2, 1, 1, 4, 0, 2, 3, 3, 4, 3],
   [1, 2, 0, 3, 0, 0, 4, 3, 2, 2, 4, 1],
   [2, 1, 3, 0, 4, 3, 0, 0, 2, 2, 1, 4],
   [0, 1, 0, 4, 0, 5, 2, 3, 4, 4, 3, 2],
   [2, 4, 0, 3, 5, 0, 3, 4, 1, 1, 2, 0],
   [1, 0, 4, 0, 2, 3, 0, 5, 4, 4, 2, 3],
   [4, 2, 3, 0, 3, 4, 5, 0, 1, 1, 0, 2],
   [3, 3, 2, 2, 4, 1, 4, 1, 0, 5, 0, 0],
   [3, 3, 2, 2, 4, 1, 4, 1, 5, 0, 0, 0],
   [3, 4, 4, 1, 3, 2, 2, 0, 0, 0, 0, 5],
   [4, 3, 1, 4, 2, 0, 3, 2, 0, 0, 5, 0]]

theorem noLabelled166 : Impossible labelled166 := by
  let site : Site → Site := ![4, 3, 8, 9, 11, 6, 5, 0, 2, 7, 10, 1]
  let hue : Fin 6 → Fin 6 := ![4, 2, 5, 0, 3, 1]
  apply impossible_of_relabelling (new := chart65) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude65

def labelled167 : Chart :=
  [[0, 0, 1, 2, 0, 4, 1, 1, 2, 4, 3, 3],
   [0, 0, 2, 1, 3, 3, 1, 1, 4, 2, 0, 4],
   [1, 2, 0, 3, 1, 3, 0, 0, 0, 4, 4, 2],
   [2, 1, 3, 0, 4, 2, 0, 0, 4, 0, 1, 3],
   [0, 3, 1, 4, 0, 5, 2, 2, 1, 3, 4, 0],
   [4, 3, 3, 2, 5, 0, 4, 4, 0, 1, 0, 1],
   [1, 1, 0, 0, 2, 4, 0, 5, 3, 3, 2, 4],
   [1, 1, 0, 0, 2, 4, 5, 0, 3, 3, 2, 4],
   [2, 4, 0, 4, 1, 0, 3, 3, 0, 5, 3, 1],
   [4, 2, 4, 0, 3, 1, 3, 3, 5, 0, 1, 0],
   [3, 0, 4, 1, 4, 0, 2, 2, 3, 1, 0, 5],
   [3, 4, 2, 3, 0, 1, 4, 4, 1, 0, 5, 0]]

theorem noLabelled167 : Impossible labelled167 := by
  let site : Site → Site := ![5, 0, 6, 7, 9, 11, 4, 2, 1, 10, 8, 3]
  let hue : Fin 6 → Fin 6 := ![4, 1, 5, 3, 0, 2]
  apply impossible_of_relabelling (new := chart65) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude65

end Erdos132.FourEdgeObstructions
