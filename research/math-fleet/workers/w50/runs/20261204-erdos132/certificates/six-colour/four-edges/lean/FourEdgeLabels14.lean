import FourEdgeCase19
import FourEdgeCase21
import FourEdgeCase28
import FourEdgeCase50
import FourEdgeCase52
import FourEdgeCase54
import FourEdgeCase56
import FourEdgeCase58
import FourEdgeCase61
import FourEdgeCase62

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def labelled140 : Chart :=
  [[0, 0, 0, 1, 3, 4, 3, 4, 1, 2, 2, 2],
   [0, 0, 1, 0, 4, 3, 2, 4, 2, 3, 1, 1],
   [0, 1, 0, 2, 2, 4, 4, 3, 0, 1, 3, 3],
   [1, 0, 2, 0, 4, 2, 1, 3, 3, 4, 0, 0],
   [3, 4, 2, 4, 0, 1, 2, 0, 1, 0, 3, 3],
   [4, 3, 4, 2, 1, 0, 5, 5, 3, 2, 1, 1],
   [3, 2, 4, 1, 2, 5, 0, 1, 4, 3, 0, 0],
   [4, 4, 3, 3, 0, 5, 1, 0, 2, 1, 2, 2],
   [1, 2, 0, 3, 1, 3, 4, 2, 0, 5, 4, 4],
   [2, 3, 1, 4, 0, 2, 3, 1, 5, 0, 4, 4],
   [2, 1, 3, 0, 3, 1, 0, 2, 4, 4, 0, 5],
   [2, 1, 3, 0, 3, 1, 0, 2, 4, 4, 5, 0]]

theorem noLabelled140 : Impossible labelled140 := by
  let site : Site → Site := ![0, 9, 10, 11, 5, 7, 3, 8, 2, 1, 4, 6]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart54) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude54

def labelled141 : Chart :=
  [[0, 0, 0, 1, 3, 4, 4, 4, 1, 2, 2, 3],
   [0, 0, 1, 0, 4, 3, 3, 4, 2, 3, 1, 2],
   [0, 1, 0, 2, 2, 4, 4, 3, 0, 1, 3, 4],
   [1, 0, 2, 0, 4, 2, 2, 3, 3, 4, 0, 1],
   [3, 4, 2, 4, 0, 1, 1, 0, 1, 0, 3, 2],
   [4, 3, 4, 2, 1, 0, 5, 5, 3, 2, 1, 0],
   [4, 3, 4, 2, 1, 5, 0, 0, 3, 2, 1, 0],
   [4, 4, 3, 3, 0, 5, 0, 0, 2, 1, 2, 1],
   [1, 2, 0, 3, 1, 3, 3, 2, 0, 5, 4, 4],
   [2, 3, 1, 4, 0, 2, 2, 1, 5, 0, 4, 3],
   [2, 1, 3, 0, 3, 1, 1, 2, 4, 4, 0, 5],
   [3, 2, 4, 1, 2, 0, 0, 1, 4, 3, 5, 0]]

theorem noLabelled141 : Impossible labelled141 := by
  let site : Site → Site := ![8, 3, 5, 6, 7, 1, 9, 2, 10, 11, 4, 0]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart19) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude19

def labelled142 : Chart :=
  [[0, 0, 0, 1, 3, 4, 4, 4, 1, 2, 2, 3],
   [0, 0, 1, 0, 4, 4, 3, 4, 2, 3, 1, 2],
   [0, 1, 0, 2, 2, 3, 4, 3, 0, 1, 3, 4],
   [1, 0, 2, 0, 4, 3, 2, 3, 3, 4, 0, 1],
   [3, 4, 2, 4, 0, 0, 1, 0, 1, 0, 3, 2],
   [4, 4, 3, 3, 0, 0, 5, 5, 2, 1, 2, 1],
   [4, 3, 4, 2, 1, 5, 0, 0, 3, 2, 1, 0],
   [4, 4, 3, 3, 0, 5, 0, 0, 2, 1, 2, 1],
   [1, 2, 0, 3, 1, 2, 3, 2, 0, 5, 4, 4],
   [2, 3, 1, 4, 0, 1, 2, 1, 5, 0, 4, 3],
   [2, 1, 3, 0, 3, 2, 1, 2, 4, 4, 0, 5],
   [3, 2, 4, 1, 2, 1, 0, 1, 4, 3, 5, 0]]

theorem noLabelled142 : Impossible labelled142 := by
  let site : Site → Site := ![3, 8, 5, 7, 6, 2, 1, 10, 9, 4, 11, 0]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart21) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude21

def labelled143 : Chart :=
  [[0, 0, 0, 2, 1, 1, 1, 2, 3, 4, 3, 4],
   [0, 0, 1, 1, 0, 0, 2, 3, 2, 3, 4, 4],
   [0, 1, 0, 3, 2, 2, 0, 1, 4, 4, 2, 3],
   [2, 1, 3, 0, 0, 0, 4, 4, 0, 1, 3, 2],
   [1, 0, 2, 0, 0, 5, 3, 4, 1, 2, 4, 3],
   [1, 0, 2, 0, 5, 0, 3, 4, 1, 2, 4, 3],
   [1, 2, 0, 4, 3, 3, 0, 5, 4, 3, 1, 2],
   [2, 3, 1, 4, 4, 4, 5, 0, 3, 2, 0, 1],
   [3, 2, 4, 0, 1, 1, 4, 3, 0, 5, 2, 1],
   [4, 3, 4, 1, 2, 2, 3, 2, 5, 0, 1, 0],
   [3, 4, 2, 3, 4, 4, 1, 0, 2, 1, 0, 5],
   [4, 4, 3, 2, 3, 3, 2, 1, 1, 0, 5, 0]]

theorem noLabelled143 : Impossible labelled143 := by
  let site : Site → Site := ![2, 10, 4, 5, 8, 9, 1, 7, 6, 0, 11, 3]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart56) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude56

def labelled144 : Chart :=
  [[0, 0, 0, 2, 1, 1, 1, 2, 3, 4, 3, 4],
   [0, 0, 1, 3, 0, 0, 3, 4, 1, 2, 2, 4],
   [0, 1, 0, 4, 3, 3, 0, 3, 2, 4, 1, 2],
   [2, 3, 4, 0, 1, 1, 4, 3, 0, 0, 2, 1],
   [1, 0, 3, 1, 0, 5, 2, 4, 0, 3, 4, 2],
   [1, 0, 3, 1, 5, 0, 2, 4, 0, 3, 4, 2],
   [1, 3, 0, 4, 2, 2, 0, 5, 4, 2, 0, 3],
   [2, 4, 3, 3, 4, 4, 5, 0, 2, 1, 0, 0],
   [3, 1, 2, 0, 0, 0, 4, 2, 0, 5, 4, 3],
   [4, 2, 4, 0, 3, 3, 2, 1, 5, 0, 3, 0],
   [3, 2, 1, 2, 4, 4, 0, 0, 4, 3, 0, 5],
   [4, 4, 2, 1, 2, 2, 3, 0, 3, 0, 5, 0]]

theorem noLabelled144 : Impossible labelled144 := by
  let site : Site → Site := ![10, 8, 4, 5, 6, 7, 11, 3, 1, 9, 0, 2]
  let hue : Fin 6 → Fin 6 := ![4, 0, 5, 2, 3, 1]
  apply impossible_of_relabelling (new := chart50) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude50

def labelled145 : Chart :=
  [[0, 0, 0, 2, 1, 1, 1, 4, 2, 4, 3, 3],
   [0, 0, 1, 1, 0, 0, 2, 4, 3, 3, 2, 4],
   [0, 1, 0, 3, 2, 2, 0, 3, 1, 4, 4, 2],
   [2, 1, 3, 0, 0, 0, 4, 2, 4, 1, 0, 3],
   [1, 0, 2, 0, 0, 5, 3, 3, 4, 2, 1, 4],
   [1, 0, 2, 0, 5, 0, 3, 3, 4, 2, 1, 4],
   [1, 2, 0, 4, 3, 3, 0, 5, 0, 3, 4, 1],
   [4, 4, 3, 2, 3, 3, 5, 0, 1, 0, 1, 0],
   [2, 3, 1, 4, 4, 4, 0, 1, 0, 5, 3, 0],
   [4, 3, 4, 1, 2, 2, 3, 0, 5, 0, 0, 1],
   [3, 2, 4, 0, 1, 1, 4, 1, 3, 0, 0, 5],
   [3, 4, 2, 3, 4, 4, 1, 0, 0, 1, 5, 0]]

theorem noLabelled145 : Impossible labelled145 := by
  let site : Site → Site := ![0, 6, 4, 5, 11, 10, 9, 7, 3, 8, 1, 2]
  let hue : Fin 6 → Fin 6 := ![1, 3, 5, 4, 2, 0]
  apply impossible_of_relabelling (new := chart52) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude52

def labelled146 : Chart :=
  [[0, 0, 0, 2, 1, 3, 1, 1, 2, 3, 4, 4],
   [0, 0, 1, 3, 0, 1, 3, 3, 4, 2, 2, 4],
   [0, 1, 0, 4, 3, 2, 0, 0, 3, 1, 4, 2],
   [2, 3, 4, 0, 1, 0, 4, 4, 3, 2, 0, 1],
   [1, 0, 3, 1, 0, 5, 2, 2, 4, 4, 3, 2],
   [3, 1, 2, 0, 5, 0, 4, 4, 2, 4, 1, 3],
   [1, 3, 0, 4, 2, 4, 0, 5, 1, 0, 2, 3],
   [1, 3, 0, 4, 2, 4, 5, 0, 1, 0, 2, 3],
   [2, 4, 3, 3, 4, 2, 1, 1, 0, 5, 1, 0],
   [3, 2, 1, 2, 4, 4, 0, 0, 5, 0, 3, 1],
   [4, 2, 4, 0, 3, 1, 2, 2, 1, 3, 0, 5],
   [4, 4, 2, 1, 2, 3, 3, 3, 0, 1, 5, 0]]

theorem noLabelled146 : Impossible labelled146 := by
  let site : Site → Site := ![4, 11, 6, 7, 2, 10, 5, 1, 8, 9, 0, 3]
  let hue : Fin 6 → Fin 6 := ![2, 3, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart28) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude28

def labelled147 : Chart :=
  [[0, 0, 0, 2, 1, 3, 1, 1, 2, 4, 3, 4],
   [0, 0, 1, 1, 0, 2, 2, 2, 3, 4, 4, 3],
   [0, 1, 0, 3, 2, 4, 0, 0, 1, 3, 2, 4],
   [2, 1, 3, 0, 0, 0, 4, 4, 4, 2, 3, 1],
   [1, 0, 2, 0, 0, 5, 3, 3, 4, 3, 4, 2],
   [3, 2, 4, 0, 5, 0, 4, 4, 3, 1, 2, 0],
   [1, 2, 0, 4, 3, 4, 0, 5, 0, 2, 1, 3],
   [1, 2, 0, 4, 3, 4, 5, 0, 0, 2, 1, 3],
   [2, 3, 1, 4, 4, 3, 0, 0, 0, 5, 0, 2],
   [4, 4, 3, 2, 3, 1, 2, 2, 5, 0, 0, 0],
   [3, 4, 2, 3, 4, 2, 1, 1, 0, 0, 0, 5],
   [4, 3, 4, 1, 2, 0, 3, 3, 2, 0, 5, 0]]

theorem noLabelled147 : Impossible labelled147 := by
  let site : Site → Site := ![3, 8, 6, 7, 4, 5, 10, 2, 1, 11, 9, 0]
  let hue : Fin 6 → Fin 6 := ![4, 0, 5, 3, 1, 2]
  apply impossible_of_relabelling (new := chart58) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude58

def labelled148 : Chart :=
  [[0, 0, 0, 2, 1, 3, 1, 3, 2, 2, 4, 4],
   [0, 0, 1, 3, 0, 1, 3, 2, 4, 4, 2, 4],
   [0, 1, 0, 4, 3, 2, 0, 1, 3, 3, 4, 2],
   [2, 3, 4, 0, 1, 0, 4, 2, 3, 3, 0, 1],
   [1, 0, 3, 1, 0, 5, 2, 4, 4, 4, 3, 2],
   [3, 1, 2, 0, 5, 0, 4, 4, 2, 2, 1, 3],
   [1, 3, 0, 4, 2, 4, 0, 5, 1, 1, 2, 3],
   [3, 2, 1, 2, 4, 4, 5, 0, 0, 0, 3, 1],
   [2, 4, 3, 3, 4, 2, 1, 0, 0, 5, 1, 0],
   [2, 4, 3, 3, 4, 2, 1, 0, 5, 0, 1, 0],
   [4, 2, 4, 0, 3, 1, 2, 3, 1, 1, 0, 5],
   [4, 4, 2, 1, 2, 3, 3, 1, 0, 0, 5, 0]]

theorem noLabelled148 : Impossible labelled148 := by
  let site : Site → Site := ![5, 2, 8, 9, 11, 0, 4, 3, 6, 7, 10, 1]
  let hue : Fin 6 → Fin 6 := ![2, 3, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart61) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude61

def labelled149 : Chart :=
  [[0, 0, 0, 2, 1, 3, 1, 3, 2, 4, 4, 4],
   [0, 0, 1, 1, 0, 2, 2, 4, 3, 4, 3, 3],
   [0, 1, 0, 3, 2, 4, 0, 2, 1, 3, 4, 4],
   [2, 1, 3, 0, 0, 0, 4, 3, 4, 2, 1, 1],
   [1, 0, 2, 0, 0, 5, 3, 4, 4, 3, 2, 2],
   [3, 2, 4, 0, 5, 0, 4, 2, 3, 1, 0, 0],
   [1, 2, 0, 4, 3, 4, 0, 5, 0, 2, 3, 3],
   [3, 4, 2, 3, 4, 2, 5, 0, 0, 0, 1, 1],
   [2, 3, 1, 4, 4, 3, 0, 0, 0, 5, 2, 2],
   [4, 4, 3, 2, 3, 1, 2, 0, 5, 0, 0, 0],
   [4, 3, 4, 1, 2, 0, 3, 1, 2, 0, 0, 5],
   [4, 3, 4, 1, 2, 0, 3, 1, 2, 0, 5, 0]]

theorem noLabelled149 : Impossible labelled149 := by
  let site : Site → Site := ![8, 0, 10, 11, 3, 4, 9, 2, 6, 7, 1, 5]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart62) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude62

end Erdos132.FourEdgeObstructions
