import FourEdgeCase10
import FourEdgeCase12
import FourEdgeCase41
import FourEdgeCase45
import FourEdgeCase59

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def labelled090 : Chart :=
  [[0, 0, 0, 1, 1, 3, 2, 3, 2, 3, 4, 4],
   [0, 0, 1, 0, 2, 2, 1, 2, 3, 4, 3, 4],
   [0, 1, 0, 2, 0, 4, 3, 4, 1, 2, 4, 3],
   [1, 0, 2, 0, 3, 1, 0, 1, 4, 4, 2, 3],
   [1, 2, 0, 3, 0, 4, 4, 4, 0, 1, 3, 2],
   [3, 2, 4, 1, 4, 0, 5, 5, 3, 2, 0, 1],
   [2, 1, 3, 0, 4, 5, 0, 0, 4, 3, 1, 2],
   [3, 2, 4, 1, 4, 5, 0, 0, 3, 2, 0, 1],
   [2, 3, 1, 4, 0, 3, 4, 3, 0, 5, 2, 1],
   [3, 4, 2, 4, 1, 2, 3, 2, 5, 0, 1, 0],
   [4, 3, 4, 2, 3, 0, 1, 0, 2, 1, 0, 5],
   [4, 4, 3, 3, 2, 1, 2, 1, 1, 0, 5, 0]]

theorem noLabelled090 : Impossible labelled090 := by
  let site : Site → Site := ![0, 9, 5, 7, 6, 8, 2, 1, 11, 10, 3, 4]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart12) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude12

def labelled091 : Chart :=
  [[0, 0, 0, 1, 1, 3, 2, 3, 2, 3, 4, 4],
   [0, 0, 1, 0, 2, 4, 3, 4, 1, 2, 3, 4],
   [0, 1, 0, 2, 0, 2, 1, 2, 3, 4, 4, 3],
   [1, 0, 2, 0, 3, 4, 4, 4, 0, 1, 2, 3],
   [1, 2, 0, 3, 0, 1, 0, 1, 4, 4, 3, 2],
   [3, 4, 2, 4, 1, 0, 5, 5, 3, 2, 1, 0],
   [2, 3, 1, 4, 0, 5, 0, 0, 4, 3, 2, 1],
   [3, 4, 2, 4, 1, 5, 0, 0, 3, 2, 1, 0],
   [2, 1, 3, 0, 4, 3, 4, 3, 0, 5, 1, 2],
   [3, 2, 4, 1, 4, 2, 3, 2, 5, 0, 0, 1],
   [4, 3, 4, 2, 3, 1, 2, 1, 1, 0, 0, 5],
   [4, 4, 3, 3, 2, 0, 1, 0, 2, 1, 5, 0]]

theorem noLabelled091 : Impossible labelled091 := by
  let site : Site → Site := ![0, 9, 5, 7, 6, 8, 1, 2, 10, 11, 4, 3]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart12) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude12

def labelled092 : Chart :=
  [[0, 0, 0, 1, 1, 3, 2, 4, 2, 2, 3, 4],
   [0, 0, 1, 0, 2, 2, 1, 3, 3, 3, 4, 4],
   [0, 1, 0, 2, 0, 4, 3, 4, 1, 1, 2, 3],
   [1, 0, 2, 0, 3, 1, 0, 2, 4, 4, 4, 3],
   [1, 2, 0, 3, 0, 4, 4, 3, 0, 0, 1, 2],
   [3, 2, 4, 1, 4, 0, 5, 5, 3, 3, 2, 1],
   [2, 1, 3, 0, 4, 5, 0, 1, 4, 4, 3, 2],
   [4, 3, 4, 2, 3, 5, 1, 0, 2, 2, 1, 0],
   [2, 3, 1, 4, 0, 3, 4, 2, 0, 5, 0, 1],
   [2, 3, 1, 4, 0, 3, 4, 2, 5, 0, 0, 1],
   [3, 4, 2, 4, 1, 2, 3, 1, 0, 0, 0, 5],
   [4, 4, 3, 3, 2, 1, 2, 0, 1, 1, 5, 0]]

theorem noLabelled092 : Impossible labelled092 := by
  let site : Site → Site := ![1, 7, 8, 9, 4, 5, 3, 0, 11, 10, 2, 6]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart41) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude41

def labelled093 : Chart :=
  [[0, 0, 0, 1, 1, 3, 2, 4, 2, 2, 3, 4],
   [0, 0, 1, 0, 2, 4, 1, 3, 3, 3, 2, 4],
   [0, 1, 0, 2, 0, 2, 3, 4, 1, 1, 4, 3],
   [1, 0, 2, 0, 3, 4, 0, 2, 4, 4, 1, 3],
   [1, 2, 0, 3, 0, 5, 4, 3, 0, 0, 4, 2],
   [3, 4, 2, 4, 5, 0, 3, 1, 0, 0, 2, 0],
   [2, 1, 3, 0, 4, 3, 0, 5, 4, 4, 0, 2],
   [4, 3, 4, 2, 3, 1, 5, 0, 2, 2, 0, 0],
   [2, 3, 1, 4, 0, 0, 4, 2, 0, 5, 3, 1],
   [2, 3, 1, 4, 0, 0, 4, 2, 5, 0, 3, 1],
   [3, 2, 4, 1, 4, 2, 0, 0, 3, 3, 0, 5],
   [4, 4, 3, 3, 2, 0, 2, 0, 1, 1, 5, 0]]

theorem noLabelled093 : Impossible labelled093 := by
  let site : Site → Site := ![0, 6, 8, 9, 11, 7, 4, 3, 1, 2, 10, 5]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart45) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude45

def labelled094 : Chart :=
  [[0, 0, 0, 1, 1, 3, 2, 4, 2, 2, 3, 4],
   [0, 0, 1, 0, 2, 4, 3, 4, 1, 1, 2, 3],
   [0, 1, 0, 2, 0, 2, 1, 3, 3, 3, 4, 4],
   [1, 0, 2, 0, 3, 4, 4, 3, 0, 0, 1, 2],
   [1, 2, 0, 3, 0, 1, 0, 2, 4, 4, 4, 3],
   [3, 4, 2, 4, 1, 0, 5, 5, 3, 3, 2, 1],
   [2, 3, 1, 4, 0, 5, 0, 1, 4, 4, 3, 2],
   [4, 4, 3, 3, 2, 5, 1, 0, 2, 2, 1, 0],
   [2, 1, 3, 0, 4, 3, 4, 2, 0, 5, 0, 1],
   [2, 1, 3, 0, 4, 3, 4, 2, 5, 0, 0, 1],
   [3, 2, 4, 1, 4, 2, 3, 1, 0, 0, 0, 5],
   [4, 3, 4, 2, 3, 1, 2, 0, 1, 1, 5, 0]]

theorem noLabelled094 : Impossible labelled094 := by
  let site : Site → Site := ![2, 7, 8, 9, 3, 5, 4, 0, 11, 10, 1, 6]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart41) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude41

def labelled095 : Chart :=
  [[0, 0, 0, 1, 1, 3, 2, 4, 2, 3, 4, 4],
   [0, 0, 1, 0, 2, 2, 1, 3, 3, 4, 4, 4],
   [0, 1, 0, 2, 0, 4, 3, 4, 1, 2, 3, 3],
   [1, 0, 2, 0, 3, 1, 0, 2, 4, 4, 3, 3],
   [1, 2, 0, 3, 0, 4, 4, 3, 0, 1, 2, 2],
   [3, 2, 4, 1, 4, 0, 5, 5, 3, 2, 1, 1],
   [2, 1, 3, 0, 4, 5, 0, 1, 4, 3, 2, 2],
   [4, 3, 4, 2, 3, 5, 1, 0, 2, 1, 0, 0],
   [2, 3, 1, 4, 0, 3, 4, 2, 0, 5, 1, 1],
   [3, 4, 2, 4, 1, 2, 3, 1, 5, 0, 0, 0],
   [4, 4, 3, 3, 2, 1, 2, 0, 1, 0, 0, 5],
   [4, 4, 3, 3, 2, 1, 2, 0, 1, 0, 5, 0]]

theorem noLabelled095 : Impossible labelled095 := by
  let site : Site → Site := ![4, 1, 10, 11, 5, 6, 9, 0, 2, 8, 3, 7]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart59) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude59

def labelled096 : Chart :=
  [[0, 0, 0, 1, 1, 3, 2, 4, 2, 3, 4, 4],
   [0, 0, 1, 0, 2, 4, 3, 4, 1, 2, 3, 3],
   [0, 1, 0, 2, 0, 2, 1, 3, 3, 4, 4, 4],
   [1, 0, 2, 0, 3, 4, 4, 3, 0, 1, 2, 2],
   [1, 2, 0, 3, 0, 1, 0, 2, 4, 4, 3, 3],
   [3, 4, 2, 4, 1, 0, 5, 5, 3, 2, 1, 1],
   [2, 3, 1, 4, 0, 5, 0, 1, 4, 3, 2, 2],
   [4, 4, 3, 3, 2, 5, 1, 0, 2, 1, 0, 0],
   [2, 1, 3, 0, 4, 3, 4, 2, 0, 5, 1, 1],
   [3, 2, 4, 1, 4, 2, 3, 1, 5, 0, 0, 0],
   [4, 3, 4, 2, 3, 1, 2, 0, 1, 0, 0, 5],
   [4, 3, 4, 2, 3, 1, 2, 0, 1, 0, 5, 0]]

theorem noLabelled096 : Impossible labelled096 := by
  let site : Site → Site := ![3, 2, 10, 11, 5, 6, 9, 0, 1, 8, 4, 7]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart59) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude59

def labelled097 : Chart :=
  [[0, 0, 0, 1, 1, 3, 2, 4, 2, 4, 3, 3],
   [0, 0, 1, 0, 2, 4, 1, 3, 3, 4, 2, 2],
   [0, 1, 0, 2, 0, 2, 3, 4, 1, 3, 4, 4],
   [1, 0, 2, 0, 3, 4, 0, 2, 4, 3, 1, 1],
   [1, 2, 0, 3, 0, 5, 4, 3, 0, 2, 4, 4],
   [3, 4, 2, 4, 5, 0, 3, 1, 0, 0, 2, 2],
   [2, 1, 3, 0, 4, 3, 0, 5, 4, 2, 0, 0],
   [4, 3, 4, 2, 3, 1, 5, 0, 2, 0, 0, 0],
   [2, 3, 1, 4, 0, 0, 4, 2, 0, 5, 3, 3],
   [4, 4, 3, 3, 2, 0, 2, 0, 5, 0, 1, 1],
   [3, 2, 4, 1, 4, 2, 0, 0, 3, 1, 0, 5],
   [3, 2, 4, 1, 4, 2, 0, 0, 3, 1, 5, 0]]

theorem noLabelled097 : Impossible labelled097 := by
  let site : Site → Site := ![1, 4, 10, 11, 9, 5, 6, 2, 0, 3, 8, 7]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart45) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude45

def labelled098 : Chart :=
  [[0, 0, 0, 1, 1, 3, 3, 3, 2, 4, 2, 4],
   [0, 0, 1, 0, 2, 2, 2, 4, 1, 4, 3, 3],
   [0, 1, 0, 2, 0, 4, 4, 2, 3, 3, 1, 4],
   [1, 0, 2, 0, 3, 1, 1, 4, 0, 3, 4, 2],
   [1, 2, 0, 3, 0, 4, 4, 1, 4, 2, 0, 3],
   [3, 2, 4, 1, 4, 0, 5, 5, 0, 1, 3, 0],
   [3, 2, 4, 1, 4, 5, 0, 2, 0, 1, 3, 0],
   [3, 4, 2, 4, 1, 5, 2, 0, 3, 0, 0, 1],
   [2, 1, 3, 0, 4, 0, 0, 3, 0, 5, 4, 1],
   [4, 4, 3, 3, 2, 1, 1, 0, 5, 0, 1, 0],
   [2, 3, 1, 4, 0, 3, 3, 0, 4, 1, 0, 5],
   [4, 3, 4, 2, 3, 0, 0, 1, 1, 0, 5, 0]]

theorem noLabelled098 : Impossible labelled098 := by
  let site : Site → Site := ![11, 9, 5, 6, 7, 8, 10, 3, 4, 1, 2, 0]
  let hue : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]
  apply impossible_of_relabelling (new := chart10) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude10

def labelled099 : Chart :=
  [[0, 0, 0, 1, 1, 3, 3, 3, 2, 4, 2, 4],
   [0, 0, 1, 0, 2, 4, 2, 4, 1, 4, 3, 3],
   [0, 1, 0, 2, 0, 2, 4, 2, 3, 3, 1, 4],
   [1, 0, 2, 0, 3, 4, 1, 4, 0, 3, 4, 2],
   [1, 2, 0, 3, 0, 1, 4, 1, 4, 2, 0, 3],
   [3, 4, 2, 4, 1, 0, 5, 5, 3, 0, 0, 1],
   [3, 2, 4, 1, 4, 5, 0, 2, 0, 1, 3, 0],
   [3, 4, 2, 4, 1, 5, 2, 0, 3, 0, 0, 1],
   [2, 1, 3, 0, 4, 3, 0, 3, 0, 5, 4, 1],
   [4, 4, 3, 3, 2, 0, 1, 0, 5, 0, 1, 0],
   [2, 3, 1, 4, 0, 0, 3, 0, 4, 1, 0, 5],
   [4, 3, 4, 2, 3, 1, 0, 1, 1, 0, 5, 0]]

theorem noLabelled099 : Impossible labelled099 := by
  let site : Site → Site := ![9, 11, 5, 7, 6, 10, 8, 4, 3, 2, 1, 0]
  let hue : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]
  apply impossible_of_relabelling (new := chart10) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude10

end Erdos132.FourEdgeObstructions
