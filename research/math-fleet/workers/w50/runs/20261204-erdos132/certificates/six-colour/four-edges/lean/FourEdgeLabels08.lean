import FourEdgeCase04
import FourEdgeCase14
import FourEdgeCase16
import FourEdgeCase39
import FourEdgeCase42
import FourEdgeCase55

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def labelled080 : Chart :=
  [[0, 0, 0, 0, 1, 2, 3, 0, 0, 1, 2, 1],
   [0, 0, 0, 0, 2, 1, 1, 1, 2, 3, 0, 0],
   [0, 0, 0, 1, 0, 0, 2, 2, 1, 2, 1, 2],
   [0, 0, 1, 0, 3, 3, 3, 0, 1, 3, 1, 0],
   [1, 2, 0, 3, 0, 0, 3, 3, 2, 1, 3, 4],
   [2, 1, 0, 3, 0, 0, 1, 4, 3, 3, 2, 3],
   [3, 1, 2, 3, 3, 1, 0, 5, 5, 4, 0, 2],
   [0, 1, 2, 0, 3, 4, 5, 0, 0, 2, 3, 2],
   [0, 2, 1, 1, 2, 3, 5, 0, 0, 0, 4, 3],
   [1, 3, 2, 3, 1, 3, 4, 2, 0, 0, 5, 5],
   [2, 0, 1, 1, 3, 2, 0, 3, 4, 5, 0, 0],
   [1, 0, 2, 0, 4, 3, 2, 2, 3, 5, 0, 0]]

theorem noLabelled080 : Impossible labelled080 := by
  let site : Site → Site := ![0, 3, 1, 7, 2, 8, 11, 4, 9, 10, 5, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart04) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude04

def labelled081 : Chart :=
  [[0, 0, 0, 0, 1, 2, 3, 0, 0, 1, 2, 1],
   [0, 0, 0, 0, 2, 1, 1, 2, 1, 3, 0, 0],
   [0, 0, 0, 1, 0, 0, 2, 1, 2, 2, 1, 2],
   [0, 0, 1, 0, 3, 3, 3, 1, 0, 3, 1, 0],
   [1, 2, 0, 3, 0, 0, 3, 2, 3, 1, 3, 4],
   [2, 1, 0, 3, 0, 0, 1, 3, 4, 3, 2, 3],
   [3, 1, 2, 3, 3, 1, 0, 5, 5, 4, 0, 2],
   [0, 2, 1, 1, 2, 3, 5, 0, 0, 0, 4, 3],
   [0, 1, 2, 0, 3, 4, 5, 0, 0, 2, 3, 2],
   [1, 3, 2, 3, 1, 3, 4, 0, 2, 0, 5, 5],
   [2, 0, 1, 1, 3, 2, 0, 4, 3, 5, 0, 0],
   [1, 0, 2, 0, 4, 3, 2, 3, 2, 5, 0, 0]]

theorem noLabelled081 : Impossible labelled081 := by
  let site : Site → Site := ![0, 3, 1, 8, 2, 7, 11, 4, 9, 10, 5, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart04) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude04

def labelled082 : Chart :=
  [[0, 0, 0, 1, 1, 1, 2, 3, 2, 3, 4, 4],
   [0, 0, 1, 0, 2, 2, 1, 2, 3, 4, 3, 4],
   [0, 1, 0, 2, 0, 0, 3, 4, 1, 2, 4, 3],
   [1, 0, 2, 0, 3, 3, 0, 1, 4, 4, 2, 3],
   [1, 2, 0, 3, 0, 5, 4, 4, 0, 1, 3, 2],
   [1, 2, 0, 3, 5, 0, 4, 4, 0, 1, 3, 2],
   [2, 1, 3, 0, 4, 4, 0, 5, 4, 3, 1, 2],
   [3, 2, 4, 1, 4, 4, 5, 0, 3, 2, 0, 1],
   [2, 3, 1, 4, 0, 0, 4, 3, 0, 5, 2, 1],
   [3, 4, 2, 4, 1, 1, 3, 2, 5, 0, 1, 0],
   [4, 3, 4, 2, 3, 3, 1, 0, 2, 1, 0, 5],
   [4, 4, 3, 3, 2, 2, 2, 1, 1, 0, 5, 0]]

theorem noLabelled082 : Impossible labelled082 := by
  let site : Site → Site := ![3, 11, 4, 5, 2, 10, 6, 1, 9, 8, 0, 7]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart42) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude42

def labelled083 : Chart :=
  [[0, 0, 0, 1, 1, 1, 2, 4, 2, 4, 3, 3],
   [0, 0, 1, 0, 2, 2, 1, 4, 3, 3, 2, 4],
   [0, 1, 0, 2, 0, 0, 3, 3, 1, 4, 4, 2],
   [1, 0, 2, 0, 3, 3, 0, 3, 4, 2, 1, 4],
   [1, 2, 0, 3, 0, 5, 4, 2, 0, 3, 4, 1],
   [1, 2, 0, 3, 5, 0, 4, 2, 0, 3, 4, 1],
   [2, 1, 3, 0, 4, 4, 0, 5, 4, 1, 0, 3],
   [4, 4, 3, 3, 2, 2, 5, 0, 1, 0, 1, 0],
   [2, 3, 1, 4, 0, 0, 4, 1, 0, 5, 3, 0],
   [4, 3, 4, 2, 3, 3, 1, 0, 5, 0, 0, 1],
   [3, 2, 4, 1, 4, 4, 0, 1, 3, 0, 0, 5],
   [3, 4, 2, 4, 1, 1, 3, 0, 0, 1, 5, 0]]

theorem noLabelled083 : Impossible labelled083 := by
  let site : Site → Site := ![0, 3, 4, 5, 10, 11, 7, 9, 8, 6, 2, 1]
  let hue : Fin 6 → Fin 6 := ![1, 3, 5, 4, 2, 0]
  apply impossible_of_relabelling (new := chart55) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude55

def labelled084 : Chart :=
  [[0, 0, 0, 1, 1, 2, 2, 3, 2, 3, 4, 4],
   [0, 0, 1, 0, 2, 1, 1, 2, 3, 4, 3, 4],
   [0, 1, 0, 2, 0, 3, 3, 4, 1, 2, 4, 3],
   [1, 0, 2, 0, 3, 0, 0, 1, 4, 4, 2, 3],
   [1, 2, 0, 3, 0, 4, 4, 4, 0, 1, 3, 2],
   [2, 1, 3, 0, 4, 0, 5, 5, 4, 3, 1, 2],
   [2, 1, 3, 0, 4, 5, 0, 0, 4, 3, 1, 2],
   [3, 2, 4, 1, 4, 5, 0, 0, 3, 2, 0, 1],
   [2, 3, 1, 4, 0, 4, 4, 3, 0, 5, 2, 1],
   [3, 4, 2, 4, 1, 3, 3, 2, 5, 0, 1, 0],
   [4, 3, 4, 2, 3, 1, 1, 0, 2, 1, 0, 5],
   [4, 4, 3, 3, 2, 2, 2, 1, 1, 0, 5, 0]]

theorem noLabelled084 : Impossible labelled084 := by
  let site : Site → Site := ![9, 0, 5, 6, 7, 2, 8, 11, 1, 3, 10, 4]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart16) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude16

def labelled085 : Chart :=
  [[0, 0, 0, 1, 1, 2, 2, 3, 2, 3, 4, 4],
   [0, 0, 1, 0, 2, 3, 3, 4, 1, 2, 3, 4],
   [0, 1, 0, 2, 0, 1, 1, 2, 3, 4, 4, 3],
   [1, 0, 2, 0, 3, 4, 4, 4, 0, 1, 2, 3],
   [1, 2, 0, 3, 0, 0, 0, 1, 4, 4, 3, 2],
   [2, 3, 1, 4, 0, 0, 5, 5, 4, 3, 2, 1],
   [2, 3, 1, 4, 0, 5, 0, 0, 4, 3, 2, 1],
   [3, 4, 2, 4, 1, 5, 0, 0, 3, 2, 1, 0],
   [2, 1, 3, 0, 4, 4, 4, 3, 0, 5, 1, 2],
   [3, 2, 4, 1, 4, 3, 3, 2, 5, 0, 0, 1],
   [4, 3, 4, 2, 3, 2, 2, 1, 1, 0, 0, 5],
   [4, 4, 3, 3, 2, 1, 1, 0, 2, 1, 5, 0]]

theorem noLabelled085 : Impossible labelled085 := by
  let site : Site → Site := ![9, 0, 5, 6, 7, 1, 8, 10, 2, 4, 11, 3]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart16) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude16

def labelled086 : Chart :=
  [[0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4],
   [0, 0, 1, 0, 2, 3, 1, 2, 4, 4, 3, 4],
   [0, 1, 0, 2, 0, 1, 3, 4, 2, 2, 4, 3],
   [1, 0, 2, 0, 3, 4, 0, 1, 4, 4, 2, 3],
   [1, 2, 0, 3, 0, 5, 4, 4, 1, 1, 3, 2],
   [2, 3, 1, 4, 5, 0, 4, 3, 0, 0, 2, 1],
   [2, 1, 3, 0, 4, 4, 0, 5, 3, 3, 1, 2],
   [3, 2, 4, 1, 4, 3, 5, 0, 2, 2, 0, 1],
   [3, 4, 2, 4, 1, 0, 3, 2, 0, 5, 1, 0],
   [3, 4, 2, 4, 1, 0, 3, 2, 5, 0, 1, 0],
   [4, 3, 4, 2, 3, 2, 1, 0, 1, 1, 0, 5],
   [4, 4, 3, 3, 2, 1, 2, 1, 0, 0, 5, 0]]

theorem noLabelled086 : Impossible labelled086 := by
  let site : Site → Site := ![0, 7, 8, 9, 5, 6, 1, 2, 10, 11, 4, 3]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart39) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude39

def labelled087 : Chart :=
  [[0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 4],
   [0, 0, 1, 0, 2, 3, 1, 2, 4, 4, 3, 3],
   [0, 1, 0, 2, 0, 1, 3, 4, 2, 3, 4, 4],
   [1, 0, 2, 0, 3, 4, 0, 1, 4, 3, 2, 2],
   [1, 2, 0, 3, 0, 5, 4, 4, 1, 2, 3, 3],
   [2, 3, 1, 4, 5, 0, 4, 3, 0, 1, 2, 2],
   [2, 1, 3, 0, 4, 4, 0, 5, 3, 2, 1, 1],
   [3, 2, 4, 1, 4, 3, 5, 0, 2, 1, 0, 0],
   [3, 4, 2, 4, 1, 0, 3, 2, 0, 5, 1, 1],
   [4, 4, 3, 3, 2, 1, 2, 1, 5, 0, 0, 0],
   [4, 3, 4, 2, 3, 2, 1, 0, 1, 0, 0, 5],
   [4, 3, 4, 2, 3, 2, 1, 0, 1, 0, 5, 0]]

theorem noLabelled087 : Impossible labelled087 := by
  let site : Site → Site := ![1, 5, 10, 11, 7, 4, 0, 3, 8, 9, 6, 2]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart39) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude39

def labelled088 : Chart :=
  [[0, 0, 0, 1, 1, 2, 2, 4, 2, 4, 3, 3],
   [0, 0, 1, 0, 2, 1, 1, 4, 3, 3, 2, 4],
   [0, 1, 0, 2, 0, 3, 3, 3, 1, 4, 4, 2],
   [1, 0, 2, 0, 3, 0, 0, 3, 4, 2, 1, 4],
   [1, 2, 0, 3, 0, 4, 4, 2, 0, 3, 4, 1],
   [2, 1, 3, 0, 4, 0, 5, 5, 4, 1, 0, 3],
   [2, 1, 3, 0, 4, 5, 0, 2, 4, 1, 0, 3],
   [4, 4, 3, 3, 2, 5, 2, 0, 1, 0, 1, 0],
   [2, 3, 1, 4, 0, 4, 4, 1, 0, 5, 3, 0],
   [4, 3, 4, 2, 3, 1, 1, 0, 5, 0, 0, 1],
   [3, 2, 4, 1, 4, 0, 0, 1, 3, 0, 0, 5],
   [3, 4, 2, 4, 1, 3, 3, 0, 0, 1, 5, 0]]

theorem noLabelled088 : Impossible labelled088 := by
  let site : Site → Site := ![10, 9, 5, 6, 7, 3, 11, 1, 8, 0, 4, 2]
  let hue : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]
  apply impossible_of_relabelling (new := chart14) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude14

def labelled089 : Chart :=
  [[0, 0, 0, 1, 1, 2, 2, 4, 2, 4, 3, 3],
   [0, 0, 1, 0, 2, 3, 3, 3, 1, 4, 2, 4],
   [0, 1, 0, 2, 0, 1, 1, 4, 3, 3, 4, 2],
   [1, 0, 2, 0, 3, 4, 4, 2, 0, 3, 1, 4],
   [1, 2, 0, 3, 0, 0, 0, 3, 4, 2, 4, 1],
   [2, 3, 1, 4, 0, 0, 5, 5, 4, 1, 3, 0],
   [2, 3, 1, 4, 0, 5, 0, 2, 4, 1, 3, 0],
   [4, 3, 4, 2, 3, 5, 2, 0, 1, 0, 0, 1],
   [2, 1, 3, 0, 4, 4, 4, 1, 0, 5, 0, 3],
   [4, 4, 3, 3, 2, 1, 1, 0, 5, 0, 1, 0],
   [3, 2, 4, 1, 4, 3, 3, 0, 0, 1, 0, 5],
   [3, 4, 2, 4, 1, 0, 0, 1, 3, 0, 5, 0]]

theorem noLabelled089 : Impossible labelled089 := by
  let site : Site → Site := ![11, 9, 5, 6, 7, 4, 10, 2, 8, 0, 3, 1]
  let hue : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]
  apply impossible_of_relabelling (new := chart14) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude14

end Erdos132.FourEdgeObstructions
