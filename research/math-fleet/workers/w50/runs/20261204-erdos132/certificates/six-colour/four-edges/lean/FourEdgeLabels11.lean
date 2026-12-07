import FourEdgeCase05
import FourEdgeCase13
import FourEdgeCase15
import FourEdgeCase23
import FourEdgeCase25
import FourEdgeCase26
import FourEdgeCase43
import FourEdgeCase53
import FourEdgeCase57

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def labelled110 : Chart :=
  [[0, 0, 0, 1, 1, 4, 4, 4, 2, 3, 2, 3],
   [0, 0, 1, 0, 2, 3, 3, 4, 1, 2, 3, 4],
   [0, 1, 0, 2, 0, 4, 4, 3, 3, 4, 1, 2],
   [1, 0, 2, 0, 3, 2, 2, 3, 0, 1, 4, 4],
   [1, 2, 0, 3, 0, 3, 3, 2, 4, 4, 0, 1],
   [4, 3, 4, 2, 3, 0, 5, 5, 1, 0, 2, 1],
   [4, 3, 4, 2, 3, 5, 0, 0, 1, 0, 2, 1],
   [4, 4, 3, 3, 2, 5, 0, 0, 2, 1, 1, 0],
   [2, 1, 3, 0, 4, 1, 1, 2, 0, 5, 4, 3],
   [3, 2, 4, 1, 4, 0, 0, 1, 5, 0, 3, 2],
   [2, 3, 1, 4, 0, 2, 2, 1, 4, 3, 0, 5],
   [3, 4, 2, 4, 1, 1, 1, 0, 3, 2, 5, 0]]

theorem noLabelled110 : Impossible labelled110 := by
  let site : Site → Site := ![4, 3, 5, 6, 7, 1, 2, 10, 8, 9, 11, 0]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart23) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude23

def labelled111 : Chart :=
  [[0, 0, 0, 1, 1, 4, 4, 4, 2, 3, 2, 3],
   [0, 0, 1, 0, 2, 4, 3, 4, 1, 2, 3, 4],
   [0, 1, 0, 2, 0, 3, 4, 3, 3, 4, 1, 2],
   [1, 0, 2, 0, 3, 3, 2, 3, 0, 1, 4, 4],
   [1, 2, 0, 3, 0, 2, 3, 2, 4, 4, 0, 1],
   [4, 4, 3, 3, 2, 0, 5, 5, 2, 1, 1, 0],
   [4, 3, 4, 2, 3, 5, 0, 0, 1, 0, 2, 1],
   [4, 4, 3, 3, 2, 5, 0, 0, 2, 1, 1, 0],
   [2, 1, 3, 0, 4, 2, 1, 2, 0, 5, 4, 3],
   [3, 2, 4, 1, 4, 1, 0, 1, 5, 0, 3, 2],
   [2, 3, 1, 4, 0, 1, 2, 1, 4, 3, 0, 5],
   [3, 4, 2, 4, 1, 0, 1, 0, 3, 2, 5, 0]]

theorem noLabelled111 : Impossible labelled111 := by
  let site : Site → Site := ![3, 4, 5, 7, 6, 2, 1, 8, 10, 11, 9, 0]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart23) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude23

def labelled112 : Chart :=
  [[0, 0, 0, 1, 2, 1, 1, 3, 2, 4, 3, 4],
   [0, 0, 1, 0, 3, 2, 2, 4, 1, 3, 2, 4],
   [0, 1, 0, 2, 1, 0, 0, 2, 3, 4, 4, 3],
   [1, 0, 2, 0, 4, 3, 3, 4, 0, 2, 1, 3],
   [2, 3, 1, 4, 0, 0, 0, 0, 4, 2, 3, 1],
   [1, 2, 0, 3, 0, 0, 5, 5, 4, 3, 4, 2],
   [1, 2, 0, 3, 0, 5, 0, 1, 4, 3, 4, 2],
   [3, 4, 2, 4, 0, 5, 1, 0, 3, 1, 2, 0],
   [2, 1, 3, 0, 4, 4, 4, 3, 0, 5, 0, 2],
   [4, 3, 4, 2, 2, 3, 3, 1, 5, 0, 0, 0],
   [3, 2, 4, 1, 3, 4, 4, 2, 0, 0, 0, 5],
   [4, 4, 3, 3, 1, 2, 2, 0, 2, 0, 5, 0]]

theorem noLabelled112 : Impossible labelled112 := by
  let site : Site → Site := ![1, 10, 5, 6, 7, 11, 2, 8, 3, 0, 9, 4]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart13) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude13

def labelled113 : Chart :=
  [[0, 0, 0, 1, 2, 2, 2, 4, 1, 3, 3, 4],
   [0, 0, 1, 0, 3, 1, 1, 3, 2, 4, 2, 4],
   [0, 1, 0, 2, 1, 3, 3, 4, 0, 2, 4, 3],
   [1, 0, 2, 0, 4, 0, 0, 2, 3, 4, 1, 3],
   [2, 3, 1, 4, 0, 4, 4, 2, 0, 0, 3, 1],
   [2, 1, 3, 0, 4, 0, 5, 5, 4, 3, 0, 2],
   [2, 1, 3, 0, 4, 5, 0, 1, 4, 3, 0, 2],
   [4, 3, 4, 2, 2, 5, 1, 0, 3, 1, 0, 0],
   [1, 2, 0, 3, 0, 4, 4, 3, 0, 5, 4, 2],
   [3, 4, 2, 4, 0, 3, 3, 1, 5, 0, 2, 0],
   [3, 2, 4, 1, 3, 0, 0, 0, 4, 2, 0, 5],
   [4, 4, 3, 3, 1, 2, 2, 0, 2, 0, 5, 0]]

theorem noLabelled113 : Impossible labelled113 := by
  let site : Site → Site := ![0, 4, 5, 6, 7, 11, 3, 8, 2, 1, 9, 10]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart25) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude25

def labelled114 : Chart :=
  [[0, 0, 0, 1, 2, 3, 1, 3, 2, 4, 3, 4],
   [0, 0, 1, 0, 3, 4, 2, 4, 1, 3, 2, 4],
   [0, 1, 0, 2, 1, 2, 0, 2, 3, 4, 4, 3],
   [1, 0, 2, 0, 4, 4, 3, 4, 0, 2, 1, 3],
   [2, 3, 1, 4, 0, 0, 0, 0, 4, 2, 3, 1],
   [3, 4, 2, 4, 0, 0, 5, 5, 3, 1, 2, 0],
   [1, 2, 0, 3, 0, 5, 0, 1, 4, 3, 4, 2],
   [3, 4, 2, 4, 0, 5, 1, 0, 3, 1, 2, 0],
   [2, 1, 3, 0, 4, 3, 4, 3, 0, 5, 0, 2],
   [4, 3, 4, 2, 2, 1, 3, 1, 5, 0, 0, 0],
   [3, 2, 4, 1, 3, 2, 4, 2, 0, 0, 0, 5],
   [4, 4, 3, 3, 1, 0, 2, 0, 2, 0, 5, 0]]

theorem noLabelled114 : Impossible labelled114 := by
  let site : Site → Site := ![10, 1, 5, 7, 6, 2, 11, 3, 8, 9, 0, 4]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart15) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude15

def labelled115 : Chart :=
  [[0, 0, 0, 1, 2, 3, 1, 4, 2, 2, 3, 4],
   [0, 0, 1, 0, 3, 4, 2, 3, 1, 1, 2, 4],
   [0, 1, 0, 2, 1, 2, 0, 4, 3, 3, 4, 3],
   [1, 0, 2, 0, 4, 4, 3, 2, 0, 0, 1, 3],
   [2, 3, 1, 4, 0, 0, 0, 2, 4, 4, 3, 1],
   [3, 4, 2, 4, 0, 0, 5, 5, 3, 3, 2, 0],
   [1, 2, 0, 3, 0, 5, 0, 3, 4, 4, 4, 2],
   [4, 3, 4, 2, 2, 5, 3, 0, 1, 1, 0, 0],
   [2, 1, 3, 0, 4, 3, 4, 1, 0, 5, 0, 2],
   [2, 1, 3, 0, 4, 3, 4, 1, 5, 0, 0, 2],
   [3, 2, 4, 1, 3, 2, 4, 0, 0, 0, 0, 5],
   [4, 4, 3, 3, 1, 0, 2, 0, 2, 2, 5, 0]]

theorem noLabelled115 : Impossible labelled115 := by
  let site : Site → Site := ![4, 3, 8, 9, 5, 6, 1, 10, 11, 2, 0, 7]
  let hue : Fin 6 → Fin 6 := ![4, 0, 5, 3, 1, 2]
  apply impossible_of_relabelling (new := chart57) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude57

def labelled116 : Chart :=
  [[0, 0, 0, 1, 2, 3, 2, 4, 1, 1, 3, 4],
   [0, 0, 1, 0, 3, 2, 1, 3, 2, 2, 4, 4],
   [0, 1, 0, 2, 1, 4, 3, 4, 0, 0, 2, 3],
   [1, 0, 2, 0, 4, 1, 0, 2, 3, 3, 4, 3],
   [2, 3, 1, 4, 0, 3, 4, 2, 0, 0, 0, 1],
   [3, 2, 4, 1, 3, 0, 5, 5, 4, 4, 2, 1],
   [2, 1, 3, 0, 4, 5, 0, 1, 4, 4, 3, 2],
   [4, 3, 4, 2, 2, 5, 1, 0, 3, 3, 1, 0],
   [1, 2, 0, 3, 0, 4, 4, 3, 0, 5, 1, 2],
   [1, 2, 0, 3, 0, 4, 4, 3, 5, 0, 1, 2],
   [3, 4, 2, 4, 0, 2, 3, 1, 1, 1, 0, 5],
   [4, 4, 3, 3, 1, 1, 2, 0, 2, 2, 5, 0]]

theorem noLabelled116 : Impossible labelled116 := by
  let site : Site → Site := ![1, 5, 8, 9, 10, 11, 2, 6, 3, 0, 7, 4]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart53) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude53

def labelled117 : Chart :=
  [[0, 0, 0, 1, 2, 3, 3, 4, 1, 3, 2, 4],
   [0, 0, 1, 0, 3, 2, 2, 4, 2, 4, 1, 3],
   [0, 1, 0, 2, 1, 4, 4, 3, 0, 2, 3, 4],
   [1, 0, 2, 0, 4, 1, 1, 3, 3, 4, 0, 2],
   [2, 3, 1, 4, 0, 3, 3, 1, 0, 0, 4, 2],
   [3, 2, 4, 1, 3, 0, 5, 5, 4, 2, 0, 0],
   [3, 2, 4, 1, 3, 5, 0, 1, 4, 2, 0, 0],
   [4, 4, 3, 3, 1, 5, 1, 0, 2, 0, 2, 0],
   [1, 2, 0, 3, 0, 4, 4, 2, 0, 5, 4, 3],
   [3, 4, 2, 4, 0, 2, 2, 0, 5, 0, 3, 1],
   [2, 1, 3, 0, 4, 0, 0, 2, 4, 3, 0, 5],
   [4, 3, 4, 2, 2, 0, 0, 0, 3, 1, 5, 0]]

theorem noLabelled117 : Impossible labelled117 := by
  let site : Site → Site := ![11, 5, 6, 7, 10, 9, 3, 4, 1, 8, 0, 2]
  let hue : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]
  apply impossible_of_relabelling (new := chart05) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude05

def labelled118 : Chart :=
  [[0, 0, 0, 1, 2, 4, 1, 2, 3, 3, 4, 4],
   [0, 0, 1, 0, 3, 4, 2, 1, 2, 4, 3, 3],
   [0, 1, 0, 2, 1, 3, 0, 3, 4, 2, 4, 4],
   [1, 0, 2, 0, 4, 3, 3, 0, 1, 4, 2, 2],
   [2, 3, 1, 4, 0, 1, 0, 4, 3, 0, 2, 2],
   [4, 4, 3, 3, 1, 0, 5, 5, 1, 0, 0, 0],
   [1, 2, 0, 3, 0, 5, 0, 4, 4, 1, 3, 3],
   [2, 1, 3, 0, 4, 5, 4, 0, 0, 3, 1, 1],
   [3, 2, 4, 1, 3, 1, 4, 0, 0, 5, 0, 0],
   [3, 4, 2, 4, 0, 0, 1, 3, 5, 0, 1, 1],
   [4, 3, 4, 2, 2, 0, 3, 1, 0, 1, 0, 5],
   [4, 3, 4, 2, 2, 0, 3, 1, 0, 1, 5, 0]]

theorem noLabelled118 : Impossible labelled118 := by
  let site : Site → Site := ![5, 9, 10, 11, 4, 8, 6, 7, 2, 3, 0, 1]
  let hue : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]
  apply impossible_of_relabelling (new := chart26) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude26

def labelled119 : Chart :=
  [[0, 0, 0, 1, 2, 4, 2, 3, 1, 1, 3, 4],
   [0, 0, 1, 0, 3, 3, 1, 4, 2, 2, 2, 4],
   [0, 1, 0, 2, 1, 4, 3, 2, 0, 0, 4, 3],
   [1, 0, 2, 0, 4, 2, 0, 4, 3, 3, 1, 3],
   [2, 3, 1, 4, 0, 2, 4, 0, 0, 0, 3, 1],
   [4, 3, 4, 2, 2, 0, 5, 5, 3, 3, 0, 0],
   [2, 1, 3, 0, 4, 5, 0, 3, 4, 4, 0, 2],
   [3, 4, 2, 4, 0, 5, 3, 0, 1, 1, 2, 0],
   [1, 2, 0, 3, 0, 3, 4, 1, 0, 5, 4, 2],
   [1, 2, 0, 3, 0, 3, 4, 1, 5, 0, 4, 2],
   [3, 2, 4, 1, 3, 0, 0, 2, 4, 4, 0, 5],
   [4, 4, 3, 3, 1, 0, 2, 0, 2, 2, 5, 0]]

theorem noLabelled119 : Impossible labelled119 := by
  let site : Site → Site := ![1, 10, 8, 9, 7, 11, 2, 6, 3, 0, 5, 4]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart43) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude43

end Erdos132.FourEdgeObstructions
