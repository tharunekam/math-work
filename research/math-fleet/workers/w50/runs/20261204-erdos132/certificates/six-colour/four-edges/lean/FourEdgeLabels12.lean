import FourEdgeCase06
import FourEdgeCase08
import FourEdgeCase09
import FourEdgeCase17
import FourEdgeCase20
import FourEdgeCase22
import FourEdgeCase36
import FourEdgeCase38
import FourEdgeCase64

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def labelled120 : Chart :=
  [[0, 0, 0, 1, 2, 4, 2, 4, 1, 3, 3, 4],
   [0, 0, 1, 0, 3, 3, 1, 3, 2, 4, 2, 4],
   [0, 1, 0, 2, 1, 4, 3, 4, 0, 2, 4, 3],
   [1, 0, 2, 0, 4, 2, 0, 2, 3, 4, 1, 3],
   [2, 3, 1, 4, 0, 2, 4, 2, 0, 0, 3, 1],
   [4, 3, 4, 2, 2, 0, 5, 5, 3, 1, 0, 0],
   [2, 1, 3, 0, 4, 5, 0, 1, 4, 3, 0, 2],
   [4, 3, 4, 2, 2, 5, 1, 0, 3, 1, 0, 0],
   [1, 2, 0, 3, 0, 3, 4, 3, 0, 5, 4, 2],
   [3, 4, 2, 4, 0, 1, 3, 1, 5, 0, 2, 0],
   [3, 2, 4, 1, 3, 0, 0, 0, 4, 2, 0, 5],
   [4, 4, 3, 3, 1, 0, 2, 0, 2, 0, 5, 0]]

theorem noLabelled120 : Impossible labelled120 := by
  let site : Site → Site := ![10, 5, 7, 6, 11, 3, 9, 1, 4, 0, 8, 2]
  let hue : Fin 6 → Fin 6 := ![0, 5, 1, 2, 3, 4]
  apply impossible_of_relabelling (new := chart06) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude06

def labelled121 : Chart :=
  [[0, 0, 0, 1, 2, 4, 3, 4, 1, 1, 2, 3],
   [0, 0, 1, 0, 3, 4, 4, 3, 2, 2, 1, 2],
   [0, 1, 0, 2, 1, 3, 2, 4, 0, 0, 3, 4],
   [1, 0, 2, 0, 4, 3, 4, 2, 3, 3, 0, 1],
   [2, 3, 1, 4, 0, 1, 0, 2, 0, 0, 4, 3],
   [4, 4, 3, 3, 1, 0, 5, 5, 2, 2, 2, 1],
   [3, 4, 2, 4, 0, 5, 0, 1, 1, 1, 3, 2],
   [4, 3, 4, 2, 2, 5, 1, 0, 3, 3, 1, 0],
   [1, 2, 0, 3, 0, 2, 1, 3, 0, 5, 4, 4],
   [1, 2, 0, 3, 0, 2, 1, 3, 5, 0, 4, 4],
   [2, 1, 3, 0, 4, 2, 3, 1, 4, 4, 0, 5],
   [3, 2, 4, 1, 3, 1, 2, 0, 4, 4, 5, 0]]

theorem noLabelled121 : Impossible labelled121 := by
  let site : Site → Site := ![3, 5, 8, 9, 2, 7, 10, 1, 6, 4, 0, 11]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart38) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude38

def labelled122 : Chart :=
  [[0, 0, 0, 1, 2, 4, 3, 4, 1, 3, 2, 4],
   [0, 0, 1, 0, 3, 4, 2, 4, 2, 4, 1, 3],
   [0, 1, 0, 2, 1, 3, 4, 3, 0, 2, 3, 4],
   [1, 0, 2, 0, 4, 3, 1, 3, 3, 4, 0, 2],
   [2, 3, 1, 4, 0, 1, 3, 1, 0, 0, 4, 2],
   [4, 4, 3, 3, 1, 0, 5, 5, 2, 0, 2, 0],
   [3, 2, 4, 1, 3, 5, 0, 1, 4, 2, 0, 0],
   [4, 4, 3, 3, 1, 5, 1, 0, 2, 0, 2, 0],
   [1, 2, 0, 3, 0, 2, 4, 2, 0, 5, 4, 3],
   [3, 4, 2, 4, 0, 0, 2, 0, 5, 0, 3, 1],
   [2, 1, 3, 0, 4, 2, 0, 2, 4, 3, 0, 5],
   [4, 3, 4, 2, 2, 0, 0, 0, 3, 1, 5, 0]]

theorem noLabelled122 : Impossible labelled122 := by
  let site : Site → Site := ![8, 1, 5, 7, 6, 10, 9, 0, 2, 4, 3, 11]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart17) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude17

def labelled123 : Chart :=
  [[0, 0, 0, 1, 3, 1, 1, 2, 2, 3, 4, 4],
   [0, 0, 1, 0, 4, 2, 2, 3, 1, 2, 3, 4],
   [0, 1, 0, 2, 2, 0, 0, 1, 3, 4, 4, 3],
   [1, 0, 2, 0, 4, 3, 3, 4, 0, 1, 2, 3],
   [3, 4, 2, 4, 0, 1, 1, 0, 3, 2, 1, 0],
   [1, 2, 0, 3, 1, 0, 5, 5, 4, 4, 3, 2],
   [1, 2, 0, 3, 1, 5, 0, 0, 4, 4, 3, 2],
   [2, 3, 1, 4, 0, 5, 0, 0, 4, 3, 2, 1],
   [2, 1, 3, 0, 3, 4, 4, 4, 0, 5, 1, 2],
   [3, 2, 4, 1, 2, 4, 4, 3, 5, 0, 0, 1],
   [4, 3, 4, 2, 1, 3, 3, 2, 1, 0, 0, 5],
   [4, 4, 3, 3, 0, 2, 2, 1, 2, 1, 5, 0]]

theorem noLabelled123 : Impossible labelled123 := by
  let site : Site → Site := ![8, 5, 6, 7, 9, 3, 2, 4, 10, 1, 0, 11]
  let hue : Fin 6 → Fin 6 := ![4, 5, 0, 3, 1, 2]
  apply impossible_of_relabelling (new := chart09) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude09

def labelled124 : Chart :=
  [[0, 0, 0, 1, 3, 1, 1, 3, 2, 4, 2, 4],
   [0, 0, 1, 0, 3, 2, 2, 4, 1, 3, 4, 2],
   [0, 1, 0, 2, 4, 0, 0, 3, 4, 2, 1, 3],
   [1, 0, 2, 0, 4, 4, 4, 2, 0, 3, 3, 1],
   [3, 3, 4, 4, 0, 2, 2, 0, 2, 0, 1, 1],
   [1, 2, 0, 4, 2, 0, 5, 5, 3, 1, 0, 3],
   [1, 2, 0, 4, 2, 5, 0, 4, 3, 1, 0, 3],
   [3, 4, 3, 2, 0, 5, 4, 0, 1, 1, 2, 0],
   [2, 1, 4, 0, 2, 3, 3, 1, 0, 5, 3, 0],
   [4, 3, 2, 3, 0, 1, 1, 1, 5, 0, 0, 2],
   [2, 4, 1, 3, 1, 0, 0, 2, 3, 0, 0, 5],
   [4, 2, 3, 1, 1, 3, 3, 0, 0, 2, 5, 0]]

theorem noLabelled124 : Impossible labelled124 := by
  let site : Site → Site := ![11, 2, 5, 6, 7, 8, 10, 0, 4, 3, 1, 9]
  let hue : Fin 6 → Fin 6 := ![3, 0, 5, 4, 1, 2]
  apply impossible_of_relabelling (new := chart20) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude20

def labelled125 : Chart :=
  [[0, 0, 0, 1, 3, 2, 1, 2, 2, 3, 4, 4],
   [0, 0, 1, 0, 4, 3, 2, 3, 1, 2, 3, 4],
   [0, 1, 0, 2, 2, 1, 0, 1, 3, 4, 4, 3],
   [1, 0, 2, 0, 4, 4, 3, 4, 0, 1, 2, 3],
   [3, 4, 2, 4, 0, 0, 1, 0, 3, 2, 1, 0],
   [2, 3, 1, 4, 0, 0, 5, 5, 4, 3, 2, 1],
   [1, 2, 0, 3, 1, 5, 0, 0, 4, 4, 3, 2],
   [2, 3, 1, 4, 0, 5, 0, 0, 4, 3, 2, 1],
   [2, 1, 3, 0, 3, 4, 4, 4, 0, 5, 1, 2],
   [3, 2, 4, 1, 2, 3, 4, 3, 5, 0, 0, 1],
   [4, 3, 4, 2, 1, 2, 3, 2, 1, 0, 0, 5],
   [4, 4, 3, 3, 0, 1, 2, 1, 2, 1, 5, 0]]

theorem noLabelled125 : Impossible labelled125 := by
  let site : Site → Site := ![1, 10, 5, 7, 6, 9, 3, 0, 11, 4, 2, 8]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart22) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude22

def labelled126 : Chart :=
  [[0, 0, 0, 1, 3, 2, 1, 4, 2, 2, 3, 4],
   [0, 0, 1, 0, 3, 4, 2, 3, 1, 1, 4, 2],
   [0, 1, 0, 2, 4, 1, 0, 2, 4, 4, 3, 3],
   [1, 0, 2, 0, 4, 3, 4, 3, 0, 0, 2, 1],
   [3, 3, 4, 4, 0, 1, 2, 0, 2, 2, 0, 1],
   [2, 4, 1, 3, 1, 0, 5, 5, 3, 3, 2, 4],
   [1, 2, 0, 4, 2, 5, 0, 1, 3, 3, 4, 3],
   [4, 3, 2, 3, 0, 5, 1, 0, 4, 4, 1, 2],
   [2, 1, 4, 0, 2, 3, 3, 4, 0, 5, 1, 0],
   [2, 1, 4, 0, 2, 3, 3, 4, 5, 0, 1, 0],
   [3, 4, 3, 2, 0, 2, 4, 1, 1, 1, 0, 5],
   [4, 2, 3, 1, 1, 4, 3, 2, 0, 0, 5, 0]]

theorem noLabelled126 : Impossible labelled126 := by
  let site : Site → Site := ![7, 0, 8, 9, 11, 2, 5, 4, 1, 3, 10, 6]
  let hue : Fin 6 → Fin 6 := ![4, 2, 5, 0, 3, 1]
  apply impossible_of_relabelling (new := chart64) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude64

def labelled127 : Chart :=
  [[0, 0, 0, 1, 3, 2, 1, 4, 2, 4, 3, 3],
   [0, 0, 1, 0, 3, 4, 2, 3, 1, 2, 4, 4],
   [0, 1, 0, 2, 4, 1, 0, 2, 4, 3, 3, 3],
   [1, 0, 2, 0, 4, 3, 4, 3, 0, 1, 2, 2],
   [3, 3, 4, 4, 0, 1, 2, 0, 2, 1, 0, 0],
   [2, 4, 1, 3, 1, 0, 5, 5, 3, 4, 2, 2],
   [1, 2, 0, 4, 2, 5, 0, 1, 3, 3, 4, 4],
   [4, 3, 2, 3, 0, 5, 1, 0, 4, 2, 1, 1],
   [2, 1, 4, 0, 2, 3, 3, 4, 0, 5, 1, 1],
   [4, 2, 3, 1, 1, 4, 3, 2, 5, 0, 0, 0],
   [3, 4, 3, 2, 0, 2, 4, 1, 1, 0, 0, 5],
   [3, 4, 3, 2, 0, 2, 4, 1, 1, 0, 5, 0]]

theorem noLabelled127 : Impossible labelled127 := by
  let site : Site → Site := ![1, 5, 10, 11, 9, 6, 0, 3, 7, 4, 8, 2]
  let hue : Fin 6 → Fin 6 := ![4, 2, 5, 0, 3, 1]
  apply impossible_of_relabelling (new := chart36) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude36

def labelled128 : Chart :=
  [[0, 0, 0, 1, 3, 2, 2, 3, 1, 2, 4, 4],
   [0, 0, 1, 0, 4, 1, 1, 2, 2, 3, 3, 4],
   [0, 1, 0, 2, 2, 3, 3, 4, 0, 1, 4, 3],
   [1, 0, 2, 0, 4, 0, 0, 1, 3, 4, 2, 3],
   [3, 4, 2, 4, 0, 3, 3, 2, 1, 0, 1, 0],
   [2, 1, 3, 0, 3, 0, 5, 5, 4, 4, 1, 2],
   [2, 1, 3, 0, 3, 5, 0, 0, 4, 4, 1, 2],
   [3, 2, 4, 1, 2, 5, 0, 0, 4, 3, 0, 1],
   [1, 2, 0, 3, 1, 4, 4, 4, 0, 5, 3, 2],
   [2, 3, 1, 4, 0, 4, 4, 3, 5, 0, 2, 1],
   [4, 3, 4, 2, 1, 1, 1, 0, 3, 2, 0, 5],
   [4, 4, 3, 3, 0, 2, 2, 1, 2, 1, 5, 0]]

theorem noLabelled128 : Impossible labelled128 := by
  let site : Site → Site := ![8, 5, 6, 7, 9, 2, 3, 10, 4, 0, 1, 11]
  let hue : Fin 6 → Fin 6 := ![4, 5, 0, 3, 1, 2]
  apply impossible_of_relabelling (new := chart08) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude08

def labelled129 : Chart :=
  [[0, 0, 0, 1, 3, 2, 2, 4, 1, 3, 2, 4],
   [0, 0, 1, 0, 3, 1, 1, 3, 2, 4, 4, 2],
   [0, 1, 0, 2, 4, 4, 4, 2, 0, 3, 1, 3],
   [1, 0, 2, 0, 4, 0, 0, 3, 4, 2, 3, 1],
   [3, 3, 4, 4, 0, 2, 2, 0, 2, 0, 1, 1],
   [2, 1, 4, 0, 2, 0, 5, 5, 3, 1, 3, 0],
   [2, 1, 4, 0, 2, 5, 0, 4, 3, 1, 3, 0],
   [4, 3, 2, 3, 0, 5, 4, 0, 1, 1, 0, 2],
   [1, 2, 0, 4, 2, 3, 3, 1, 0, 5, 0, 3],
   [3, 4, 3, 2, 0, 1, 1, 1, 5, 0, 2, 0],
   [2, 4, 1, 3, 1, 3, 3, 0, 0, 2, 0, 5],
   [4, 2, 3, 1, 1, 0, 0, 2, 3, 0, 5, 0]]

theorem noLabelled129 : Impossible labelled129 := by
  let site : Site → Site := ![10, 3, 5, 6, 7, 8, 11, 1, 4, 2, 0, 9]
  let hue : Fin 6 → Fin 6 := ![3, 0, 5, 4, 1, 2]
  apply impossible_of_relabelling (new := chart20) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude20

end Erdos132.FourEdgeObstructions
