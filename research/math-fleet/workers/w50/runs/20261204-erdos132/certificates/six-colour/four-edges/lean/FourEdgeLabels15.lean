import FourEdgeCase29
import FourEdgeCase30
import FourEdgeCase31
import FourEdgeCase32
import FourEdgeCase33
import FourEdgeCase37
import FourEdgeCase40
import FourEdgeCase47
import FourEdgeCase51

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def labelled150 : Chart :=
  [[0, 0, 0, 2, 1, 3, 1, 3, 2, 4, 4, 4],
   [0, 0, 1, 3, 0, 1, 3, 2, 4, 4, 2, 2],
   [0, 1, 0, 4, 3, 2, 0, 1, 3, 2, 4, 4],
   [2, 3, 4, 0, 1, 0, 4, 2, 3, 1, 0, 0],
   [1, 0, 3, 1, 0, 5, 2, 4, 4, 2, 3, 3],
   [3, 1, 2, 0, 5, 0, 4, 4, 2, 3, 1, 1],
   [1, 3, 0, 4, 2, 4, 0, 5, 1, 3, 2, 2],
   [3, 2, 1, 2, 4, 4, 5, 0, 0, 1, 3, 3],
   [2, 4, 3, 3, 4, 2, 1, 0, 0, 5, 1, 1],
   [4, 4, 2, 1, 2, 3, 3, 1, 5, 0, 0, 0],
   [4, 2, 4, 0, 3, 1, 2, 3, 1, 0, 0, 5],
   [4, 2, 4, 0, 3, 1, 2, 3, 1, 0, 5, 0]]

theorem noLabelled150 : Impossible labelled150 := by
  let site : Site → Site := ![1, 7, 10, 11, 3, 6, 0, 4, 8, 9, 5, 2]
  let hue : Fin 6 → Fin 6 := ![2, 3, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart40) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude40

def labelled151 : Chart :=
  [[0, 0, 0, 2, 1, 4, 1, 4, 2, 2, 3, 3],
   [0, 0, 1, 1, 0, 3, 2, 4, 3, 3, 2, 4],
   [0, 1, 0, 3, 2, 4, 0, 3, 1, 1, 4, 2],
   [2, 1, 3, 0, 0, 1, 4, 2, 4, 4, 0, 3],
   [1, 0, 2, 0, 0, 5, 3, 3, 4, 4, 1, 4],
   [4, 3, 4, 1, 5, 0, 3, 0, 2, 2, 0, 1],
   [1, 2, 0, 4, 3, 3, 0, 5, 0, 0, 4, 1],
   [4, 4, 3, 2, 3, 0, 5, 0, 1, 1, 1, 0],
   [2, 3, 1, 4, 4, 2, 0, 1, 0, 5, 3, 0],
   [2, 3, 1, 4, 4, 2, 0, 1, 5, 0, 3, 0],
   [3, 2, 4, 0, 1, 0, 4, 1, 3, 3, 0, 5],
   [3, 4, 2, 3, 4, 1, 1, 0, 0, 0, 5, 0]]

theorem noLabelled151 : Impossible labelled151 := by
  let site : Site → Site := ![11, 7, 8, 9, 5, 6, 10, 2, 3, 0, 4, 1]
  let hue : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]
  apply impossible_of_relabelling (new := chart29) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude29

def labelled152 : Chart :=
  [[0, 0, 0, 2, 1, 4, 1, 4, 2, 3, 3, 3],
   [0, 0, 1, 1, 0, 4, 2, 3, 3, 2, 4, 4],
   [0, 1, 0, 3, 2, 3, 0, 4, 1, 4, 2, 2],
   [2, 1, 3, 0, 0, 2, 4, 1, 4, 0, 3, 3],
   [1, 0, 2, 0, 0, 5, 3, 2, 4, 1, 4, 4],
   [4, 4, 3, 2, 5, 0, 2, 0, 1, 1, 0, 0],
   [1, 2, 0, 4, 3, 2, 0, 5, 0, 4, 1, 1],
   [4, 3, 4, 1, 2, 0, 5, 0, 2, 0, 1, 1],
   [2, 3, 1, 4, 4, 1, 0, 2, 0, 5, 0, 0],
   [3, 2, 4, 0, 1, 1, 4, 0, 5, 0, 2, 2],
   [3, 4, 2, 3, 4, 0, 1, 1, 0, 2, 0, 5],
   [3, 4, 2, 3, 4, 0, 1, 1, 0, 2, 5, 0]]

theorem noLabelled152 : Impossible labelled152 := by
  let site : Site → Site := ![1, 5, 10, 11, 0, 4, 7, 8, 2, 3, 9, 6]
  let hue : Fin 6 → Fin 6 := ![4, 0, 5, 3, 1, 2]
  apply impossible_of_relabelling (new := chart47) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude47

def labelled153 : Chart :=
  [[0, 0, 0, 2, 1, 4, 1, 4, 2, 3, 3, 3],
   [0, 0, 1, 3, 0, 4, 3, 2, 4, 1, 2, 2],
   [0, 1, 0, 4, 3, 2, 0, 4, 3, 2, 1, 1],
   [2, 3, 4, 0, 1, 1, 4, 0, 3, 0, 2, 2],
   [1, 0, 3, 1, 0, 5, 2, 3, 4, 0, 4, 4],
   [4, 4, 2, 1, 5, 0, 3, 0, 0, 3, 1, 1],
   [1, 3, 0, 4, 2, 3, 0, 5, 1, 4, 0, 0],
   [4, 2, 4, 0, 3, 0, 5, 0, 1, 1, 3, 3],
   [2, 4, 3, 3, 4, 0, 1, 1, 0, 5, 0, 0],
   [3, 1, 2, 0, 0, 3, 4, 1, 5, 0, 4, 4],
   [3, 2, 1, 2, 4, 1, 0, 3, 0, 4, 0, 5],
   [3, 2, 1, 2, 4, 1, 0, 3, 0, 4, 5, 0]]

theorem noLabelled153 : Impossible labelled153 := by
  let site : Site → Site := ![4, 8, 10, 11, 1, 9, 5, 6, 0, 3, 7, 2]
  let hue : Fin 6 → Fin 6 := ![4, 0, 5, 2, 1, 3]
  apply impossible_of_relabelling (new := chart30) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude30

def labelled154 : Chart :=
  [[0, 0, 0, 2, 3, 2, 1, 3, 1, 1, 4, 4],
   [0, 0, 1, 1, 2, 3, 2, 4, 0, 0, 3, 4],
   [0, 1, 0, 3, 4, 1, 0, 2, 2, 2, 4, 3],
   [2, 1, 3, 0, 0, 4, 4, 3, 0, 0, 1, 2],
   [3, 2, 4, 0, 0, 3, 4, 2, 1, 1, 0, 1],
   [2, 3, 1, 4, 3, 0, 5, 5, 4, 4, 2, 1],
   [1, 2, 0, 4, 4, 5, 0, 1, 3, 3, 3, 2],
   [3, 4, 2, 3, 2, 5, 1, 0, 4, 4, 1, 0],
   [1, 0, 2, 0, 1, 4, 3, 4, 0, 5, 2, 3],
   [1, 0, 2, 0, 1, 4, 3, 4, 5, 0, 2, 3],
   [4, 3, 4, 1, 0, 2, 3, 1, 2, 2, 0, 5],
   [4, 4, 3, 2, 1, 1, 2, 0, 3, 3, 5, 0]]

theorem noLabelled154 : Impossible labelled154 := by
  let site : Site → Site := ![6, 10, 8, 9, 1, 11, 5, 2, 4, 3, 0, 7]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart32) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude32

def labelled155 : Chart :=
  [[0, 0, 0, 2, 3, 3, 1, 4, 1, 1, 2, 4],
   [0, 0, 1, 1, 2, 4, 2, 3, 0, 0, 3, 4],
   [0, 1, 0, 3, 4, 2, 0, 4, 2, 2, 1, 3],
   [2, 1, 3, 0, 0, 3, 4, 1, 0, 0, 4, 2],
   [3, 2, 4, 0, 0, 2, 4, 0, 1, 1, 3, 1],
   [3, 4, 2, 3, 2, 0, 5, 5, 4, 4, 0, 0],
   [1, 2, 0, 4, 4, 5, 0, 3, 3, 3, 0, 2],
   [4, 3, 4, 1, 0, 5, 3, 0, 2, 2, 2, 0],
   [1, 0, 2, 0, 1, 4, 3, 2, 0, 5, 4, 3],
   [1, 0, 2, 0, 1, 4, 3, 2, 5, 0, 4, 3],
   [2, 3, 1, 4, 3, 0, 0, 2, 4, 4, 0, 5],
   [4, 4, 3, 2, 1, 0, 2, 0, 3, 3, 5, 0]]

theorem noLabelled155 : Impossible labelled155 := by
  let site : Site → Site := ![2, 5, 8, 9, 4, 7, 1, 10, 6, 0, 11, 3]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart37) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude37

def labelled156 : Chart :=
  [[0, 0, 0, 2, 3, 4, 1, 2, 1, 4, 3, 3],
   [0, 0, 1, 1, 2, 3, 0, 3, 2, 4, 4, 4],
   [0, 1, 0, 3, 4, 4, 2, 1, 0, 3, 2, 2],
   [2, 1, 3, 0, 0, 1, 0, 4, 4, 2, 3, 3],
   [3, 2, 4, 0, 0, 0, 1, 3, 4, 1, 2, 2],
   [4, 3, 4, 1, 0, 0, 5, 5, 3, 0, 1, 1],
   [1, 0, 2, 0, 1, 5, 0, 4, 3, 3, 4, 4],
   [2, 3, 1, 4, 3, 5, 4, 0, 0, 1, 0, 0],
   [1, 2, 0, 4, 4, 3, 3, 0, 0, 5, 1, 1],
   [4, 4, 3, 2, 1, 0, 3, 1, 5, 0, 0, 0],
   [3, 4, 2, 3, 2, 1, 4, 0, 1, 0, 0, 5],
   [3, 4, 2, 3, 2, 1, 4, 0, 1, 0, 5, 0]]

theorem noLabelled156 : Impossible labelled156 := by
  let site : Site → Site := ![9, 5, 10, 11, 4, 7, 8, 3, 6, 2, 1, 0]
  let hue : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]
  apply impossible_of_relabelling (new := chart33) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude33

def labelled157 : Chart :=
  [[0, 0, 0, 2, 3, 4, 3, 4, 1, 1, 1, 2],
   [0, 0, 1, 1, 2, 4, 4, 3, 0, 0, 2, 3],
   [0, 1, 0, 3, 4, 3, 2, 4, 2, 2, 0, 1],
   [2, 1, 3, 0, 0, 2, 3, 1, 0, 0, 4, 4],
   [3, 2, 4, 0, 0, 1, 2, 0, 1, 1, 4, 3],
   [4, 4, 3, 2, 1, 0, 5, 5, 3, 3, 2, 1],
   [3, 4, 2, 3, 2, 5, 0, 1, 4, 4, 1, 0],
   [4, 3, 4, 1, 0, 5, 1, 0, 2, 2, 3, 2],
   [1, 0, 2, 0, 1, 3, 4, 2, 0, 5, 3, 4],
   [1, 0, 2, 0, 1, 3, 4, 2, 5, 0, 3, 4],
   [1, 2, 0, 4, 4, 2, 1, 3, 3, 3, 0, 5],
   [2, 3, 1, 4, 3, 1, 0, 2, 4, 4, 5, 0]]

theorem noLabelled157 : Impossible labelled157 := by
  let site : Site → Site := ![10, 7, 8, 9, 1, 5, 11, 2, 4, 3, 0, 6]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart31) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude31

def labelled158 : Chart :=
  [[0, 0, 0, 2, 4, 1, 1, 4, 2, 3, 3, 3],
   [0, 0, 1, 1, 4, 2, 0, 3, 3, 2, 4, 4],
   [0, 1, 0, 3, 3, 0, 2, 4, 1, 4, 2, 2],
   [2, 1, 3, 0, 2, 4, 0, 1, 4, 0, 3, 3],
   [4, 4, 3, 2, 0, 2, 3, 0, 1, 1, 0, 0],
   [1, 2, 0, 4, 2, 0, 5, 5, 0, 4, 1, 1],
   [1, 0, 2, 0, 3, 5, 0, 2, 4, 1, 4, 4],
   [4, 3, 4, 1, 0, 5, 2, 0, 2, 0, 1, 1],
   [2, 3, 1, 4, 1, 0, 4, 2, 0, 5, 0, 0],
   [3, 2, 4, 0, 1, 4, 1, 0, 5, 0, 2, 2],
   [3, 4, 2, 3, 0, 1, 4, 1, 0, 2, 0, 5],
   [3, 4, 2, 3, 0, 1, 4, 1, 0, 2, 5, 0]]

theorem noLabelled158 : Impossible labelled158 := by
  let site : Site → Site := ![4, 7, 10, 11, 9, 8, 3, 5, 6, 2, 1, 0]
  let hue : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]
  apply impossible_of_relabelling (new := chart51) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude51

def labelled159 : Chart :=
  [[0, 0, 0, 2, 4, 1, 2, 3, 1, 3, 4, 4],
   [0, 0, 1, 1, 4, 0, 3, 4, 2, 2, 3, 3],
   [0, 1, 0, 3, 3, 2, 1, 2, 0, 4, 4, 4],
   [2, 1, 3, 0, 2, 0, 4, 3, 4, 0, 1, 1],
   [4, 4, 3, 2, 0, 3, 1, 0, 2, 1, 0, 0],
   [1, 0, 2, 0, 3, 0, 5, 5, 3, 1, 2, 2],
   [2, 3, 1, 4, 1, 5, 0, 0, 0, 3, 2, 2],
   [3, 4, 2, 3, 0, 5, 0, 0, 1, 2, 1, 1],
   [1, 2, 0, 4, 2, 3, 0, 1, 0, 5, 3, 3],
   [3, 2, 4, 0, 1, 1, 3, 2, 5, 0, 0, 0],
   [4, 3, 4, 1, 0, 2, 2, 1, 3, 0, 0, 5],
   [4, 3, 4, 1, 0, 2, 2, 1, 3, 0, 5, 0]]

theorem noLabelled159 : Impossible labelled159 := by
  let site : Site → Site := ![1, 6, 10, 11, 9, 8, 0, 5, 7, 4, 3, 2]
  let hue : Fin 6 → Fin 6 := ![3, 2, 5, 0, 4, 1]
  apply impossible_of_relabelling (new := chart51) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude51

end Erdos132.FourEdgeObstructions
