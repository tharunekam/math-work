import FourEdgeCase02
import FourEdgeCase03

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def labelled040 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 2],
   [0, 0, 0, 0, 1, 1, 3, 3, 0, 3, 1, 4],
   [0, 0, 0, 1, 0, 2, 2, 1, 0, 3, 0, 3],
   [0, 0, 1, 0, 2, 0, 3, 4, 2, 2, 3, 3],
   [0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1],
   [0, 1, 2, 0, 1, 0, 2, 3, 3, 0, 4, 1],
   [1, 3, 2, 3, 0, 2, 0, 0, 4, 1, 3, 0],
   [2, 3, 1, 4, 0, 3, 0, 0, 3, 3, 2, 2],
   [1, 0, 0, 2, 2, 3, 4, 3, 0, 5, 0, 5],
   [1, 3, 3, 2, 2, 0, 1, 3, 5, 0, 5, 0],
   [2, 1, 0, 3, 1, 4, 3, 2, 0, 5, 0, 5],
   [2, 4, 3, 3, 1, 1, 0, 2, 5, 0, 5, 0]]

theorem noLabelled040 : Impossible labelled040 := by
  let site : Site → Site := ![0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7, 11]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart03) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude03

def labelled041 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 2],
   [0, 0, 0, 0, 1, 1, 3, 3, 3, 0, 4, 1],
   [0, 0, 0, 1, 0, 2, 2, 1, 3, 0, 3, 0],
   [0, 0, 1, 0, 2, 0, 3, 4, 2, 2, 3, 3],
   [0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1],
   [0, 1, 2, 0, 1, 0, 2, 3, 0, 3, 1, 4],
   [1, 3, 2, 3, 0, 2, 0, 0, 1, 4, 0, 3],
   [2, 3, 1, 4, 0, 3, 0, 0, 3, 3, 2, 2],
   [1, 3, 3, 2, 2, 0, 1, 3, 0, 5, 0, 5],
   [1, 0, 0, 2, 2, 3, 4, 3, 5, 0, 5, 0],
   [2, 4, 3, 3, 1, 1, 0, 2, 0, 5, 0, 5],
   [2, 1, 0, 3, 1, 4, 3, 2, 5, 0, 5, 0]]

theorem noLabelled041 : Impossible labelled041 := by
  let site : Site → Site := ![0, 1, 2, 3, 4, 5, 9, 6, 8, 11, 7, 10]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart03) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude03

def labelled042 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 1, 2],
   [0, 0, 0, 0, 1, 1, 3, 1, 0, 0, 3, 3],
   [0, 0, 0, 1, 0, 2, 2, 3, 2, 1, 3, 4],
   [0, 0, 1, 0, 2, 0, 3, 0, 0, 1, 2, 1],
   [0, 1, 0, 2, 0, 1, 0, 4, 3, 3, 2, 3],
   [0, 1, 2, 0, 1, 0, 2, 1, 2, 3, 0, 0],
   [1, 3, 2, 3, 0, 2, 0, 5, 5, 4, 1, 3],
   [2, 1, 3, 0, 4, 1, 5, 0, 0, 2, 3, 2],
   [1, 0, 2, 0, 3, 2, 5, 0, 0, 0, 4, 3],
   [2, 0, 1, 1, 3, 3, 4, 2, 0, 0, 5, 5],
   [1, 3, 3, 2, 2, 0, 1, 3, 4, 5, 0, 0],
   [2, 3, 4, 1, 3, 0, 3, 2, 3, 5, 0, 0]]

theorem noLabelled042 : Impossible labelled042 := by
  let site : Site → Site := ![1, 3, 0, 8, 2, 9, 5, 7, 4, 11, 10, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled043 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 1, 2],
   [0, 0, 0, 0, 1, 1, 3, 1, 0, 0, 3, 3],
   [0, 0, 0, 1, 0, 2, 3, 0, 0, 1, 2, 1],
   [0, 0, 1, 0, 2, 0, 2, 3, 2, 1, 3, 4],
   [0, 1, 0, 2, 0, 1, 2, 1, 2, 3, 0, 0],
   [0, 1, 2, 0, 1, 0, 0, 4, 3, 3, 2, 3],
   [1, 3, 3, 2, 2, 0, 0, 5, 5, 4, 1, 3],
   [2, 1, 0, 3, 1, 4, 5, 0, 0, 2, 3, 2],
   [1, 0, 0, 2, 2, 3, 5, 0, 0, 0, 4, 3],
   [2, 0, 1, 1, 3, 3, 4, 2, 0, 0, 5, 5],
   [1, 3, 2, 3, 0, 2, 1, 3, 4, 5, 0, 0],
   [2, 3, 1, 4, 0, 3, 3, 2, 3, 5, 0, 0]]

theorem noLabelled043 : Impossible labelled043 := by
  let site : Site → Site := ![1, 2, 0, 8, 3, 9, 4, 7, 5, 11, 10, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled044 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 1, 2],
   [0, 0, 0, 0, 1, 1, 4, 1, 0, 0, 4, 4],
   [0, 0, 0, 1, 0, 2, 2, 4, 2, 1, 4, 3],
   [0, 0, 1, 0, 2, 0, 4, 0, 0, 1, 2, 1],
   [0, 1, 0, 2, 0, 1, 0, 3, 4, 4, 2, 4],
   [0, 1, 2, 0, 1, 0, 2, 1, 2, 4, 0, 0],
   [1, 4, 2, 4, 0, 2, 0, 5, 5, 3, 1, 4],
   [2, 1, 4, 0, 3, 1, 5, 0, 0, 2, 4, 2],
   [1, 0, 2, 0, 4, 2, 5, 0, 0, 0, 3, 4],
   [2, 0, 1, 1, 4, 4, 3, 2, 0, 0, 5, 5],
   [1, 4, 4, 2, 2, 0, 1, 4, 3, 5, 0, 0],
   [2, 4, 3, 1, 4, 0, 4, 2, 4, 5, 0, 0]]

theorem noLabelled044 : Impossible labelled044 := by
  let site : Site → Site := ![1, 3, 0, 8, 2, 9, 5, 7, 4, 11, 10, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled045 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 1, 2],
   [0, 0, 0, 0, 1, 1, 4, 1, 0, 0, 4, 4],
   [0, 0, 0, 1, 0, 2, 4, 0, 0, 1, 2, 1],
   [0, 0, 1, 0, 2, 0, 2, 4, 2, 1, 4, 3],
   [0, 1, 0, 2, 0, 1, 2, 1, 2, 4, 0, 0],
   [0, 1, 2, 0, 1, 0, 0, 3, 4, 4, 2, 4],
   [1, 4, 4, 2, 2, 0, 0, 5, 5, 3, 1, 4],
   [2, 1, 0, 4, 1, 3, 5, 0, 0, 2, 4, 2],
   [1, 0, 0, 2, 2, 4, 5, 0, 0, 0, 3, 4],
   [2, 0, 1, 1, 4, 4, 3, 2, 0, 0, 5, 5],
   [1, 4, 2, 4, 0, 2, 1, 4, 3, 5, 0, 0],
   [2, 4, 1, 3, 0, 4, 4, 2, 4, 5, 0, 0]]

theorem noLabelled045 : Impossible labelled045 := by
  let site : Site → Site := ![1, 2, 0, 8, 3, 9, 4, 7, 5, 11, 10, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled046 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 1],
   [0, 0, 0, 0, 1, 1, 3, 1, 0, 0, 3, 3],
   [0, 0, 0, 1, 0, 2, 2, 3, 2, 1, 4, 3],
   [0, 0, 1, 0, 2, 0, 3, 0, 0, 1, 1, 2],
   [0, 1, 0, 2, 0, 1, 0, 4, 3, 3, 3, 2],
   [0, 1, 2, 0, 1, 0, 2, 1, 2, 3, 0, 0],
   [1, 3, 2, 3, 0, 2, 0, 5, 5, 4, 3, 1],
   [2, 1, 3, 0, 4, 1, 5, 0, 0, 2, 2, 3],
   [1, 0, 2, 0, 3, 2, 5, 0, 0, 0, 3, 4],
   [2, 0, 1, 1, 3, 3, 4, 2, 0, 0, 5, 5],
   [2, 3, 4, 1, 3, 0, 3, 2, 3, 5, 0, 0],
   [1, 3, 3, 2, 2, 0, 1, 3, 4, 5, 0, 0]]

theorem noLabelled046 : Impossible labelled046 := by
  let site : Site → Site := ![1, 3, 0, 8, 2, 9, 5, 7, 4, 10, 11, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled047 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 1],
   [0, 0, 0, 0, 1, 1, 3, 1, 0, 0, 3, 3],
   [0, 0, 0, 1, 0, 2, 3, 0, 0, 1, 1, 2],
   [0, 0, 1, 0, 2, 0, 2, 3, 2, 1, 4, 3],
   [0, 1, 0, 2, 0, 1, 2, 1, 2, 3, 0, 0],
   [0, 1, 2, 0, 1, 0, 0, 4, 3, 3, 3, 2],
   [1, 3, 3, 2, 2, 0, 0, 5, 5, 4, 3, 1],
   [2, 1, 0, 3, 1, 4, 5, 0, 0, 2, 2, 3],
   [1, 0, 0, 2, 2, 3, 5, 0, 0, 0, 3, 4],
   [2, 0, 1, 1, 3, 3, 4, 2, 0, 0, 5, 5],
   [2, 3, 1, 4, 0, 3, 3, 2, 3, 5, 0, 0],
   [1, 3, 2, 3, 0, 2, 1, 3, 4, 5, 0, 0]]

theorem noLabelled047 : Impossible labelled047 := by
  let site : Site → Site := ![1, 2, 0, 8, 3, 9, 4, 7, 5, 10, 11, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled048 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 1],
   [0, 0, 0, 0, 1, 1, 3, 3, 0, 4, 1, 3],
   [0, 0, 0, 1, 0, 2, 2, 1, 0, 3, 0, 3],
   [0, 0, 1, 0, 2, 0, 3, 4, 2, 3, 3, 2],
   [0, 1, 0, 2, 0, 1, 0, 0, 2, 1, 1, 2],
   [0, 1, 2, 0, 1, 0, 2, 3, 3, 1, 4, 0],
   [1, 3, 2, 3, 0, 2, 0, 0, 4, 0, 3, 1],
   [2, 3, 1, 4, 0, 3, 0, 0, 3, 2, 2, 3],
   [1, 0, 0, 2, 2, 3, 4, 3, 0, 5, 0, 5],
   [2, 4, 3, 3, 1, 1, 0, 2, 5, 0, 5, 0],
   [2, 1, 0, 3, 1, 4, 3, 2, 0, 5, 0, 5],
   [1, 3, 3, 2, 2, 0, 1, 3, 5, 0, 5, 0]]

theorem noLabelled048 : Impossible labelled048 := by
  let site : Site → Site := ![0, 1, 2, 3, 4, 5, 8, 6, 11, 10, 7, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart03) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude03

def labelled049 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 1],
   [0, 0, 0, 0, 1, 1, 3, 3, 3, 1, 4, 0],
   [0, 0, 0, 1, 0, 2, 2, 1, 3, 0, 3, 0],
   [0, 0, 1, 0, 2, 0, 3, 4, 2, 3, 3, 2],
   [0, 1, 0, 2, 0, 1, 0, 0, 2, 1, 1, 2],
   [0, 1, 2, 0, 1, 0, 2, 3, 0, 4, 1, 3],
   [1, 3, 2, 3, 0, 2, 0, 0, 1, 3, 0, 4],
   [2, 3, 1, 4, 0, 3, 0, 0, 3, 2, 2, 3],
   [1, 3, 3, 2, 2, 0, 1, 3, 0, 5, 0, 5],
   [2, 1, 0, 3, 1, 4, 3, 2, 5, 0, 5, 0],
   [2, 4, 3, 3, 1, 1, 0, 2, 0, 5, 0, 5],
   [1, 0, 0, 2, 2, 3, 4, 3, 5, 0, 5, 0]]

theorem noLabelled049 : Impossible labelled049 := by
  let site : Site → Site := ![0, 1, 2, 3, 4, 5, 11, 6, 8, 9, 7, 10]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart03) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude03

end Erdos132.FourEdgeObstructions
