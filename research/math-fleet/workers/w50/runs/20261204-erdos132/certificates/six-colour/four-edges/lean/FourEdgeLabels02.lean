import FourEdgeCase01
import FourEdgeCase02

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def labelled020 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 1],
   [0, 0, 0, 0, 1, 1, 3, 0, 1, 0, 3, 3],
   [0, 0, 0, 1, 0, 2, 2, 2, 3, 1, 4, 3],
   [0, 0, 1, 0, 2, 0, 3, 0, 0, 1, 1, 2],
   [0, 1, 0, 2, 0, 1, 0, 3, 4, 3, 3, 2],
   [0, 1, 2, 0, 1, 0, 2, 2, 1, 3, 0, 0],
   [1, 3, 2, 3, 0, 2, 0, 5, 5, 4, 3, 1],
   [1, 0, 2, 0, 3, 2, 5, 0, 0, 0, 3, 4],
   [2, 1, 3, 0, 4, 1, 5, 0, 0, 2, 2, 3],
   [2, 0, 1, 1, 3, 3, 4, 0, 2, 0, 5, 5],
   [2, 3, 4, 1, 3, 0, 3, 3, 2, 5, 0, 0],
   [1, 3, 3, 2, 2, 0, 1, 4, 3, 5, 0, 0]]

theorem noLabelled020 : Impossible labelled020 := by
  let site : Site → Site := ![1, 3, 0, 7, 2, 9, 5, 8, 4, 10, 11, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled021 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 1],
   [0, 0, 0, 0, 1, 1, 3, 0, 1, 0, 3, 3],
   [0, 0, 0, 1, 0, 2, 3, 0, 0, 1, 1, 2],
   [0, 0, 1, 0, 2, 0, 2, 2, 3, 1, 4, 3],
   [0, 1, 0, 2, 0, 1, 2, 2, 1, 3, 0, 0],
   [0, 1, 2, 0, 1, 0, 0, 3, 4, 3, 3, 2],
   [1, 3, 3, 2, 2, 0, 0, 5, 5, 4, 3, 1],
   [1, 0, 0, 2, 2, 3, 5, 0, 0, 0, 3, 4],
   [2, 1, 0, 3, 1, 4, 5, 0, 0, 2, 2, 3],
   [2, 0, 1, 1, 3, 3, 4, 0, 2, 0, 5, 5],
   [2, 3, 1, 4, 0, 3, 3, 3, 2, 5, 0, 0],
   [1, 3, 2, 3, 0, 2, 1, 4, 3, 5, 0, 0]]

theorem noLabelled021 : Impossible labelled021 := by
  let site : Site → Site := ![1, 2, 0, 7, 3, 9, 4, 8, 5, 10, 11, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled022 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 1],
   [0, 0, 0, 0, 1, 1, 4, 0, 1, 0, 4, 4],
   [0, 0, 0, 1, 0, 2, 2, 2, 4, 1, 3, 4],
   [0, 0, 1, 0, 2, 0, 4, 0, 0, 1, 1, 2],
   [0, 1, 0, 2, 0, 1, 0, 4, 3, 4, 4, 2],
   [0, 1, 2, 0, 1, 0, 2, 2, 1, 4, 0, 0],
   [1, 4, 2, 4, 0, 2, 0, 5, 5, 3, 4, 1],
   [1, 0, 2, 0, 4, 2, 5, 0, 0, 0, 4, 3],
   [2, 1, 4, 0, 3, 1, 5, 0, 0, 2, 2, 4],
   [2, 0, 1, 1, 4, 4, 3, 0, 2, 0, 5, 5],
   [2, 4, 3, 1, 4, 0, 4, 4, 2, 5, 0, 0],
   [1, 4, 4, 2, 2, 0, 1, 3, 4, 5, 0, 0]]

theorem noLabelled022 : Impossible labelled022 := by
  let site : Site → Site := ![1, 3, 0, 7, 2, 9, 5, 8, 4, 10, 11, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled023 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 1],
   [0, 0, 0, 0, 1, 1, 4, 0, 1, 0, 4, 4],
   [0, 0, 0, 1, 0, 2, 4, 0, 0, 1, 1, 2],
   [0, 0, 1, 0, 2, 0, 2, 2, 4, 1, 3, 4],
   [0, 1, 0, 2, 0, 1, 2, 2, 1, 4, 0, 0],
   [0, 1, 2, 0, 1, 0, 0, 4, 3, 4, 4, 2],
   [1, 4, 4, 2, 2, 0, 0, 5, 5, 3, 4, 1],
   [1, 0, 0, 2, 2, 4, 5, 0, 0, 0, 4, 3],
   [2, 1, 0, 4, 1, 3, 5, 0, 0, 2, 2, 4],
   [2, 0, 1, 1, 4, 4, 3, 0, 2, 0, 5, 5],
   [2, 4, 1, 3, 0, 4, 4, 4, 2, 5, 0, 0],
   [1, 4, 2, 4, 0, 2, 1, 3, 4, 5, 0, 0]]

theorem noLabelled023 : Impossible labelled023 := by
  let site : Site → Site := ![1, 2, 0, 7, 3, 9, 4, 8, 5, 10, 11, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled024 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 0, 3, 3, 3, 0, 1],
   [0, 0, 0, 1, 0, 2, 0, 4, 3, 2, 2, 3],
   [0, 0, 1, 0, 2, 0, 2, 1, 2, 3, 0, 0],
   [0, 1, 0, 2, 0, 1, 2, 3, 2, 0, 3, 4],
   [0, 1, 2, 0, 1, 0, 3, 0, 0, 2, 2, 1],
   [1, 0, 0, 2, 2, 3, 0, 5, 5, 4, 1, 3],
   [2, 3, 4, 1, 3, 0, 5, 0, 0, 3, 3, 2],
   [1, 3, 3, 2, 2, 0, 5, 0, 0, 1, 4, 3],
   [1, 3, 2, 3, 0, 2, 4, 3, 1, 0, 5, 5],
   [1, 0, 2, 0, 3, 2, 1, 3, 4, 5, 0, 0],
   [2, 1, 3, 0, 4, 1, 3, 2, 3, 5, 0, 0]]

theorem noLabelled024 : Impossible labelled024 := by
  let site : Site → Site := ![1, 0, 3, 2, 10, 6, 5, 4, 11, 8, 9, 7]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled025 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 0, 3, 3, 3, 0, 1],
   [0, 0, 0, 1, 0, 2, 2, 1, 2, 3, 0, 0],
   [0, 0, 1, 0, 2, 0, 0, 4, 3, 2, 2, 3],
   [0, 1, 0, 2, 0, 1, 3, 0, 0, 2, 2, 1],
   [0, 1, 2, 0, 1, 0, 2, 3, 2, 0, 3, 4],
   [1, 0, 2, 0, 3, 2, 0, 5, 5, 4, 1, 3],
   [2, 3, 1, 4, 0, 3, 5, 0, 0, 3, 3, 2],
   [1, 3, 2, 3, 0, 2, 5, 0, 0, 1, 4, 3],
   [1, 3, 3, 2, 2, 0, 4, 3, 1, 0, 5, 5],
   [1, 0, 0, 2, 2, 3, 1, 3, 4, 5, 0, 0],
   [2, 1, 0, 3, 1, 4, 3, 2, 3, 5, 0, 0]]

theorem noLabelled025 : Impossible labelled025 := by
  let site : Site → Site := ![1, 0, 2, 3, 10, 6, 4, 5, 11, 8, 9, 7]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled026 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 0, 4, 4, 4, 0, 1],
   [0, 0, 0, 1, 0, 2, 0, 3, 4, 2, 2, 4],
   [0, 0, 1, 0, 2, 0, 2, 1, 2, 4, 0, 0],
   [0, 1, 0, 2, 0, 1, 2, 4, 2, 0, 4, 3],
   [0, 1, 2, 0, 1, 0, 4, 0, 0, 2, 2, 1],
   [1, 0, 0, 2, 2, 4, 0, 5, 5, 3, 1, 4],
   [2, 4, 3, 1, 4, 0, 5, 0, 0, 4, 4, 2],
   [1, 4, 4, 2, 2, 0, 5, 0, 0, 1, 3, 4],
   [1, 4, 2, 4, 0, 2, 3, 4, 1, 0, 5, 5],
   [1, 0, 2, 0, 4, 2, 1, 4, 3, 5, 0, 0],
   [2, 1, 4, 0, 3, 1, 4, 2, 4, 5, 0, 0]]

theorem noLabelled026 : Impossible labelled026 := by
  let site : Site → Site := ![1, 0, 3, 2, 10, 6, 5, 4, 11, 8, 9, 7]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled027 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 0, 4, 4, 4, 0, 1],
   [0, 0, 0, 1, 0, 2, 2, 1, 2, 4, 0, 0],
   [0, 0, 1, 0, 2, 0, 0, 3, 4, 2, 2, 4],
   [0, 1, 0, 2, 0, 1, 4, 0, 0, 2, 2, 1],
   [0, 1, 2, 0, 1, 0, 2, 4, 2, 0, 4, 3],
   [1, 0, 2, 0, 4, 2, 0, 5, 5, 3, 1, 4],
   [2, 4, 1, 3, 0, 4, 5, 0, 0, 4, 4, 2],
   [1, 4, 2, 4, 0, 2, 5, 0, 0, 1, 3, 4],
   [1, 4, 4, 2, 2, 0, 3, 4, 1, 0, 5, 5],
   [1, 0, 0, 2, 2, 4, 1, 4, 3, 5, 0, 0],
   [2, 1, 0, 4, 1, 3, 4, 2, 4, 5, 0, 0]]

theorem noLabelled027 : Impossible labelled027 := by
  let site : Site → Site := ![1, 0, 2, 3, 10, 6, 4, 5, 11, 8, 9, 7]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled028 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 3, 1, 0, 0, 3, 3],
   [0, 0, 0, 1, 0, 2, 2, 3, 2, 0, 3, 4],
   [0, 0, 1, 0, 2, 0, 3, 0, 0, 2, 2, 1],
   [0, 1, 0, 2, 0, 1, 0, 4, 3, 2, 2, 3],
   [0, 1, 2, 0, 1, 0, 2, 1, 2, 3, 0, 0],
   [1, 3, 2, 3, 0, 2, 0, 5, 5, 4, 1, 3],
   [2, 1, 3, 0, 4, 1, 5, 0, 0, 3, 3, 2],
   [1, 0, 2, 0, 3, 2, 5, 0, 0, 1, 4, 3],
   [1, 0, 0, 2, 2, 3, 4, 3, 1, 0, 5, 5],
   [1, 3, 3, 2, 2, 0, 1, 3, 4, 5, 0, 0],
   [2, 3, 4, 1, 3, 0, 3, 2, 3, 5, 0, 0]]

theorem noLabelled028 : Impossible labelled028 := by
  let site : Site → Site := ![1, 0, 3, 2, 8, 9, 5, 4, 7, 10, 6, 11]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled029 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 3, 1, 0, 0, 3, 3],
   [0, 0, 0, 1, 0, 2, 3, 0, 0, 2, 2, 1],
   [0, 0, 1, 0, 2, 0, 2, 3, 2, 0, 3, 4],
   [0, 1, 0, 2, 0, 1, 2, 1, 2, 3, 0, 0],
   [0, 1, 2, 0, 1, 0, 0, 4, 3, 2, 2, 3],
   [1, 3, 3, 2, 2, 0, 0, 5, 5, 4, 1, 3],
   [2, 1, 0, 3, 1, 4, 5, 0, 0, 3, 3, 2],
   [1, 0, 0, 2, 2, 3, 5, 0, 0, 1, 4, 3],
   [1, 0, 2, 0, 3, 2, 4, 3, 1, 0, 5, 5],
   [1, 3, 2, 3, 0, 2, 1, 3, 4, 5, 0, 0],
   [2, 3, 1, 4, 0, 3, 3, 2, 3, 5, 0, 0]]

theorem noLabelled029 : Impossible labelled029 := by
  let site : Site → Site := ![1, 0, 2, 3, 8, 9, 4, 5, 7, 10, 6, 11]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

end Erdos132.FourEdgeObstructions
