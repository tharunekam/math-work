import FourEdgeCase00
import FourEdgeCase02
import FourEdgeCase03

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def labelled050 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 1],
   [0, 0, 0, 0, 1, 1, 4, 1, 0, 0, 4, 4],
   [0, 0, 0, 1, 0, 2, 2, 4, 2, 1, 3, 4],
   [0, 0, 1, 0, 2, 0, 4, 0, 0, 1, 1, 2],
   [0, 1, 0, 2, 0, 1, 0, 3, 4, 4, 4, 2],
   [0, 1, 2, 0, 1, 0, 2, 1, 2, 4, 0, 0],
   [1, 4, 2, 4, 0, 2, 0, 5, 5, 3, 4, 1],
   [2, 1, 4, 0, 3, 1, 5, 0, 0, 2, 2, 4],
   [1, 0, 2, 0, 4, 2, 5, 0, 0, 0, 4, 3],
   [2, 0, 1, 1, 4, 4, 3, 2, 0, 0, 5, 5],
   [2, 4, 3, 1, 4, 0, 4, 2, 4, 5, 0, 0],
   [1, 4, 4, 2, 2, 0, 1, 4, 3, 5, 0, 0]]

theorem noLabelled050 : Impossible labelled050 := by
  let site : Site → Site := ![1, 3, 0, 8, 2, 9, 5, 7, 4, 10, 11, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled051 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 1],
   [0, 0, 0, 0, 1, 1, 4, 1, 0, 0, 4, 4],
   [0, 0, 0, 1, 0, 2, 4, 0, 0, 1, 1, 2],
   [0, 0, 1, 0, 2, 0, 2, 4, 2, 1, 3, 4],
   [0, 1, 0, 2, 0, 1, 2, 1, 2, 4, 0, 0],
   [0, 1, 2, 0, 1, 0, 0, 3, 4, 4, 4, 2],
   [1, 4, 4, 2, 2, 0, 0, 5, 5, 3, 4, 1],
   [2, 1, 0, 4, 1, 3, 5, 0, 0, 2, 2, 4],
   [1, 0, 0, 2, 2, 4, 5, 0, 0, 0, 4, 3],
   [2, 0, 1, 1, 4, 4, 3, 2, 0, 0, 5, 5],
   [2, 4, 1, 3, 0, 4, 4, 2, 4, 5, 0, 0],
   [1, 4, 2, 4, 0, 2, 1, 4, 3, 5, 0, 0]]

theorem noLabelled051 : Impossible labelled051 := by
  let site : Site → Site := ![1, 2, 0, 8, 3, 9, 4, 7, 5, 10, 11, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled052 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 2],
   [0, 0, 0, 0, 1, 1, 3, 1, 3, 4, 3, 3],
   [0, 0, 0, 1, 0, 2, 2, 0, 3, 3, 4, 1],
   [0, 0, 1, 0, 2, 0, 3, 3, 2, 3, 1, 4],
   [0, 1, 0, 2, 0, 1, 0, 1, 2, 1, 3, 0],
   [0, 1, 2, 0, 1, 0, 2, 4, 0, 1, 0, 3],
   [1, 3, 2, 3, 0, 2, 0, 3, 1, 0, 3, 0],
   [2, 1, 0, 3, 1, 4, 3, 0, 5, 5, 5, 2],
   [1, 3, 3, 2, 2, 0, 1, 5, 0, 0, 0, 3],
   [2, 4, 3, 3, 1, 1, 0, 5, 0, 0, 2, 2],
   [2, 3, 4, 1, 3, 0, 3, 5, 0, 2, 0, 5],
   [2, 3, 1, 4, 0, 3, 0, 2, 3, 2, 5, 0]]

theorem noLabelled052 : Impossible labelled052 := by
  let site : Site → Site := ![0, 11, 9, 7, 10, 4, 2, 5, 1, 3, 6, 8]
  let hue : Fin 6 → Fin 6 := ![2, 5, 0, 1, 3, 4]
  apply impossible_of_relabelling (new := chart00) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude00

def labelled053 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 3, 3, 1, 3, 0, 4],
   [0, 0, 0, 1, 0, 2, 2, 1, 0, 3, 0, 3],
   [0, 0, 1, 0, 2, 0, 3, 4, 3, 2, 2, 3],
   [0, 1, 0, 2, 0, 1, 0, 0, 1, 2, 2, 1],
   [0, 1, 2, 0, 1, 0, 2, 3, 4, 0, 3, 1],
   [1, 3, 2, 3, 0, 2, 0, 0, 3, 1, 4, 0],
   [2, 3, 1, 4, 0, 3, 0, 0, 2, 3, 3, 2],
   [2, 1, 0, 3, 1, 4, 3, 2, 0, 5, 0, 5],
   [1, 3, 3, 2, 2, 0, 1, 3, 5, 0, 5, 0],
   [1, 0, 0, 2, 2, 3, 4, 3, 0, 5, 0, 5],
   [2, 4, 3, 3, 1, 1, 0, 2, 5, 0, 5, 0]]

theorem noLabelled053 : Impossible labelled053 := by
  let site : Site → Site := ![0, 1, 2, 3, 4, 5, 10, 6, 9, 8, 7, 11]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart03) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude03

def labelled054 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 3, 3, 4, 0, 3, 1],
   [0, 0, 0, 1, 0, 2, 2, 1, 3, 0, 3, 0],
   [0, 0, 1, 0, 2, 0, 3, 4, 3, 2, 2, 3],
   [0, 1, 0, 2, 0, 1, 0, 0, 1, 2, 2, 1],
   [0, 1, 2, 0, 1, 0, 2, 3, 1, 3, 0, 4],
   [1, 3, 2, 3, 0, 2, 0, 0, 0, 4, 1, 3],
   [2, 3, 1, 4, 0, 3, 0, 0, 2, 3, 3, 2],
   [2, 4, 3, 3, 1, 1, 0, 2, 0, 5, 0, 5],
   [1, 0, 0, 2, 2, 3, 4, 3, 5, 0, 5, 0],
   [1, 3, 3, 2, 2, 0, 1, 3, 0, 5, 0, 5],
   [2, 1, 0, 3, 1, 4, 3, 2, 5, 0, 5, 0]]

theorem noLabelled054 : Impossible labelled054 := by
  let site : Site → Site := ![0, 1, 2, 3, 4, 5, 9, 6, 10, 11, 7, 8]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart03) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude03

def labelled055 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 2],
   [0, 0, 0, 0, 1, 1, 3, 1, 4, 3, 3, 3],
   [0, 0, 0, 1, 0, 2, 2, 0, 3, 3, 4, 1],
   [0, 0, 1, 0, 2, 0, 3, 3, 3, 2, 1, 4],
   [0, 1, 0, 2, 0, 1, 0, 1, 1, 2, 3, 0],
   [0, 1, 2, 0, 1, 0, 2, 4, 1, 0, 0, 3],
   [1, 3, 2, 3, 0, 2, 0, 3, 0, 1, 3, 0],
   [2, 1, 0, 3, 1, 4, 3, 0, 5, 5, 5, 2],
   [2, 4, 3, 3, 1, 1, 0, 5, 0, 0, 2, 2],
   [1, 3, 3, 2, 2, 0, 1, 5, 0, 0, 0, 3],
   [2, 3, 4, 1, 3, 0, 3, 5, 2, 0, 0, 5],
   [2, 3, 1, 4, 0, 3, 0, 2, 2, 3, 5, 0]]

theorem noLabelled055 : Impossible labelled055 := by
  let site : Site → Site := ![0, 11, 8, 7, 10, 4, 2, 5, 1, 3, 6, 9]
  let hue : Fin 6 → Fin 6 := ![2, 5, 0, 1, 3, 4]
  apply impossible_of_relabelling (new := chart00) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude00

def labelled056 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 1, 1],
   [0, 0, 0, 0, 1, 1, 3, 3, 1, 4, 0, 3],
   [0, 0, 0, 1, 0, 2, 2, 1, 0, 3, 0, 3],
   [0, 0, 1, 0, 2, 0, 3, 4, 3, 3, 2, 2],
   [0, 1, 0, 2, 0, 1, 0, 0, 1, 1, 2, 2],
   [0, 1, 2, 0, 1, 0, 2, 3, 4, 1, 3, 0],
   [1, 3, 2, 3, 0, 2, 0, 0, 3, 0, 4, 1],
   [2, 3, 1, 4, 0, 3, 0, 0, 2, 2, 3, 3],
   [2, 1, 0, 3, 1, 4, 3, 2, 0, 5, 0, 5],
   [2, 4, 3, 3, 1, 1, 0, 2, 5, 0, 5, 0],
   [1, 0, 0, 2, 2, 3, 4, 3, 0, 5, 0, 5],
   [1, 3, 3, 2, 2, 0, 1, 3, 5, 0, 5, 0]]

theorem noLabelled056 : Impossible labelled056 := by
  let site : Site → Site := ![0, 1, 2, 3, 4, 5, 10, 6, 11, 8, 7, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart03) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude03

def labelled057 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 1, 1],
   [0, 0, 0, 0, 1, 1, 3, 3, 4, 1, 3, 0],
   [0, 0, 0, 1, 0, 2, 2, 1, 3, 0, 3, 0],
   [0, 0, 1, 0, 2, 0, 3, 4, 3, 3, 2, 2],
   [0, 1, 0, 2, 0, 1, 0, 0, 1, 1, 2, 2],
   [0, 1, 2, 0, 1, 0, 2, 3, 1, 4, 0, 3],
   [1, 3, 2, 3, 0, 2, 0, 0, 0, 3, 1, 4],
   [2, 3, 1, 4, 0, 3, 0, 0, 2, 2, 3, 3],
   [2, 4, 3, 3, 1, 1, 0, 2, 0, 5, 0, 5],
   [2, 1, 0, 3, 1, 4, 3, 2, 5, 0, 5, 0],
   [1, 3, 3, 2, 2, 0, 1, 3, 0, 5, 0, 5],
   [1, 0, 0, 2, 2, 3, 4, 3, 5, 0, 5, 0]]

theorem noLabelled057 : Impossible labelled057 := by
  let site : Site → Site := ![0, 1, 2, 3, 4, 5, 11, 6, 10, 9, 7, 8]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart03) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude03

def labelled058 : Chart :=
  [[0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 0, 3, 3, 3, 0, 1],
   [0, 0, 0, 1, 0, 2, 1, 2, 1, 3, 0, 0],
   [0, 0, 1, 0, 2, 0, 1, 3, 4, 2, 2, 3],
   [0, 1, 0, 2, 0, 1, 3, 0, 0, 2, 2, 1],
   [0, 1, 2, 0, 1, 0, 3, 2, 3, 0, 3, 4],
   [2, 0, 1, 1, 3, 3, 0, 5, 5, 4, 0, 2],
   [1, 3, 2, 3, 0, 2, 5, 0, 0, 1, 4, 3],
   [2, 3, 1, 4, 0, 3, 5, 0, 0, 3, 3, 2],
   [1, 3, 3, 2, 2, 0, 4, 1, 3, 0, 5, 5],
   [1, 0, 0, 2, 2, 3, 0, 4, 3, 5, 0, 0],
   [2, 1, 0, 3, 1, 4, 2, 3, 2, 5, 0, 0]]

theorem noLabelled058 : Impossible labelled058 := by
  let site : Site → Site := ![1, 2, 0, 10, 3, 6, 4, 11, 5, 8, 7, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled059 : Chart :=
  [[0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 0, 3, 3, 3, 0, 1],
   [0, 0, 0, 1, 0, 2, 1, 3, 4, 2, 2, 3],
   [0, 0, 1, 0, 2, 0, 1, 2, 1, 3, 0, 0],
   [0, 1, 0, 2, 0, 1, 3, 2, 3, 0, 3, 4],
   [0, 1, 2, 0, 1, 0, 3, 0, 0, 2, 2, 1],
   [2, 0, 1, 1, 3, 3, 0, 5, 5, 4, 0, 2],
   [1, 3, 3, 2, 2, 0, 5, 0, 0, 1, 4, 3],
   [2, 3, 4, 1, 3, 0, 5, 0, 0, 3, 3, 2],
   [1, 3, 2, 3, 0, 2, 4, 1, 3, 0, 5, 5],
   [1, 0, 2, 0, 3, 2, 0, 4, 3, 5, 0, 0],
   [2, 1, 3, 0, 4, 1, 2, 3, 2, 5, 0, 0]]

theorem noLabelled059 : Impossible labelled059 := by
  let site : Site → Site := ![1, 3, 0, 10, 2, 6, 5, 11, 4, 8, 7, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

end Erdos132.FourEdgeObstructions
