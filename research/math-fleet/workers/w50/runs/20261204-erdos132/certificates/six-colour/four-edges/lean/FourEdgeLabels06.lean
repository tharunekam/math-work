import FourEdgeCase02

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def labelled060 : Chart :=
  [[0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 0, 4, 4, 4, 0, 1],
   [0, 0, 0, 1, 0, 2, 1, 2, 1, 4, 0, 0],
   [0, 0, 1, 0, 2, 0, 1, 4, 3, 2, 2, 4],
   [0, 1, 0, 2, 0, 1, 4, 0, 0, 2, 2, 1],
   [0, 1, 2, 0, 1, 0, 4, 2, 4, 0, 4, 3],
   [2, 0, 1, 1, 4, 4, 0, 5, 5, 3, 0, 2],
   [1, 4, 2, 4, 0, 2, 5, 0, 0, 1, 3, 4],
   [2, 4, 1, 3, 0, 4, 5, 0, 0, 4, 4, 2],
   [1, 4, 4, 2, 2, 0, 3, 1, 4, 0, 5, 5],
   [1, 0, 0, 2, 2, 4, 0, 3, 4, 5, 0, 0],
   [2, 1, 0, 4, 1, 3, 2, 4, 2, 5, 0, 0]]

theorem noLabelled060 : Impossible labelled060 := by
  let site : Site → Site := ![1, 2, 0, 10, 3, 6, 4, 11, 5, 8, 7, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled061 : Chart :=
  [[0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 0, 4, 4, 4, 0, 1],
   [0, 0, 0, 1, 0, 2, 1, 4, 3, 2, 2, 4],
   [0, 0, 1, 0, 2, 0, 1, 2, 1, 4, 0, 0],
   [0, 1, 0, 2, 0, 1, 4, 2, 4, 0, 4, 3],
   [0, 1, 2, 0, 1, 0, 4, 0, 0, 2, 2, 1],
   [2, 0, 1, 1, 4, 4, 0, 5, 5, 3, 0, 2],
   [1, 4, 4, 2, 2, 0, 5, 0, 0, 1, 3, 4],
   [2, 4, 3, 1, 4, 0, 5, 0, 0, 4, 4, 2],
   [1, 4, 2, 4, 0, 2, 3, 1, 4, 0, 5, 5],
   [1, 0, 2, 0, 4, 2, 0, 3, 4, 5, 0, 0],
   [2, 1, 4, 0, 3, 1, 2, 4, 2, 5, 0, 0]]

theorem noLabelled061 : Impossible labelled061 := by
  let site : Site → Site := ![1, 3, 0, 10, 2, 6, 5, 11, 4, 8, 7, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled062 : Chart :=
  [[0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 0, 3, 3, 3, 1, 0],
   [0, 0, 0, 1, 0, 2, 1, 2, 1, 3, 0, 0],
   [0, 0, 1, 0, 2, 0, 1, 3, 4, 2, 3, 2],
   [0, 1, 0, 2, 0, 1, 3, 0, 0, 2, 1, 2],
   [0, 1, 2, 0, 1, 0, 3, 2, 3, 0, 4, 3],
   [2, 0, 1, 1, 3, 3, 0, 5, 5, 4, 2, 0],
   [1, 3, 2, 3, 0, 2, 5, 0, 0, 1, 3, 4],
   [2, 3, 1, 4, 0, 3, 5, 0, 0, 3, 2, 3],
   [1, 3, 3, 2, 2, 0, 4, 1, 3, 0, 5, 5],
   [2, 1, 0, 3, 1, 4, 2, 3, 2, 5, 0, 0],
   [1, 0, 0, 2, 2, 3, 0, 4, 3, 5, 0, 0]]

theorem noLabelled062 : Impossible labelled062 := by
  let site : Site → Site := ![1, 2, 0, 11, 3, 6, 4, 10, 5, 8, 7, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled063 : Chart :=
  [[0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 0, 3, 3, 3, 1, 0],
   [0, 0, 0, 1, 0, 2, 1, 3, 4, 2, 3, 2],
   [0, 0, 1, 0, 2, 0, 1, 2, 1, 3, 0, 0],
   [0, 1, 0, 2, 0, 1, 3, 2, 3, 0, 4, 3],
   [0, 1, 2, 0, 1, 0, 3, 0, 0, 2, 1, 2],
   [2, 0, 1, 1, 3, 3, 0, 5, 5, 4, 2, 0],
   [1, 3, 3, 2, 2, 0, 5, 0, 0, 1, 3, 4],
   [2, 3, 4, 1, 3, 0, 5, 0, 0, 3, 2, 3],
   [1, 3, 2, 3, 0, 2, 4, 1, 3, 0, 5, 5],
   [2, 1, 3, 0, 4, 1, 2, 3, 2, 5, 0, 0],
   [1, 0, 2, 0, 3, 2, 0, 4, 3, 5, 0, 0]]

theorem noLabelled063 : Impossible labelled063 := by
  let site : Site → Site := ![1, 3, 0, 11, 2, 6, 5, 10, 4, 8, 7, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled064 : Chart :=
  [[0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 0, 4, 4, 4, 1, 0],
   [0, 0, 0, 1, 0, 2, 1, 2, 1, 4, 0, 0],
   [0, 0, 1, 0, 2, 0, 1, 4, 3, 2, 4, 2],
   [0, 1, 0, 2, 0, 1, 4, 0, 0, 2, 1, 2],
   [0, 1, 2, 0, 1, 0, 4, 2, 4, 0, 3, 4],
   [2, 0, 1, 1, 4, 4, 0, 5, 5, 3, 2, 0],
   [1, 4, 2, 4, 0, 2, 5, 0, 0, 1, 4, 3],
   [2, 4, 1, 3, 0, 4, 5, 0, 0, 4, 2, 4],
   [1, 4, 4, 2, 2, 0, 3, 1, 4, 0, 5, 5],
   [2, 1, 0, 4, 1, 3, 2, 4, 2, 5, 0, 0],
   [1, 0, 0, 2, 2, 4, 0, 3, 4, 5, 0, 0]]

theorem noLabelled064 : Impossible labelled064 := by
  let site : Site → Site := ![1, 2, 0, 11, 3, 6, 4, 10, 5, 8, 7, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled065 : Chart :=
  [[0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 0, 4, 4, 4, 1, 0],
   [0, 0, 0, 1, 0, 2, 1, 4, 3, 2, 4, 2],
   [0, 0, 1, 0, 2, 0, 1, 2, 1, 4, 0, 0],
   [0, 1, 0, 2, 0, 1, 4, 2, 4, 0, 3, 4],
   [0, 1, 2, 0, 1, 0, 4, 0, 0, 2, 1, 2],
   [2, 0, 1, 1, 4, 4, 0, 5, 5, 3, 2, 0],
   [1, 4, 4, 2, 2, 0, 5, 0, 0, 1, 4, 3],
   [2, 4, 3, 1, 4, 0, 5, 0, 0, 4, 2, 4],
   [1, 4, 2, 4, 0, 2, 3, 1, 4, 0, 5, 5],
   [2, 1, 4, 0, 3, 1, 2, 4, 2, 5, 0, 0],
   [1, 0, 2, 0, 4, 2, 0, 3, 4, 5, 0, 0]]

theorem noLabelled065 : Impossible labelled065 := by
  let site : Site → Site := ![1, 3, 0, 11, 2, 6, 5, 10, 4, 8, 7, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled066 : Chart :=
  [[0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 0, 3, 3, 3, 0, 1],
   [0, 0, 0, 1, 0, 2, 1, 1, 2, 3, 0, 0],
   [0, 0, 1, 0, 2, 0, 1, 4, 3, 2, 2, 3],
   [0, 1, 0, 2, 0, 1, 3, 0, 0, 2, 2, 1],
   [0, 1, 2, 0, 1, 0, 3, 3, 2, 0, 3, 4],
   [2, 0, 1, 1, 3, 3, 0, 5, 5, 4, 0, 2],
   [2, 3, 1, 4, 0, 3, 5, 0, 0, 3, 3, 2],
   [1, 3, 2, 3, 0, 2, 5, 0, 0, 1, 4, 3],
   [1, 3, 3, 2, 2, 0, 4, 3, 1, 0, 5, 5],
   [1, 0, 0, 2, 2, 3, 0, 3, 4, 5, 0, 0],
   [2, 1, 0, 3, 1, 4, 2, 2, 3, 5, 0, 0]]

theorem noLabelled066 : Impossible labelled066 := by
  let site : Site → Site := ![1, 2, 0, 10, 3, 6, 4, 11, 5, 7, 8, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled067 : Chart :=
  [[0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 0, 3, 3, 3, 0, 1],
   [0, 0, 0, 1, 0, 2, 1, 4, 3, 2, 2, 3],
   [0, 0, 1, 0, 2, 0, 1, 1, 2, 3, 0, 0],
   [0, 1, 0, 2, 0, 1, 3, 3, 2, 0, 3, 4],
   [0, 1, 2, 0, 1, 0, 3, 0, 0, 2, 2, 1],
   [2, 0, 1, 1, 3, 3, 0, 5, 5, 4, 0, 2],
   [2, 3, 4, 1, 3, 0, 5, 0, 0, 3, 3, 2],
   [1, 3, 3, 2, 2, 0, 5, 0, 0, 1, 4, 3],
   [1, 3, 2, 3, 0, 2, 4, 3, 1, 0, 5, 5],
   [1, 0, 2, 0, 3, 2, 0, 3, 4, 5, 0, 0],
   [2, 1, 3, 0, 4, 1, 2, 2, 3, 5, 0, 0]]

theorem noLabelled067 : Impossible labelled067 := by
  let site : Site → Site := ![1, 3, 0, 10, 2, 6, 5, 11, 4, 7, 8, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled068 : Chart :=
  [[0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 0, 4, 4, 4, 0, 1],
   [0, 0, 0, 1, 0, 2, 1, 1, 2, 4, 0, 0],
   [0, 0, 1, 0, 2, 0, 1, 3, 4, 2, 2, 4],
   [0, 1, 0, 2, 0, 1, 4, 0, 0, 2, 2, 1],
   [0, 1, 2, 0, 1, 0, 4, 4, 2, 0, 4, 3],
   [2, 0, 1, 1, 4, 4, 0, 5, 5, 3, 0, 2],
   [2, 4, 1, 3, 0, 4, 5, 0, 0, 4, 4, 2],
   [1, 4, 2, 4, 0, 2, 5, 0, 0, 1, 3, 4],
   [1, 4, 4, 2, 2, 0, 3, 4, 1, 0, 5, 5],
   [1, 0, 0, 2, 2, 4, 0, 4, 3, 5, 0, 0],
   [2, 1, 0, 4, 1, 3, 2, 2, 4, 5, 0, 0]]

theorem noLabelled068 : Impossible labelled068 := by
  let site : Site → Site := ![1, 2, 0, 10, 3, 6, 4, 11, 5, 7, 8, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled069 : Chart :=
  [[0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 0, 4, 4, 4, 0, 1],
   [0, 0, 0, 1, 0, 2, 1, 3, 4, 2, 2, 4],
   [0, 0, 1, 0, 2, 0, 1, 1, 2, 4, 0, 0],
   [0, 1, 0, 2, 0, 1, 4, 4, 2, 0, 4, 3],
   [0, 1, 2, 0, 1, 0, 4, 0, 0, 2, 2, 1],
   [2, 0, 1, 1, 4, 4, 0, 5, 5, 3, 0, 2],
   [2, 4, 3, 1, 4, 0, 5, 0, 0, 4, 4, 2],
   [1, 4, 4, 2, 2, 0, 5, 0, 0, 1, 3, 4],
   [1, 4, 2, 4, 0, 2, 3, 4, 1, 0, 5, 5],
   [1, 0, 2, 0, 4, 2, 0, 4, 3, 5, 0, 0],
   [2, 1, 4, 0, 3, 1, 2, 2, 4, 5, 0, 0]]

theorem noLabelled069 : Impossible labelled069 := by
  let site : Site → Site := ![1, 3, 0, 10, 2, 6, 5, 11, 4, 7, 8, 9]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

end Erdos132.FourEdgeObstructions
