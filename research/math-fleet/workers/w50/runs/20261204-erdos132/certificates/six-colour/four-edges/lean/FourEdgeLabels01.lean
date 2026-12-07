import FourEdgeCase01
import FourEdgeCase02

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def labelled010 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 0, 4, 4, 4, 1, 0],
   [0, 0, 0, 1, 0, 2, 0, 4, 3, 2, 4, 2],
   [0, 0, 1, 0, 2, 0, 2, 2, 1, 4, 0, 0],
   [0, 1, 0, 2, 0, 1, 2, 2, 4, 0, 3, 4],
   [0, 1, 2, 0, 1, 0, 4, 0, 0, 2, 1, 2],
   [1, 0, 0, 2, 2, 4, 0, 5, 5, 3, 4, 1],
   [1, 4, 4, 2, 2, 0, 5, 0, 0, 1, 4, 3],
   [2, 4, 3, 1, 4, 0, 5, 0, 0, 4, 2, 4],
   [1, 4, 2, 4, 0, 2, 3, 1, 4, 0, 5, 5],
   [2, 1, 4, 0, 3, 1, 4, 4, 2, 5, 0, 0],
   [1, 0, 2, 0, 4, 2, 1, 3, 4, 5, 0, 0]]

theorem noLabelled010 : Impossible labelled010 := by
  let site : Site → Site := ![1, 0, 3, 2, 11, 6, 5, 4, 10, 7, 9, 8]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled011 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 0, 4, 4, 4, 1, 0],
   [0, 0, 0, 1, 0, 2, 2, 2, 1, 4, 0, 0],
   [0, 0, 1, 0, 2, 0, 0, 4, 3, 2, 4, 2],
   [0, 1, 0, 2, 0, 1, 4, 0, 0, 2, 1, 2],
   [0, 1, 2, 0, 1, 0, 2, 2, 4, 0, 3, 4],
   [1, 0, 2, 0, 4, 2, 0, 5, 5, 3, 4, 1],
   [1, 4, 2, 4, 0, 2, 5, 0, 0, 1, 4, 3],
   [2, 4, 1, 3, 0, 4, 5, 0, 0, 4, 2, 4],
   [1, 4, 4, 2, 2, 0, 3, 1, 4, 0, 5, 5],
   [2, 1, 0, 4, 1, 3, 4, 4, 2, 5, 0, 0],
   [1, 0, 0, 2, 2, 4, 1, 3, 4, 5, 0, 0]]

theorem noLabelled011 : Impossible labelled011 := by
  let site : Site → Site := ![1, 0, 2, 3, 11, 6, 4, 5, 10, 7, 9, 8]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled012 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 3, 0, 1, 0, 3, 3],
   [0, 0, 0, 1, 0, 2, 2, 2, 3, 0, 4, 3],
   [0, 0, 1, 0, 2, 0, 3, 0, 0, 2, 1, 2],
   [0, 1, 0, 2, 0, 1, 0, 3, 4, 2, 3, 2],
   [0, 1, 2, 0, 1, 0, 2, 2, 1, 3, 0, 0],
   [1, 3, 2, 3, 0, 2, 0, 5, 5, 4, 3, 1],
   [1, 0, 2, 0, 3, 2, 5, 0, 0, 1, 3, 4],
   [2, 1, 3, 0, 4, 1, 5, 0, 0, 3, 2, 3],
   [1, 0, 0, 2, 2, 3, 4, 1, 3, 0, 5, 5],
   [2, 3, 4, 1, 3, 0, 3, 3, 2, 5, 0, 0],
   [1, 3, 3, 2, 2, 0, 1, 4, 3, 5, 0, 0]]

theorem noLabelled012 : Impossible labelled012 := by
  let site : Site → Site := ![1, 0, 3, 2, 7, 9, 5, 4, 8, 11, 6, 10]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled013 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 3, 0, 1, 0, 3, 3],
   [0, 0, 0, 1, 0, 2, 3, 0, 0, 2, 1, 2],
   [0, 0, 1, 0, 2, 0, 2, 2, 3, 0, 4, 3],
   [0, 1, 0, 2, 0, 1, 2, 2, 1, 3, 0, 0],
   [0, 1, 2, 0, 1, 0, 0, 3, 4, 2, 3, 2],
   [1, 3, 3, 2, 2, 0, 0, 5, 5, 4, 3, 1],
   [1, 0, 0, 2, 2, 3, 5, 0, 0, 1, 3, 4],
   [2, 1, 0, 3, 1, 4, 5, 0, 0, 3, 2, 3],
   [1, 0, 2, 0, 3, 2, 4, 1, 3, 0, 5, 5],
   [2, 3, 1, 4, 0, 3, 3, 3, 2, 5, 0, 0],
   [1, 3, 2, 3, 0, 2, 1, 4, 3, 5, 0, 0]]

theorem noLabelled013 : Impossible labelled013 := by
  let site : Site → Site := ![1, 0, 2, 3, 7, 9, 4, 5, 8, 11, 6, 10]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled014 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 4, 0, 1, 0, 4, 4],
   [0, 0, 0, 1, 0, 2, 2, 2, 4, 0, 3, 4],
   [0, 0, 1, 0, 2, 0, 4, 0, 0, 2, 1, 2],
   [0, 1, 0, 2, 0, 1, 0, 4, 3, 2, 4, 2],
   [0, 1, 2, 0, 1, 0, 2, 2, 1, 4, 0, 0],
   [1, 4, 2, 4, 0, 2, 0, 5, 5, 3, 4, 1],
   [1, 0, 2, 0, 4, 2, 5, 0, 0, 1, 4, 3],
   [2, 1, 4, 0, 3, 1, 5, 0, 0, 4, 2, 4],
   [1, 0, 0, 2, 2, 4, 3, 1, 4, 0, 5, 5],
   [2, 4, 3, 1, 4, 0, 4, 4, 2, 5, 0, 0],
   [1, 4, 4, 2, 2, 0, 1, 3, 4, 5, 0, 0]]

theorem noLabelled014 : Impossible labelled014 := by
  let site : Site → Site := ![1, 0, 3, 2, 7, 9, 5, 4, 8, 11, 6, 10]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled015 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 4, 0, 1, 0, 4, 4],
   [0, 0, 0, 1, 0, 2, 4, 0, 0, 2, 1, 2],
   [0, 0, 1, 0, 2, 0, 2, 2, 4, 0, 3, 4],
   [0, 1, 0, 2, 0, 1, 2, 2, 1, 4, 0, 0],
   [0, 1, 2, 0, 1, 0, 0, 4, 3, 2, 4, 2],
   [1, 4, 4, 2, 2, 0, 0, 5, 5, 3, 4, 1],
   [1, 0, 0, 2, 2, 4, 5, 0, 0, 1, 4, 3],
   [2, 1, 0, 4, 1, 3, 5, 0, 0, 4, 2, 4],
   [1, 0, 2, 0, 4, 2, 3, 1, 4, 0, 5, 5],
   [2, 4, 1, 3, 0, 4, 4, 4, 2, 5, 0, 0],
   [1, 4, 2, 4, 0, 2, 1, 3, 4, 5, 0, 0]]

theorem noLabelled015 : Impossible labelled015 := by
  let site : Site → Site := ![1, 0, 2, 3, 7, 9, 4, 5, 8, 11, 6, 10]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled016 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 1, 2],
   [0, 0, 0, 0, 1, 1, 3, 0, 1, 0, 3, 3],
   [0, 0, 0, 1, 0, 2, 2, 2, 3, 1, 3, 4],
   [0, 0, 1, 0, 2, 0, 3, 0, 0, 1, 2, 1],
   [0, 1, 0, 2, 0, 1, 0, 3, 4, 3, 2, 3],
   [0, 1, 2, 0, 1, 0, 2, 2, 1, 3, 0, 0],
   [1, 3, 2, 3, 0, 2, 0, 5, 5, 4, 1, 3],
   [1, 0, 2, 0, 3, 2, 5, 0, 0, 0, 4, 3],
   [2, 1, 3, 0, 4, 1, 5, 0, 0, 2, 3, 2],
   [2, 0, 1, 1, 3, 3, 4, 0, 2, 0, 5, 5],
   [1, 3, 3, 2, 2, 0, 1, 4, 3, 5, 0, 0],
   [2, 3, 4, 1, 3, 0, 3, 3, 2, 5, 0, 0]]

theorem noLabelled016 : Impossible labelled016 := by
  let site : Site → Site := ![1, 3, 0, 7, 2, 9, 5, 8, 4, 11, 10, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled017 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 1, 2],
   [0, 0, 0, 0, 1, 1, 3, 0, 1, 0, 3, 3],
   [0, 0, 0, 1, 0, 2, 3, 0, 0, 1, 2, 1],
   [0, 0, 1, 0, 2, 0, 2, 2, 3, 1, 3, 4],
   [0, 1, 0, 2, 0, 1, 2, 2, 1, 3, 0, 0],
   [0, 1, 2, 0, 1, 0, 0, 3, 4, 3, 2, 3],
   [1, 3, 3, 2, 2, 0, 0, 5, 5, 4, 1, 3],
   [1, 0, 0, 2, 2, 3, 5, 0, 0, 0, 4, 3],
   [2, 1, 0, 3, 1, 4, 5, 0, 0, 2, 3, 2],
   [2, 0, 1, 1, 3, 3, 4, 0, 2, 0, 5, 5],
   [1, 3, 2, 3, 0, 2, 1, 4, 3, 5, 0, 0],
   [2, 3, 1, 4, 0, 3, 3, 3, 2, 5, 0, 0]]

theorem noLabelled017 : Impossible labelled017 := by
  let site : Site → Site := ![1, 2, 0, 7, 3, 9, 4, 8, 5, 11, 10, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled018 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 1, 2],
   [0, 0, 0, 0, 1, 1, 4, 0, 1, 0, 4, 4],
   [0, 0, 0, 1, 0, 2, 2, 2, 4, 1, 4, 3],
   [0, 0, 1, 0, 2, 0, 4, 0, 0, 1, 2, 1],
   [0, 1, 0, 2, 0, 1, 0, 4, 3, 4, 2, 4],
   [0, 1, 2, 0, 1, 0, 2, 2, 1, 4, 0, 0],
   [1, 4, 2, 4, 0, 2, 0, 5, 5, 3, 1, 4],
   [1, 0, 2, 0, 4, 2, 5, 0, 0, 0, 3, 4],
   [2, 1, 4, 0, 3, 1, 5, 0, 0, 2, 4, 2],
   [2, 0, 1, 1, 4, 4, 3, 0, 2, 0, 5, 5],
   [1, 4, 4, 2, 2, 0, 1, 3, 4, 5, 0, 0],
   [2, 4, 3, 1, 4, 0, 4, 4, 2, 5, 0, 0]]

theorem noLabelled018 : Impossible labelled018 := by
  let site : Site → Site := ![1, 3, 0, 7, 2, 9, 5, 8, 4, 11, 10, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

def labelled019 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 1, 2],
   [0, 0, 0, 0, 1, 1, 4, 0, 1, 0, 4, 4],
   [0, 0, 0, 1, 0, 2, 4, 0, 0, 1, 2, 1],
   [0, 0, 1, 0, 2, 0, 2, 2, 4, 1, 4, 3],
   [0, 1, 0, 2, 0, 1, 2, 2, 1, 4, 0, 0],
   [0, 1, 2, 0, 1, 0, 0, 4, 3, 4, 2, 4],
   [1, 4, 4, 2, 2, 0, 0, 5, 5, 3, 1, 4],
   [1, 0, 0, 2, 2, 4, 5, 0, 0, 0, 3, 4],
   [2, 1, 0, 4, 1, 3, 5, 0, 0, 2, 4, 2],
   [2, 0, 1, 1, 4, 4, 3, 0, 2, 0, 5, 5],
   [1, 4, 2, 4, 0, 2, 1, 3, 4, 5, 0, 0],
   [2, 4, 1, 3, 0, 4, 4, 4, 2, 5, 0, 0]]

theorem noLabelled019 : Impossible labelled019 := by
  let site : Site → Site := ![1, 2, 0, 7, 3, 9, 4, 8, 5, 11, 10, 6]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart02) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude02

end Erdos132.FourEdgeObstructions
