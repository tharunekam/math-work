import FourEdgeCase01

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def labelled030 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 4, 1, 0, 0, 4, 4],
   [0, 0, 0, 1, 0, 2, 2, 4, 2, 0, 4, 3],
   [0, 0, 1, 0, 2, 0, 4, 0, 0, 2, 2, 1],
   [0, 1, 0, 2, 0, 1, 0, 3, 4, 2, 2, 4],
   [0, 1, 2, 0, 1, 0, 2, 1, 2, 4, 0, 0],
   [1, 4, 2, 4, 0, 2, 0, 5, 5, 3, 1, 4],
   [2, 1, 4, 0, 3, 1, 5, 0, 0, 4, 4, 2],
   [1, 0, 2, 0, 4, 2, 5, 0, 0, 1, 3, 4],
   [1, 0, 0, 2, 2, 4, 3, 4, 1, 0, 5, 5],
   [1, 4, 4, 2, 2, 0, 1, 4, 3, 5, 0, 0],
   [2, 4, 3, 1, 4, 0, 4, 2, 4, 5, 0, 0]]

theorem noLabelled030 : Impossible labelled030 := by
  let site : Site → Site := ![1, 0, 3, 2, 8, 9, 5, 4, 7, 10, 6, 11]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled031 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 4, 1, 0, 0, 4, 4],
   [0, 0, 0, 1, 0, 2, 4, 0, 0, 2, 2, 1],
   [0, 0, 1, 0, 2, 0, 2, 4, 2, 0, 4, 3],
   [0, 1, 0, 2, 0, 1, 2, 1, 2, 4, 0, 0],
   [0, 1, 2, 0, 1, 0, 0, 3, 4, 2, 2, 4],
   [1, 4, 4, 2, 2, 0, 0, 5, 5, 3, 1, 4],
   [2, 1, 0, 4, 1, 3, 5, 0, 0, 4, 4, 2],
   [1, 0, 0, 2, 2, 4, 5, 0, 0, 1, 3, 4],
   [1, 0, 2, 0, 4, 2, 3, 4, 1, 0, 5, 5],
   [1, 4, 2, 4, 0, 2, 1, 4, 3, 5, 0, 0],
   [2, 4, 1, 3, 0, 4, 4, 2, 4, 5, 0, 0]]

theorem noLabelled031 : Impossible labelled031 := by
  let site : Site → Site := ![1, 0, 2, 3, 8, 9, 4, 5, 7, 10, 6, 11]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled032 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 0, 3, 3, 3, 1, 0],
   [0, 0, 0, 1, 0, 2, 0, 4, 3, 2, 3, 2],
   [0, 0, 1, 0, 2, 0, 2, 1, 2, 3, 0, 0],
   [0, 1, 0, 2, 0, 1, 2, 3, 2, 0, 4, 3],
   [0, 1, 2, 0, 1, 0, 3, 0, 0, 2, 1, 2],
   [1, 0, 0, 2, 2, 3, 0, 5, 5, 4, 3, 1],
   [2, 3, 4, 1, 3, 0, 5, 0, 0, 3, 2, 3],
   [1, 3, 3, 2, 2, 0, 5, 0, 0, 1, 3, 4],
   [1, 3, 2, 3, 0, 2, 4, 3, 1, 0, 5, 5],
   [2, 1, 3, 0, 4, 1, 3, 2, 3, 5, 0, 0],
   [1, 0, 2, 0, 3, 2, 1, 3, 4, 5, 0, 0]]

theorem noLabelled032 : Impossible labelled032 := by
  let site : Site → Site := ![1, 0, 3, 2, 11, 6, 5, 4, 10, 8, 9, 7]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled033 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 0, 3, 3, 3, 1, 0],
   [0, 0, 0, 1, 0, 2, 2, 1, 2, 3, 0, 0],
   [0, 0, 1, 0, 2, 0, 0, 4, 3, 2, 3, 2],
   [0, 1, 0, 2, 0, 1, 3, 0, 0, 2, 1, 2],
   [0, 1, 2, 0, 1, 0, 2, 3, 2, 0, 4, 3],
   [1, 0, 2, 0, 3, 2, 0, 5, 5, 4, 3, 1],
   [2, 3, 1, 4, 0, 3, 5, 0, 0, 3, 2, 3],
   [1, 3, 2, 3, 0, 2, 5, 0, 0, 1, 3, 4],
   [1, 3, 3, 2, 2, 0, 4, 3, 1, 0, 5, 5],
   [2, 1, 0, 3, 1, 4, 3, 2, 3, 5, 0, 0],
   [1, 0, 0, 2, 2, 3, 1, 3, 4, 5, 0, 0]]

theorem noLabelled033 : Impossible labelled033 := by
  let site : Site → Site := ![1, 0, 2, 3, 11, 6, 4, 5, 10, 8, 9, 7]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled034 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 0, 4, 4, 4, 1, 0],
   [0, 0, 0, 1, 0, 2, 0, 3, 4, 2, 4, 2],
   [0, 0, 1, 0, 2, 0, 2, 1, 2, 4, 0, 0],
   [0, 1, 0, 2, 0, 1, 2, 4, 2, 0, 3, 4],
   [0, 1, 2, 0, 1, 0, 4, 0, 0, 2, 1, 2],
   [1, 0, 0, 2, 2, 4, 0, 5, 5, 3, 4, 1],
   [2, 4, 3, 1, 4, 0, 5, 0, 0, 4, 2, 4],
   [1, 4, 4, 2, 2, 0, 5, 0, 0, 1, 4, 3],
   [1, 4, 2, 4, 0, 2, 3, 4, 1, 0, 5, 5],
   [2, 1, 4, 0, 3, 1, 4, 2, 4, 5, 0, 0],
   [1, 0, 2, 0, 4, 2, 1, 4, 3, 5, 0, 0]]

theorem noLabelled034 : Impossible labelled034 := by
  let site : Site → Site := ![1, 0, 3, 2, 11, 6, 5, 4, 10, 8, 9, 7]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled035 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 0, 4, 4, 4, 1, 0],
   [0, 0, 0, 1, 0, 2, 2, 1, 2, 4, 0, 0],
   [0, 0, 1, 0, 2, 0, 0, 3, 4, 2, 4, 2],
   [0, 1, 0, 2, 0, 1, 4, 0, 0, 2, 1, 2],
   [0, 1, 2, 0, 1, 0, 2, 4, 2, 0, 3, 4],
   [1, 0, 2, 0, 4, 2, 0, 5, 5, 3, 4, 1],
   [2, 4, 1, 3, 0, 4, 5, 0, 0, 4, 2, 4],
   [1, 4, 2, 4, 0, 2, 5, 0, 0, 1, 4, 3],
   [1, 4, 4, 2, 2, 0, 3, 4, 1, 0, 5, 5],
   [2, 1, 0, 4, 1, 3, 4, 2, 4, 5, 0, 0],
   [1, 0, 0, 2, 2, 4, 1, 4, 3, 5, 0, 0]]

theorem noLabelled035 : Impossible labelled035 := by
  let site : Site → Site := ![1, 0, 2, 3, 11, 6, 4, 5, 10, 8, 9, 7]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled036 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 3, 1, 0, 0, 3, 3],
   [0, 0, 0, 1, 0, 2, 2, 3, 2, 0, 4, 3],
   [0, 0, 1, 0, 2, 0, 3, 0, 0, 2, 1, 2],
   [0, 1, 0, 2, 0, 1, 0, 4, 3, 2, 3, 2],
   [0, 1, 2, 0, 1, 0, 2, 1, 2, 3, 0, 0],
   [1, 3, 2, 3, 0, 2, 0, 5, 5, 4, 3, 1],
   [2, 1, 3, 0, 4, 1, 5, 0, 0, 3, 2, 3],
   [1, 0, 2, 0, 3, 2, 5, 0, 0, 1, 3, 4],
   [1, 0, 0, 2, 2, 3, 4, 3, 1, 0, 5, 5],
   [2, 3, 4, 1, 3, 0, 3, 2, 3, 5, 0, 0],
   [1, 3, 3, 2, 2, 0, 1, 3, 4, 5, 0, 0]]

theorem noLabelled036 : Impossible labelled036 := by
  let site : Site → Site := ![1, 0, 3, 2, 8, 9, 5, 4, 7, 11, 6, 10]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled037 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 3, 1, 0, 0, 3, 3],
   [0, 0, 0, 1, 0, 2, 3, 0, 0, 2, 1, 2],
   [0, 0, 1, 0, 2, 0, 2, 3, 2, 0, 4, 3],
   [0, 1, 0, 2, 0, 1, 2, 1, 2, 3, 0, 0],
   [0, 1, 2, 0, 1, 0, 0, 4, 3, 2, 3, 2],
   [1, 3, 3, 2, 2, 0, 0, 5, 5, 4, 3, 1],
   [2, 1, 0, 3, 1, 4, 5, 0, 0, 3, 2, 3],
   [1, 0, 0, 2, 2, 3, 5, 0, 0, 1, 3, 4],
   [1, 0, 2, 0, 3, 2, 4, 3, 1, 0, 5, 5],
   [2, 3, 1, 4, 0, 3, 3, 2, 3, 5, 0, 0],
   [1, 3, 2, 3, 0, 2, 1, 3, 4, 5, 0, 0]]

theorem noLabelled037 : Impossible labelled037 := by
  let site : Site → Site := ![1, 0, 2, 3, 8, 9, 4, 5, 7, 11, 6, 10]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled038 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 4, 1, 0, 0, 4, 4],
   [0, 0, 0, 1, 0, 2, 2, 4, 2, 0, 3, 4],
   [0, 0, 1, 0, 2, 0, 4, 0, 0, 2, 1, 2],
   [0, 1, 0, 2, 0, 1, 0, 3, 4, 2, 4, 2],
   [0, 1, 2, 0, 1, 0, 2, 1, 2, 4, 0, 0],
   [1, 4, 2, 4, 0, 2, 0, 5, 5, 3, 4, 1],
   [2, 1, 4, 0, 3, 1, 5, 0, 0, 4, 2, 4],
   [1, 0, 2, 0, 4, 2, 5, 0, 0, 1, 4, 3],
   [1, 0, 0, 2, 2, 4, 3, 4, 1, 0, 5, 5],
   [2, 4, 3, 1, 4, 0, 4, 2, 4, 5, 0, 0],
   [1, 4, 4, 2, 2, 0, 1, 4, 3, 5, 0, 0]]

theorem noLabelled038 : Impossible labelled038 := by
  let site : Site → Site := ![1, 0, 3, 2, 8, 9, 5, 4, 7, 11, 6, 10]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled039 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 4, 1, 0, 0, 4, 4],
   [0, 0, 0, 1, 0, 2, 4, 0, 0, 2, 1, 2],
   [0, 0, 1, 0, 2, 0, 2, 4, 2, 0, 3, 4],
   [0, 1, 0, 2, 0, 1, 2, 1, 2, 4, 0, 0],
   [0, 1, 2, 0, 1, 0, 0, 3, 4, 2, 4, 2],
   [1, 4, 4, 2, 2, 0, 0, 5, 5, 3, 4, 1],
   [2, 1, 0, 4, 1, 3, 5, 0, 0, 4, 2, 4],
   [1, 0, 0, 2, 2, 4, 5, 0, 0, 1, 4, 3],
   [1, 0, 2, 0, 4, 2, 3, 4, 1, 0, 5, 5],
   [2, 4, 1, 3, 0, 4, 4, 2, 4, 5, 0, 0],
   [1, 4, 2, 4, 0, 2, 1, 4, 3, 5, 0, 0]]

theorem noLabelled039 : Impossible labelled039 := by
  let site : Site → Site := ![1, 0, 2, 3, 8, 9, 4, 5, 7, 11, 6, 10]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

end Erdos132.FourEdgeObstructions
