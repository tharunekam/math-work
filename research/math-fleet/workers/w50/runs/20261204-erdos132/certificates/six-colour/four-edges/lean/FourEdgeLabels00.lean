import FourEdgeCase01

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def labelled000 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 0, 3, 3, 3, 0, 1],
   [0, 0, 0, 1, 0, 2, 0, 3, 4, 2, 2, 3],
   [0, 0, 1, 0, 2, 0, 2, 2, 1, 3, 0, 0],
   [0, 1, 0, 2, 0, 1, 2, 2, 3, 0, 3, 4],
   [0, 1, 2, 0, 1, 0, 3, 0, 0, 2, 2, 1],
   [1, 0, 0, 2, 2, 3, 0, 5, 5, 4, 1, 3],
   [1, 3, 3, 2, 2, 0, 5, 0, 0, 1, 4, 3],
   [2, 3, 4, 1, 3, 0, 5, 0, 0, 3, 3, 2],
   [1, 3, 2, 3, 0, 2, 4, 1, 3, 0, 5, 5],
   [1, 0, 2, 0, 3, 2, 1, 4, 3, 5, 0, 0],
   [2, 1, 3, 0, 4, 1, 3, 3, 2, 5, 0, 0]]

theorem noLabelled000 : Impossible labelled000 := by
  let site : Site → Site := ![1, 0, 3, 2, 10, 6, 5, 4, 11, 7, 9, 8]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled001 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 0, 3, 3, 3, 0, 1],
   [0, 0, 0, 1, 0, 2, 2, 2, 1, 3, 0, 0],
   [0, 0, 1, 0, 2, 0, 0, 3, 4, 2, 2, 3],
   [0, 1, 0, 2, 0, 1, 3, 0, 0, 2, 2, 1],
   [0, 1, 2, 0, 1, 0, 2, 2, 3, 0, 3, 4],
   [1, 0, 2, 0, 3, 2, 0, 5, 5, 4, 1, 3],
   [1, 3, 2, 3, 0, 2, 5, 0, 0, 1, 4, 3],
   [2, 3, 1, 4, 0, 3, 5, 0, 0, 3, 3, 2],
   [1, 3, 3, 2, 2, 0, 4, 1, 3, 0, 5, 5],
   [1, 0, 0, 2, 2, 3, 1, 4, 3, 5, 0, 0],
   [2, 1, 0, 3, 1, 4, 3, 3, 2, 5, 0, 0]]

theorem noLabelled001 : Impossible labelled001 := by
  let site : Site → Site := ![1, 0, 2, 3, 10, 6, 4, 5, 11, 7, 9, 8]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled002 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 0, 4, 4, 4, 0, 1],
   [0, 0, 0, 1, 0, 2, 0, 4, 3, 2, 2, 4],
   [0, 0, 1, 0, 2, 0, 2, 2, 1, 4, 0, 0],
   [0, 1, 0, 2, 0, 1, 2, 2, 4, 0, 4, 3],
   [0, 1, 2, 0, 1, 0, 4, 0, 0, 2, 2, 1],
   [1, 0, 0, 2, 2, 4, 0, 5, 5, 3, 1, 4],
   [1, 4, 4, 2, 2, 0, 5, 0, 0, 1, 3, 4],
   [2, 4, 3, 1, 4, 0, 5, 0, 0, 4, 4, 2],
   [1, 4, 2, 4, 0, 2, 3, 1, 4, 0, 5, 5],
   [1, 0, 2, 0, 4, 2, 1, 3, 4, 5, 0, 0],
   [2, 1, 4, 0, 3, 1, 4, 4, 2, 5, 0, 0]]

theorem noLabelled002 : Impossible labelled002 := by
  let site : Site → Site := ![1, 0, 3, 2, 10, 6, 5, 4, 11, 7, 9, 8]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled003 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 0, 4, 4, 4, 0, 1],
   [0, 0, 0, 1, 0, 2, 2, 2, 1, 4, 0, 0],
   [0, 0, 1, 0, 2, 0, 0, 4, 3, 2, 2, 4],
   [0, 1, 0, 2, 0, 1, 4, 0, 0, 2, 2, 1],
   [0, 1, 2, 0, 1, 0, 2, 2, 4, 0, 4, 3],
   [1, 0, 2, 0, 4, 2, 0, 5, 5, 3, 1, 4],
   [1, 4, 2, 4, 0, 2, 5, 0, 0, 1, 3, 4],
   [2, 4, 1, 3, 0, 4, 5, 0, 0, 4, 4, 2],
   [1, 4, 4, 2, 2, 0, 3, 1, 4, 0, 5, 5],
   [1, 0, 0, 2, 2, 4, 1, 3, 4, 5, 0, 0],
   [2, 1, 0, 4, 1, 3, 4, 4, 2, 5, 0, 0]]

theorem noLabelled003 : Impossible labelled003 := by
  let site : Site → Site := ![1, 0, 2, 3, 10, 6, 4, 5, 11, 7, 9, 8]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled004 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 3, 0, 1, 0, 3, 3],
   [0, 0, 0, 1, 0, 2, 2, 2, 3, 0, 3, 4],
   [0, 0, 1, 0, 2, 0, 3, 0, 0, 2, 2, 1],
   [0, 1, 0, 2, 0, 1, 0, 3, 4, 2, 2, 3],
   [0, 1, 2, 0, 1, 0, 2, 2, 1, 3, 0, 0],
   [1, 3, 2, 3, 0, 2, 0, 5, 5, 4, 1, 3],
   [1, 0, 2, 0, 3, 2, 5, 0, 0, 1, 4, 3],
   [2, 1, 3, 0, 4, 1, 5, 0, 0, 3, 3, 2],
   [1, 0, 0, 2, 2, 3, 4, 1, 3, 0, 5, 5],
   [1, 3, 3, 2, 2, 0, 1, 4, 3, 5, 0, 0],
   [2, 3, 4, 1, 3, 0, 3, 3, 2, 5, 0, 0]]

theorem noLabelled004 : Impossible labelled004 := by
  let site : Site → Site := ![1, 0, 3, 2, 7, 9, 5, 4, 8, 10, 6, 11]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled005 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 3, 0, 1, 0, 3, 3],
   [0, 0, 0, 1, 0, 2, 3, 0, 0, 2, 2, 1],
   [0, 0, 1, 0, 2, 0, 2, 2, 3, 0, 3, 4],
   [0, 1, 0, 2, 0, 1, 2, 2, 1, 3, 0, 0],
   [0, 1, 2, 0, 1, 0, 0, 3, 4, 2, 2, 3],
   [1, 3, 3, 2, 2, 0, 0, 5, 5, 4, 1, 3],
   [1, 0, 0, 2, 2, 3, 5, 0, 0, 1, 4, 3],
   [2, 1, 0, 3, 1, 4, 5, 0, 0, 3, 3, 2],
   [1, 0, 2, 0, 3, 2, 4, 1, 3, 0, 5, 5],
   [1, 3, 2, 3, 0, 2, 1, 4, 3, 5, 0, 0],
   [2, 3, 1, 4, 0, 3, 3, 3, 2, 5, 0, 0]]

theorem noLabelled005 : Impossible labelled005 := by
  let site : Site → Site := ![1, 0, 2, 3, 7, 9, 4, 5, 8, 10, 6, 11]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled006 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 4, 0, 1, 0, 4, 4],
   [0, 0, 0, 1, 0, 2, 2, 2, 4, 0, 4, 3],
   [0, 0, 1, 0, 2, 0, 4, 0, 0, 2, 2, 1],
   [0, 1, 0, 2, 0, 1, 0, 4, 3, 2, 2, 4],
   [0, 1, 2, 0, 1, 0, 2, 2, 1, 4, 0, 0],
   [1, 4, 2, 4, 0, 2, 0, 5, 5, 3, 1, 4],
   [1, 0, 2, 0, 4, 2, 5, 0, 0, 1, 3, 4],
   [2, 1, 4, 0, 3, 1, 5, 0, 0, 4, 4, 2],
   [1, 0, 0, 2, 2, 4, 3, 1, 4, 0, 5, 5],
   [1, 4, 4, 2, 2, 0, 1, 3, 4, 5, 0, 0],
   [2, 4, 3, 1, 4, 0, 4, 4, 2, 5, 0, 0]]

theorem noLabelled006 : Impossible labelled006 := by
  let site : Site → Site := ![1, 0, 3, 2, 7, 9, 5, 4, 8, 10, 6, 11]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled007 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 1, 2],
   [0, 0, 0, 0, 1, 1, 4, 0, 1, 0, 4, 4],
   [0, 0, 0, 1, 0, 2, 4, 0, 0, 2, 2, 1],
   [0, 0, 1, 0, 2, 0, 2, 2, 4, 0, 4, 3],
   [0, 1, 0, 2, 0, 1, 2, 2, 1, 4, 0, 0],
   [0, 1, 2, 0, 1, 0, 0, 4, 3, 2, 2, 4],
   [1, 4, 4, 2, 2, 0, 0, 5, 5, 3, 1, 4],
   [1, 0, 0, 2, 2, 4, 5, 0, 0, 1, 3, 4],
   [2, 1, 0, 4, 1, 3, 5, 0, 0, 4, 4, 2],
   [1, 0, 2, 0, 4, 2, 3, 1, 4, 0, 5, 5],
   [1, 4, 2, 4, 0, 2, 1, 3, 4, 5, 0, 0],
   [2, 4, 1, 3, 0, 4, 4, 4, 2, 5, 0, 0]]

theorem noLabelled007 : Impossible labelled007 := by
  let site : Site → Site := ![1, 0, 2, 3, 7, 9, 4, 5, 8, 10, 6, 11]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled008 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 0, 3, 3, 3, 1, 0],
   [0, 0, 0, 1, 0, 2, 0, 3, 4, 2, 3, 2],
   [0, 0, 1, 0, 2, 0, 2, 2, 1, 3, 0, 0],
   [0, 1, 0, 2, 0, 1, 2, 2, 3, 0, 4, 3],
   [0, 1, 2, 0, 1, 0, 3, 0, 0, 2, 1, 2],
   [1, 0, 0, 2, 2, 3, 0, 5, 5, 4, 3, 1],
   [1, 3, 3, 2, 2, 0, 5, 0, 0, 1, 3, 4],
   [2, 3, 4, 1, 3, 0, 5, 0, 0, 3, 2, 3],
   [1, 3, 2, 3, 0, 2, 4, 1, 3, 0, 5, 5],
   [2, 1, 3, 0, 4, 1, 3, 3, 2, 5, 0, 0],
   [1, 0, 2, 0, 3, 2, 1, 4, 3, 5, 0, 0]]

theorem noLabelled008 : Impossible labelled008 := by
  let site : Site → Site := ![1, 0, 3, 2, 11, 6, 5, 4, 10, 7, 9, 8]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

def labelled009 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 2, 1],
   [0, 0, 0, 0, 1, 1, 0, 3, 3, 3, 1, 0],
   [0, 0, 0, 1, 0, 2, 2, 2, 1, 3, 0, 0],
   [0, 0, 1, 0, 2, 0, 0, 3, 4, 2, 3, 2],
   [0, 1, 0, 2, 0, 1, 3, 0, 0, 2, 1, 2],
   [0, 1, 2, 0, 1, 0, 2, 2, 3, 0, 4, 3],
   [1, 0, 2, 0, 3, 2, 0, 5, 5, 4, 3, 1],
   [1, 3, 2, 3, 0, 2, 5, 0, 0, 1, 3, 4],
   [2, 3, 1, 4, 0, 3, 5, 0, 0, 3, 2, 3],
   [1, 3, 3, 2, 2, 0, 4, 1, 3, 0, 5, 5],
   [2, 1, 0, 3, 1, 4, 3, 3, 2, 5, 0, 0],
   [1, 0, 0, 2, 2, 3, 1, 4, 3, 5, 0, 0]]

theorem noLabelled009 : Impossible labelled009 := by
  let site : Site → Site := ![1, 0, 2, 3, 11, 6, 4, 5, 10, 7, 9, 8]
  let hue : Fin 6 → Fin 6 := ![0, 1, 2, 3, 4, 5]
  apply impossible_of_relabelling (new := chart01) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude01

end Erdos132.FourEdgeObstructions
