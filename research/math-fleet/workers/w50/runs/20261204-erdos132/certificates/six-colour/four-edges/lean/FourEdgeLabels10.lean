import FourEdgeCase11
import FourEdgeCase44
import FourEdgeCase49
import FourEdgeCase55
import FourEdgeCase60
import FourEdgeCase63

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def labelled100 : Chart :=
  [[0, 0, 0, 1, 1, 4, 2, 2, 2, 4, 3, 3],
   [0, 0, 1, 0, 2, 4, 1, 1, 3, 3, 2, 4],
   [0, 1, 0, 2, 0, 3, 3, 3, 1, 4, 4, 2],
   [1, 0, 2, 0, 3, 3, 0, 0, 4, 2, 1, 4],
   [1, 2, 0, 3, 0, 5, 4, 4, 0, 3, 4, 1],
   [4, 4, 3, 3, 5, 0, 2, 2, 1, 0, 1, 0],
   [2, 1, 3, 0, 4, 2, 0, 5, 4, 1, 0, 3],
   [2, 1, 3, 0, 4, 2, 5, 0, 4, 1, 0, 3],
   [2, 3, 1, 4, 0, 1, 4, 4, 0, 5, 3, 0],
   [4, 3, 4, 2, 3, 0, 1, 1, 5, 0, 0, 1],
   [3, 2, 4, 1, 4, 1, 0, 0, 3, 0, 0, 5],
   [3, 4, 2, 4, 1, 0, 3, 3, 0, 1, 5, 0]]

theorem noLabelled100 : Impossible labelled100 := by
  let site : Site → Site := ![1, 2, 6, 7, 8, 9, 5, 11, 10, 4, 3, 0]
  let hue : Fin 6 → Fin 6 := ![1, 3, 5, 4, 2, 0]
  apply impossible_of_relabelling (new := chart55) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude55

def labelled101 : Chart :=
  [[0, 0, 0, 1, 1, 4, 2, 3, 2, 2, 3, 4],
   [0, 0, 1, 0, 2, 3, 1, 4, 3, 3, 2, 4],
   [0, 1, 0, 2, 0, 4, 3, 2, 1, 1, 4, 3],
   [1, 0, 2, 0, 3, 2, 0, 4, 4, 4, 1, 3],
   [1, 2, 0, 3, 0, 3, 4, 1, 0, 0, 4, 2],
   [4, 3, 4, 2, 3, 0, 5, 5, 2, 2, 0, 0],
   [2, 1, 3, 0, 4, 5, 0, 3, 4, 4, 0, 2],
   [3, 4, 2, 4, 1, 5, 3, 0, 0, 0, 2, 0],
   [2, 3, 1, 4, 0, 2, 4, 0, 0, 5, 3, 1],
   [2, 3, 1, 4, 0, 2, 4, 0, 5, 0, 3, 1],
   [3, 2, 4, 1, 4, 0, 0, 2, 3, 3, 0, 5],
   [4, 4, 3, 3, 2, 0, 2, 0, 1, 1, 5, 0]]

theorem noLabelled101 : Impossible labelled101 := by
  let site : Site → Site := ![0, 6, 8, 9, 11, 5, 4, 3, 1, 2, 10, 7]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart44) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude44

def labelled102 : Chart :=
  [[0, 0, 0, 1, 1, 4, 2, 3, 2, 2, 3, 4],
   [0, 0, 1, 0, 2, 4, 3, 2, 1, 1, 4, 3],
   [0, 1, 0, 2, 0, 3, 1, 4, 3, 3, 2, 4],
   [1, 0, 2, 0, 3, 3, 4, 1, 0, 0, 4, 2],
   [1, 2, 0, 3, 0, 2, 0, 4, 4, 4, 1, 3],
   [4, 4, 3, 3, 2, 0, 5, 5, 2, 2, 0, 0],
   [2, 3, 1, 4, 0, 5, 0, 3, 4, 4, 0, 2],
   [3, 2, 4, 1, 4, 5, 3, 0, 0, 0, 2, 0],
   [2, 1, 3, 0, 4, 2, 4, 0, 0, 5, 3, 1],
   [2, 1, 3, 0, 4, 2, 4, 0, 5, 0, 3, 1],
   [3, 4, 2, 4, 1, 0, 0, 2, 3, 3, 0, 5],
   [4, 3, 4, 2, 3, 0, 2, 0, 1, 1, 5, 0]]

theorem noLabelled102 : Impossible labelled102 := by
  let site : Site → Site := ![0, 6, 8, 9, 11, 5, 3, 4, 2, 1, 10, 7]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart44) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude44

def labelled103 : Chart :=
  [[0, 0, 0, 1, 1, 4, 2, 3, 2, 3, 4, 4],
   [0, 0, 1, 0, 2, 3, 1, 4, 3, 2, 4, 4],
   [0, 1, 0, 2, 0, 4, 3, 2, 1, 4, 3, 3],
   [1, 0, 2, 0, 3, 2, 0, 4, 4, 1, 3, 3],
   [1, 2, 0, 3, 0, 5, 4, 1, 0, 4, 2, 2],
   [4, 3, 4, 2, 5, 0, 1, 1, 2, 0, 0, 0],
   [2, 1, 3, 0, 4, 1, 0, 5, 4, 0, 2, 2],
   [3, 4, 2, 4, 1, 1, 5, 0, 0, 2, 0, 0],
   [2, 3, 1, 4, 0, 2, 4, 0, 0, 5, 1, 1],
   [3, 2, 4, 1, 4, 0, 0, 2, 5, 0, 1, 1],
   [4, 4, 3, 3, 2, 0, 2, 0, 1, 1, 0, 5],
   [4, 4, 3, 3, 2, 0, 2, 0, 1, 1, 5, 0]]

theorem noLabelled103 : Impossible labelled103 := by
  let site : Site → Site := ![5, 9, 10, 11, 6, 7, 4, 3, 8, 2, 0, 1]
  let hue : Fin 6 → Fin 6 := ![0, 1, 5, 2, 4, 3]
  apply impossible_of_relabelling (new := chart49) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude49

def labelled104 : Chart :=
  [[0, 0, 0, 1, 1, 4, 2, 3, 2, 4, 3, 3],
   [0, 0, 1, 0, 2, 3, 1, 4, 3, 4, 2, 2],
   [0, 1, 0, 2, 0, 4, 3, 2, 1, 3, 4, 4],
   [1, 0, 2, 0, 3, 2, 0, 4, 4, 3, 1, 1],
   [1, 2, 0, 3, 0, 3, 4, 1, 0, 2, 4, 4],
   [4, 3, 4, 2, 3, 0, 5, 5, 2, 0, 0, 0],
   [2, 1, 3, 0, 4, 5, 0, 3, 4, 2, 0, 0],
   [3, 4, 2, 4, 1, 5, 3, 0, 0, 0, 2, 2],
   [2, 3, 1, 4, 0, 2, 4, 0, 0, 5, 3, 3],
   [4, 4, 3, 3, 2, 0, 2, 0, 5, 0, 1, 1],
   [3, 2, 4, 1, 4, 0, 0, 2, 3, 1, 0, 5],
   [3, 2, 4, 1, 4, 0, 0, 2, 3, 1, 5, 0]]

theorem noLabelled104 : Impossible labelled104 := by
  let site : Site → Site := ![7, 2, 10, 11, 3, 1, 5, 4, 8, 9, 0, 6]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart63) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude63

def labelled105 : Chart :=
  [[0, 0, 0, 1, 1, 4, 2, 3, 2, 4, 3, 3],
   [0, 0, 1, 0, 2, 4, 3, 2, 1, 3, 4, 4],
   [0, 1, 0, 2, 0, 3, 1, 4, 3, 4, 2, 2],
   [1, 0, 2, 0, 3, 3, 4, 1, 0, 2, 4, 4],
   [1, 2, 0, 3, 0, 2, 0, 4, 4, 3, 1, 1],
   [4, 4, 3, 3, 2, 0, 5, 5, 2, 0, 0, 0],
   [2, 3, 1, 4, 0, 5, 0, 3, 4, 2, 0, 0],
   [3, 2, 4, 1, 4, 5, 3, 0, 0, 0, 2, 2],
   [2, 1, 3, 0, 4, 2, 4, 0, 0, 5, 3, 3],
   [4, 3, 4, 2, 3, 0, 2, 0, 5, 0, 1, 1],
   [3, 4, 2, 4, 1, 0, 0, 2, 3, 1, 0, 5],
   [3, 4, 2, 4, 1, 0, 0, 2, 3, 1, 5, 0]]

theorem noLabelled105 : Impossible labelled105 := by
  let site : Site → Site := ![7, 1, 10, 11, 4, 2, 5, 3, 8, 9, 0, 6]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart63) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude63

def labelled106 : Chart :=
  [[0, 0, 0, 1, 1, 4, 2, 4, 2, 4, 3, 3],
   [0, 0, 1, 0, 2, 3, 3, 3, 1, 4, 2, 4],
   [0, 1, 0, 2, 0, 4, 1, 4, 3, 3, 4, 2],
   [1, 0, 2, 0, 3, 2, 4, 2, 0, 3, 1, 4],
   [1, 2, 0, 3, 0, 3, 0, 3, 4, 2, 4, 1],
   [4, 3, 4, 2, 3, 0, 5, 5, 1, 0, 0, 1],
   [2, 3, 1, 4, 0, 5, 0, 2, 4, 1, 3, 0],
   [4, 3, 4, 2, 3, 5, 2, 0, 1, 0, 0, 1],
   [2, 1, 3, 0, 4, 1, 4, 1, 0, 5, 0, 3],
   [4, 4, 3, 3, 2, 0, 1, 0, 5, 0, 1, 0],
   [3, 2, 4, 1, 4, 0, 3, 0, 0, 1, 0, 5],
   [3, 4, 2, 4, 1, 1, 0, 1, 3, 0, 5, 0]]

theorem noLabelled106 : Impossible labelled106 := by
  let site : Site → Site := ![9, 11, 5, 7, 6, 10, 8, 4, 2, 3, 0, 1]
  let hue : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]
  apply impossible_of_relabelling (new := chart11) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude11

def labelled107 : Chart :=
  [[0, 0, 0, 1, 1, 4, 2, 4, 2, 4, 3, 3],
   [0, 0, 1, 0, 2, 4, 1, 4, 3, 3, 2, 4],
   [0, 1, 0, 2, 0, 3, 3, 3, 1, 4, 4, 2],
   [1, 0, 2, 0, 3, 3, 0, 3, 4, 2, 1, 4],
   [1, 2, 0, 3, 0, 2, 4, 2, 0, 3, 4, 1],
   [4, 4, 3, 3, 2, 0, 5, 5, 1, 0, 1, 0],
   [2, 1, 3, 0, 4, 5, 0, 2, 4, 1, 0, 3],
   [4, 4, 3, 3, 2, 5, 2, 0, 1, 0, 1, 0],
   [2, 3, 1, 4, 0, 1, 4, 1, 0, 5, 3, 0],
   [4, 3, 4, 2, 3, 0, 1, 0, 5, 0, 0, 1],
   [3, 2, 4, 1, 4, 1, 0, 1, 3, 0, 0, 5],
   [3, 4, 2, 4, 1, 0, 3, 0, 0, 1, 5, 0]]

theorem noLabelled107 : Impossible labelled107 := by
  let site : Site → Site := ![9, 10, 5, 7, 6, 11, 8, 3, 1, 4, 0, 2]
  let hue : Fin 6 → Fin 6 := ![0, 1, 5, 2, 3, 4]
  apply impossible_of_relabelling (new := chart11) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude11

def labelled108 : Chart :=
  [[0, 0, 0, 1, 1, 4, 3, 4, 2, 2, 2, 3],
   [0, 0, 1, 0, 2, 3, 2, 4, 1, 1, 3, 4],
   [0, 1, 0, 2, 0, 4, 4, 3, 3, 3, 1, 2],
   [1, 0, 2, 0, 3, 2, 1, 3, 0, 0, 4, 4],
   [1, 2, 0, 3, 0, 3, 4, 2, 4, 4, 0, 1],
   [4, 3, 4, 2, 3, 0, 5, 5, 1, 1, 2, 1],
   [3, 2, 4, 1, 4, 5, 0, 1, 0, 0, 3, 2],
   [4, 4, 3, 3, 2, 5, 1, 0, 2, 2, 1, 0],
   [2, 1, 3, 0, 4, 1, 0, 2, 0, 5, 4, 3],
   [2, 1, 3, 0, 4, 1, 0, 2, 5, 0, 4, 3],
   [2, 3, 1, 4, 0, 2, 3, 1, 4, 4, 0, 5],
   [3, 4, 2, 4, 1, 1, 2, 0, 3, 3, 5, 0]]

theorem noLabelled108 : Impossible labelled108 := by
  let site : Site → Site := ![0, 10, 8, 9, 5, 7, 3, 4, 2, 1, 11, 6]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart60) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude60

def labelled109 : Chart :=
  [[0, 0, 0, 1, 1, 4, 3, 4, 2, 3, 2, 2],
   [0, 0, 1, 0, 2, 4, 4, 3, 1, 2, 3, 3],
   [0, 1, 0, 2, 0, 3, 2, 4, 3, 4, 1, 1],
   [1, 0, 2, 0, 3, 3, 4, 2, 0, 1, 4, 4],
   [1, 2, 0, 3, 0, 2, 1, 3, 4, 4, 0, 0],
   [4, 4, 3, 3, 2, 0, 5, 5, 2, 1, 1, 1],
   [3, 4, 2, 4, 1, 5, 0, 1, 3, 2, 0, 0],
   [4, 3, 4, 2, 3, 5, 1, 0, 1, 0, 2, 2],
   [2, 1, 3, 0, 4, 2, 3, 1, 0, 5, 4, 4],
   [3, 2, 4, 1, 4, 1, 2, 0, 5, 0, 3, 3],
   [2, 3, 1, 4, 0, 1, 0, 2, 4, 3, 0, 5],
   [2, 3, 1, 4, 0, 1, 0, 2, 4, 3, 5, 0]]

theorem noLabelled109 : Impossible labelled109 := by
  let site : Site → Site := ![0, 8, 10, 11, 5, 7, 4, 3, 1, 2, 9, 6]
  let hue : Fin 6 → Fin 6 := ![2, 4, 5, 1, 0, 3]
  apply impossible_of_relabelling (new := chart60) site hue
  · change ∀ ⦃i j : Fin 6⦄, hue i = hue j → i = j
    decide
  · decide
  · exact exclude60

end Erdos132.FourEdgeObstructions
