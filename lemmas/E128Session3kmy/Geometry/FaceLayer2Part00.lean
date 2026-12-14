import FaceLayer1
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def basis129 : Fin 3 → U := ![2,4,5]
def fs129 : Fin 4 → H := ![22,17,20,6]
def ix129 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb129 : Fin 2 → Fin 2 → U := ![basis000,basis001]
def children129 : Fin 2 → List (List U) := ![out000,out001]
def dd129 : H → ℕ := ![1,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du129 : H → Fin 4 → ℕ := ![![0,0,0,0],![0,0,0,0],![1,0,0,5],![0,1,0,5],![1,0,0,5],![0,0,1,5],![0,0,0,1],![1,0,0,5],![0,0,1,5],![0,1,0,5],![0,0,1,5],![0,0,0,10],![1,0,0,5],![0,1,0,5],![0,0,0,5],![0,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,0],![1,0,0,0],![0,0,0,0]]
def kd129 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,2,1]]
def ka129 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku129 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-2,1]],![![0,0],![-1,1],![1,0]]]
def out129 : List (List U) := output (2 : U) children129
theorem cover129 (w : X → ℝ) (hw : w ∈ space vertices basis129) (hv : good w) : Located chart out129 w := by
  apply W160IntegerNode.internal vertices rows basis129 (2 : U) fs129 ix129 cb129 children129 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd129 du129 (by decide +kernel) kd129 ka129 ku129 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover000
  · exact cover001

def basis130 : Fin 3 → U := ![6,7,15]
def out130 : List (List U) := [List.ofFn basis130]
theorem cover130 (w : X → ℝ) (hw : w ∈ space vertices basis130) (hv : good w) : Located chart out130 w :=
  terminal vertices rows basis130 (![10,19,1] : Fin 3 → H) (by decide +kernel) w hw hv

def basis131 : Fin 3 → U := ![6,8,15]
def out131 : List (List U) := [List.ofFn basis131]
theorem cover131 (w : X → ℝ) (hw : w ∈ space vertices basis131) (hv : good w) : Located chart out131 w :=
  terminal vertices rows basis131 (![10,23,1] : Fin 3 → H) (by decide +kernel) w hw hv

def basis132 : Fin 3 → U := ![3,6,11]
def fs132 : Fin 4 → H := ![1,18,21,11]
def ix132 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb132 : Fin 2 → Fin 2 → U := ![basis002,basis003]
def children132 : Fin 2 → List (List U) := ![out002,out003]
def dd132 : H → ℕ := ![1,1,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du132 : H → Fin 4 → ℕ := ![![0,0,0,0],![1,0,0,0],![5,1,0,1],![5,0,0,1],![5,0,1,1],![5,0,0,1],![5,0,0,1],![5,0,0,1],![5,0,1,1],![5,1,0,1],![0,0,1,1],![0,0,0,1],![15,0,0,2],![0,1,0,1],![0,0,0,0],![10,0,0,1],![0,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,0]]
def kd132 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,2,1]]
def ka132 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku132 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-2,1]],![![0,0],![-1,1],![1,0]]]
def out132 : List (List U) := output (3 : U) children132
theorem cover132 (w : X → ℝ) (hw : w ∈ space vertices basis132) (hv : good w) : Located chart out132 w := by
  apply W160IntegerNode.internal vertices rows basis132 (3 : U) fs132 ix132 cb132 children132 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd132 du132 (by decide +kernel) kd132 ka132 ku132 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover002
  · exact cover003

def basis133 : Fin 3 → U := ![11,13,21]
def fs133 : Fin 4 → H := ![18,17,15,7]
def ix133 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb133 : Fin 2 → Fin 2 → U := ![basis004,basis005]
def children133 : Fin 2 → List (List U) := ![out004,out005]
def dd133 : H → ℕ := ![1,5,5,5,5,5,5,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du133 : H → Fin 4 → ℕ := ![![0,0,0,0],![1,0,0,5],![1,0,0,5],![1,1,0,5],![2,0,0,20],![1,0,0,5],![1,0,0,5],![0,0,0,1],![1,0,1,10],![1,0,0,5],![0,0,1,5],![0,0,0,0],![0,0,1,5],![0,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,0],![0,1,0,0],![1,0,0,0],![0,0,0,0],![0,0,0,0],![2,0,0,15],![0,1,0,0],![1,1,0,0]]
def kd133 : Fin 2 → Fin 3 → ℕ := ![![1,1,4],![1,3,1]]
def ka133 : Fin 2 → Fin 3 → ℤ := ![![1,0,3],![1,3,0]]
def ku133 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-3,4]],![![0,0],![-4,4],![1,0]]]
def out133 : List (List U) := output (11 : U) children133
theorem cover133 (w : X → ℝ) (hw : w ∈ space vertices basis133) (hv : good w) : Located chart out133 w := by
  apply W160IntegerNode.internal vertices rows basis133 (11 : U) fs133 ix133 cb133 children133 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd133 du133 (by decide +kernel) kd133 ka133 ku133 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover004
  · exact cover005

def basis134 : Fin 3 → U := ![11,15,18]
def fs134 : Fin 4 → H := ![16,13,21,3]
def ix134 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb134 : Fin 2 → Fin 2 → U := ![basis006,basis007]
def children134 : Fin 2 → List (List U) := ![out006,out007]
def dd134 : H → ℕ := ![1,5,5,1,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du134 : H → Fin 4 → ℕ := ![![0,0,0,0],![1,0,0,5],![1,1,0,5],![0,0,0,1],![1,0,1,5],![1,0,0,5],![1,0,0,5],![1,0,0,5],![1,0,1,5],![1,1,0,5],![1,0,1,0],![0,0,0,0],![2,0,0,15],![0,1,0,0],![0,0,0,0],![1,0,0,10],![1,0,0,0],![0,0,0,0],![1,1,0,0],![0,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,0]]
def kd134 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,1,1]]
def ka134 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku134 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,2]],![![0,0],![-2,2],![1,0]]]
def out134 : List (List U) := output (11 : U) children134
theorem cover134 (w : X → ℝ) (hw : w ∈ space vertices basis134) (hv : good w) : Located chart out134 w := by
  apply W160IntegerNode.internal vertices rows basis134 (11 : U) fs134 ix134 cb134 children134 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd134 du134 (by decide +kernel) kd134 ka134 ku134 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover006
  · exact cover007

def basis135 : Fin 3 → U := ![11,15,20]
def fs135 : Fin 4 → H := ![19,18,10,5]
def ix135 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb135 : Fin 2 → Fin 2 → U := ![basis008,basis009]
def children135 : Fin 2 → List (List U) := ![out008,out009]
def dd135 : H → ℕ := ![1,5,5,5,5,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du135 : H → Fin 4 → ℕ := ![![0,0,0,0],![1,0,0,5],![1,1,0,5],![1,0,0,5],![1,0,1,5],![0,0,0,1],![1,0,0,5],![1,0,0,5],![1,0,1,5],![1,1,0,5],![0,0,1,0],![0,0,0,0],![2,0,0,15],![1,1,0,0],![0,0,0,0],![1,0,0,10],![0,0,0,0],![0,0,0,0],![0,1,0,0],![1,0,0,0],![0,0,0,0],![1,0,1,0],![0,0,0,0],![0,0,0,0]]
def kd135 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,1,1]]
def ka135 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku135 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,2]],![![0,0],![-2,2],![1,0]]]
def out135 : List (List U) := output (11 : U) children135
theorem cover135 (w : X → ℝ) (hw : w ∈ space vertices basis135) (hv : good w) : Located chart out135 w := by
  apply W160IntegerNode.internal vertices rows basis135 (11 : U) fs135 ix135 cb135 children135 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd135 du135 (by decide +kernel) kd135 ka135 ku135 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover008
  · exact cover009

def basis136 : Fin 3 → U := ![8,15,26]
def out136 : List (List U) := [List.ofFn basis136]
theorem cover136 (w : X → ℝ) (hw : w ∈ space vertices basis136) (hv : good w) : Located chart out136 w :=
  terminal vertices rows basis136 (![11,7,21] : Fin 3 → H) (by decide +kernel) w hw hv

def basis137 : Fin 3 → U := ![1,8,21]
def fs137 : Fin 4 → H := ![1,13,10,11]
def ix137 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb137 : Fin 2 → Fin 2 → U := ![basis010,basis012]
def children137 : Fin 2 → List (List U) := ![out010,out012]
def dd137 : H → ℕ := ![1,1,5,5,5,5,5,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du137 : H → Fin 4 → ℕ := ![![0,0,0,0],![1,0,0,0],![5,1,0,0],![5,0,0,1],![5,0,1,0],![5,0,0,1],![5,0,0,1],![0,0,0,0],![5,0,1,0],![5,1,0,0],![0,0,1,0],![0,0,0,1],![5,0,0,0],![0,1,0,0],![0,0,0,0],![5,0,0,0],![0,0,0,0],![0,0,0,0],![5,1,0,0],![0,0,0,0],![0,0,0,0],![5,0,1,0],![0,0,0,0],![5,0,0,1]]
def kd137 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,1,1]]
def ka137 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku137 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,2]],![![0,0],![-2,2],![1,0]]]
def out137 : List (List U) := output (1 : U) children137
theorem cover137 (w : X → ℝ) (hw : w ∈ space vertices basis137) (hv : good w) : Located chart out137 w := by
  apply W160IntegerNode.internal vertices rows basis137 (1 : U) fs137 ix137 cb137 children137 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd137 du137 (by decide +kernel) kd137 ka137 ku137 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover010
  · exact cover012

def basis138 : Fin 3 → U := ![11,15,21]
def fs138 : Fin 4 → H := ![23,13,10,7]
def ix138 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb138 : Fin 2 → Fin 2 → U := ![basis011,basis012]
def children138 : Fin 2 → List (List U) := ![out011,out012]
def dd138 : H → ℕ := ![1,5,5,5,5,5,5,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du138 : H → Fin 4 → ℕ := ![![0,0,0,0],![1,0,0,5],![1,1,0,5],![1,0,0,5],![1,0,1,5],![1,0,0,5],![1,0,0,5],![0,0,0,1],![1,0,1,5],![1,1,0,5],![0,0,1,0],![0,0,0,0],![1,0,0,15],![0,1,0,0],![0,0,0,0],![1,0,0,10],![0,0,0,0],![0,0,0,0],![1,1,0,0],![0,0,0,0],![0,0,0,0],![1,0,1,0],![0,0,0,0],![1,0,0,0]]
def kd138 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,1,1]]
def ka138 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku138 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,2]],![![0,0],![-2,2],![1,0]]]
def out138 : List (List U) := output (11 : U) children138
theorem cover138 (w : X → ℝ) (hw : w ∈ space vertices basis138) (hv : good w) : Located chart out138 w := by
  apply W160IntegerNode.internal vertices rows basis138 (11 : U) fs138 ix138 cb138 children138 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd138 du138 (by decide +kernel) kd138 ka138 ku138 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover011
  · exact cover012

def basis139 : Fin 3 → U := ![21,22,26]
def out139 : List (List U) := [List.ofFn basis139]
theorem cover139 (w : X → ℝ) (hw : w ∈ space vertices basis139) (hv : good w) : Located chart out139 w :=
  terminal vertices rows basis139 (![10,17,13] : Fin 3 → H) (by decide +kernel) w hw hv

def basis140 : Fin 3 → U := ![15,17,26]
def fs140 : Fin 4 → H := ![21,20,15,7]
def ix140 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb140 : Fin 2 → Fin 2 → U := ![basis013,basis014]
def children140 : Fin 2 → List (List U) := ![out013,out014]
def dd140 : H → ℕ := ![1,5,5,5,5,5,5,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du140 : H → Fin 4 → ℕ := ![![0,0,0,0],![1,0,0,5],![2,0,0,20],![1,0,0,5],![1,0,0,5],![1,1,0,5],![1,0,0,5],![0,0,0,1],![1,0,0,5],![1,0,1,10],![0,0,0,0],![0,0,0,0],![0,0,1,5],![0,0,1,5],![0,0,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,0],![2,0,0,15],![0,0,0,0],![0,1,0,0],![1,0,0,0],![0,1,0,0],![1,1,0,0]]
def kd140 : Fin 2 → Fin 3 → ℕ := ![![1,1,4],![1,3,1]]
def ka140 : Fin 2 → Fin 3 → ℤ := ![![1,0,3],![1,3,0]]
def ku140 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-3,4]],![![0,0],![-4,4],![1,0]]]
def out140 : List (List U) := output (15 : U) children140
theorem cover140 (w : X → ℝ) (hw : w ∈ space vertices basis140) (hv : good w) : Located chart out140 w := by
  apply W160IntegerNode.internal vertices rows basis140 (15 : U) fs140 ix140 cb140 children140 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd140 du140 (by decide +kernel) kd140 ka140 ku140 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover013
  · exact cover014

def basis141 : Fin 3 → U := ![7,15,35]
def out141 : List (List U) := [List.ofFn basis141]
theorem cover141 (w : X → ℝ) (hw : w ∈ space vertices basis141) (hv : good w) : Located chart out141 w :=
  terminal vertices rows basis141 (![11,4,16] : Fin 3 → H) (by decide +kernel) w hw hv

def basis142 : Fin 3 → U := ![9,16,35]
def out142 : List (List U) := [List.ofFn basis142]
theorem cover142 (w : X → ℝ) (hw : w ∈ space vertices basis142) (hv : good w) : Located chart out142 w :=
  terminal vertices rows basis142 (![17,5,16] : Fin 3 → H) (by decide +kernel) w hw hv

def basis143 : Fin 3 → U := ![15,23,35]
def out143 : List (List U) := [List.ofFn basis143]
theorem cover143 (w : X → ℝ) (hw : w ∈ space vertices basis143) (hv : good w) : Located chart out143 w :=
  terminal vertices rows basis143 (![3,10,19] : Fin 3 → H) (by decide +kernel) w hw hv

def basis144 : Fin 3 → U := ![15,24,35]
def out144 : List (List U) := [List.ofFn basis144]
theorem cover144 (w : X → ℝ) (hw : w ∈ space vertices basis144) (hv : good w) : Located chart out144 w :=
  terminal vertices rows basis144 (![5,21,16] : Fin 3 → H) (by decide +kernel) w hw hv

def basis145 : Fin 3 → U := ![16,25,35]
def out145 : List (List U) := [List.ofFn basis145]
theorem cover145 (w : X → ℝ) (hw : w ∈ space vertices basis145) (hv : good w) : Located chart out145 w :=
  terminal vertices rows basis145 (![5,21,16] : Fin 3 → H) (by decide +kernel) w hw hv

def basis146 : Fin 3 → U := ![18,23,28]
def fs146 : Fin 4 → H := ![19,13,21,5]
def ix146 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb146 : Fin 2 → Fin 2 → U := ![basis015,basis017]
def children146 : Fin 2 → List (List U) := ![out015,out017]
def dd146 : H → ℕ := ![1,5,5,1,5,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du146 : H → Fin 4 → ℕ := ![![0,0,0,0],![1,0,0,5],![0,1,0,5],![0,0,0,0],![0,0,1,5],![0,0,0,1],![1,0,0,5],![1,0,0,5],![0,0,1,5],![0,1,0,5],![0,0,1,5],![0,0,0,0],![1,0,0,10],![0,1,0,0],![0,0,0,0],![0,0,0,5],![1,0,0,5],![0,0,0,0],![0,1,0,5],![1,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,0]]
def kd146 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,2,1]]
def ka146 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku146 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-2,1]],![![0,0],![-1,1],![1,0]]]
def out146 : List (List U) := output (18 : U) children146
theorem cover146 (w : X → ℝ) (hw : w ∈ space vertices basis146) (hv : good w) : Located chart out146 w := by
  apply W160IntegerNode.internal vertices rows basis146 (18 : U) fs146 ix146 cb146 children146 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd146 du146 (by decide +kernel) kd146 ka146 ku146 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover015
  · exact cover017

def basis147 : Fin 3 → U := ![20,24,28]
def fs147 : Fin 4 → H := ![16,18,10,3]
def ix147 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb147 : Fin 2 → Fin 2 → U := ![basis016,basis017]
def children147 : Fin 2 → List (List U) := ![out016,out017]
def dd147 : H → ℕ := ![1,5,5,1,5,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du147 : H → Fin 4 → ℕ := ![![0,0,0,0],![1,0,0,5],![0,1,0,5],![0,0,0,1],![0,0,1,5],![0,0,0,0],![1,0,0,5],![1,0,0,5],![0,0,1,5],![0,1,0,5],![0,0,1,0],![0,0,0,0],![1,0,0,10],![0,1,0,5],![0,0,0,0],![0,0,0,5],![1,0,0,0],![0,0,0,0],![0,1,0,0],![1,0,0,5],![0,0,0,0],![0,0,1,5],![0,0,0,0],![0,0,0,0]]
def kd147 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,2,1]]
def ka147 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku147 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-2,1]],![![0,0],![-1,1],![1,0]]]
def out147 : List (List U) := output (20 : U) children147
theorem cover147 (w : X → ℝ) (hw : w ∈ space vertices basis147) (hv : good w) : Located chart out147 w := by
  apply W160IntegerNode.internal vertices rows basis147 (20 : U) fs147 ix147 cb147 children147 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd147 du147 (by decide +kernel) kd147 ka147 ku147 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover016
  · exact cover017

def basis148 : Fin 3 → U := ![24,30,35]
def out148 : List (List U) := [List.ofFn basis148]
theorem cover148 (w : X → ℝ) (hw : w ∈ space vertices basis148) (hv : good w) : Located chart out148 w :=
  terminal vertices rows basis148 (![15,23,16] : Fin 3 → H) (by decide +kernel) w hw hv

def basis149 : Fin 3 → U := ![17,27,37]
def out149 : List (List U) := [List.ofFn basis149]
theorem cover149 (w : X → ℝ) (hw : w ∈ space vertices basis149) (hv : good w) : Located chart out149 w :=
  terminal vertices rows basis149 (![7,21,16] : Fin 3 → H) (by decide +kernel) w hw hv

def basis150 : Fin 3 → U := ![26,30,37]
def out150 : List (List U) := [List.ofFn basis150]
theorem cover150 (w : X → ℝ) (hw : w ∈ space vertices basis150) (hv : good w) : Located chart out150 w :=
  terminal vertices rows basis150 (![12,19,16] : Fin 3 → H) (by decide +kernel) w hw hv

def basis151 : Fin 3 → U := ![7,8,35]
def fs151 : Fin 4 → H := ![1,5,7,3]
def ix151 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb151 : Fin 2 → Fin 2 → U := ![basis018,basis020]
def children151 : Fin 2 → List (List U) := ![out018,out020]
def dd151 : H → ℕ := ![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du151 : H → Fin 4 → ℕ := ![![0,0,0,0],![1,0,0,0],![1,0,0,1],![0,0,0,1],![0,0,0,0],![0,1,0,0],![1,0,0,1],![0,0,1,0],![0,0,0,0],![1,0,0,1],![0,0,0,0],![0,0,0,5],![0,0,5,0],![0,0,5,5],![0,0,0,0],![0,0,0,0],![5,0,0,0],![0,0,0,0],![5,5,0,0],![0,0,5,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,5,0,0]]
def kd151 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,1,1]]
def ka151 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku151 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-1,1],![1,0]]]
def out151 : List (List U) := output (7 : U) children151
theorem cover151 (w : X → ℝ) (hw : w ∈ space vertices basis151) (hv : good w) : Located chart out151 w := by
  apply W160IntegerNode.internal vertices rows basis151 (7 : U) fs151 ix151 cb151 children151 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd151 du151 (by decide +kernel) kd151 ka151 ku151 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover018
  · exact cover020

def basis152 : Fin 3 → U := ![16,17,35]
def fs152 : Fin 4 → H := ![16,23,19,3]
def ix152 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb152 : Fin 2 → Fin 2 → U := ![basis019,basis020]
def children152 : Fin 2 → List (List U) := ![out019,out020]
def dd152 : H → ℕ := ![1,5,5,1,1,5,5,5,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du152 : H → Fin 4 → ℕ := ![![0,0,0,0],![1,0,0,5],![1,0,0,20],![0,0,0,1],![0,0,0,1],![0,1,0,5],![1,0,0,5],![0,0,1,5],![0,0,0,1],![1,0,0,10],![0,0,0,0],![0,0,0,0],![0,0,1,5],![0,0,1,5],![0,0,0,0],![0,0,0,0],![1,0,0,0],![0,0,0,0],![1,1,0,5],![0,0,1,0],![0,0,0,10],![0,0,0,0],![0,0,0,10],![0,1,0,0]]
def kd152 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,3,1]]
def ka152 : Fin 2 → Fin 3 → ℤ := ![![1,0,3],![1,3,0]]
def ku152 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-3,2]],![![0,0],![-2,2],![1,0]]]
def out152 : List (List U) := output (16 : U) children152
theorem cover152 (w : X → ℝ) (hw : w ∈ space vertices basis152) (hv : good w) : Located chart out152 w := by
  apply W160IntegerNode.internal vertices rows basis152 (16 : U) fs152 ix152 cb152 children152 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd152 du152 (by decide +kernel) kd152 ka152 ku152 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover019
  · exact cover020

def basis153 : Fin 3 → U := ![30,35,37]
def out153 : List (List U) := [List.ofFn basis153]
theorem cover153 (w : X → ℝ) (hw : w ∈ space vertices basis153) (hv : good w) : Located chart out153 w :=
  terminal vertices rows basis153 (![3,7,5] : Fin 3 → H) (by decide +kernel) w hw hv

def basis154 : Fin 3 → U := ![0,37,41]
def out154 : List (List U) := [List.ofFn basis154]
theorem cover154 (w : X → ℝ) (hw : w ∈ space vertices basis154) (hv : good w) : Located chart out154 w :=
  terminal vertices rows basis154 (![12,1,0] : Fin 3 → H) (by decide +kernel) w hw hv

def basis155 : Fin 3 → U := ![3,11,42]
def out155 : List (List U) := [List.ofFn basis155]
theorem cover155 (w : X → ℝ) (hw : w ∈ space vertices basis155) (hv : good w) : Located chart out155 w :=
  terminal vertices rows basis155 (![13,1,0] : Fin 3 → H) (by decide +kernel) w hw hv

def basis156 : Fin 3 → U := ![2,3,40]
def fs156 : Fin 4 → H := ![0,15,14,13]
def ix156 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb156 : Fin 2 → Fin 2 → U := ![basis024,basis026]
def children156 : Fin 2 → List (List U) := ![out024,out026]
def dd156 : H → ℕ := ![1,1,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du156 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,0,0],![5,0,0,1],![5,0,0,1],![5,1,0,1],![10,0,1,1],![5,0,0,1],![5,0,0,1],![20,0,0,2],![5,0,0,1],![15,0,0,2],![5,0,1,1],![0,1,0,1],![0,0,0,1],![0,0,1,0],![0,1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![5,0,1,0],![0,1,0,0],![0,0,0,0],![0,0,0,0]]
def kd156 : Fin 2 → Fin 3 → ℕ := ![![1,1,3],![1,4,1]]
def ka156 : Fin 2 → Fin 3 → ℤ := ![![1,0,4],![1,4,0]]
def ku156 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-4,3]],![![0,0],![-3,3],![1,0]]]
def out156 : List (List U) := output (2 : U) children156
theorem cover156 (w : X → ℝ) (hw : w ∈ space vertices basis156) (hv : good w) : Located chart out156 w := by
  apply W160IntegerNode.internal vertices rows basis156 (2 : U) fs156 ix156 cb156 children156 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd156 du156 (by decide +kernel) kd156 ka156 ku156 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover024
  · exact cover026

def basis157 : Fin 3 → U := ![10,11,40]
def fs157 : Fin 4 → H := ![0,15,14,1]
def ix157 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb157 : Fin 2 → Fin 2 → U := ![basis025,basis026]
def children157 : Fin 2 → List (List U) := ![out025,out026]
def dd157 : H → ℕ := ![1,1,1,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du157 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,0,1],![1,0,0,1],![1,0,0,1],![5,1,0,10],![10,0,1,5],![1,0,0,1],![1,0,0,1],![4,0,0,4],![1,0,0,1],![15,0,0,15],![5,0,1,0],![0,1,0,5],![0,0,0,0],![0,0,1,0],![0,1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![5,0,1,0],![0,1,0,5],![0,0,0,0],![0,0,0,0]]
def kd157 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,1,1]]
def ka157 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku157 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-1,1],![1,0]]]
def out157 : List (List U) := output (10 : U) children157
theorem cover157 (w : X → ℝ) (hw : w ∈ space vertices basis157) (hv : good w) : Located chart out157 w := by
  apply W160IntegerNode.internal vertices rows basis157 (10 : U) fs157 ix157 cb157 children157 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd157 du157 (by decide +kernel) kd157 ka157 ku157 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover025
  · exact cover026

def basis158 : Fin 3 → U := ![4,9,43]
def out158 : List (List U) := [List.ofFn basis158]
theorem cover158 (w : X → ℝ) (hw : w ∈ space vertices basis158) (hv : good w) : Located chart out158 w :=
  terminal vertices rows basis158 (![10,22,0] : Fin 3 → H) (by decide +kernel) w hw hv

def basis159 : Fin 3 → U := ![2,4,40]
def fs159 : Fin 4 → H := ![0,17,20,12]
def ix159 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb159 : Fin 2 → Fin 2 → U := ![basis027,basis028]
def children159 : Fin 2 → List (List U) := ![out027,out028]
def dd159 : H → ℕ := ![1,1,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du159 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,0,0],![5,0,0,1],![5,1,0,1],![5,0,0,1],![5,0,1,1],![5,0,0,1],![5,0,0,1],![5,0,1,1],![5,1,0,1],![0,0,1,1],![15,0,0,2],![0,0,0,1],![0,1,0,1],![10,0,0,1],![0,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd159 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,2,1]]
def ka159 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku159 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-2,1]],![![0,0],![-1,1],![1,0]]]
def out159 : List (List U) := output (2 : U) children159
theorem cover159 (w : X → ℝ) (hw : w ∈ space vertices basis159) (hv : good w) : Located chart out159 w := by
  apply W160IntegerNode.internal vertices rows basis159 (2 : U) fs159 ix159 cb159 children159 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd159 du159 (by decide +kernel) kd159 ka159 ku159 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover027
  · exact cover028

def basis160 : Fin 3 → U := ![37,39,41]
def fs160 : Fin 4 → H := ![10,22,16,1]
def ix160 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb160 : Fin 2 → Fin 2 → U := ![basis029,basis030]
def children160 : Fin 2 → List (List U) := ![out029,out030]
def dd160 : H → ℕ := ![15,1,15,15,15,15,5,15,15,15,1,1,1,1,1,1,1,1,3,1,3,1,1,3]
def du160 : H → Fin 4 → ℕ := ![![1,1,0,0],![0,0,0,1],![1,4,0,15],![1,1,0,0],![1,1,0,0],![4,4,0,15],![1,0,0,5],![1,1,0,0],![2,2,0,0],![1,1,0,15],![1,0,0,0],![1,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,0],![2,2,0,30],![0,0,0,0],![1,4,0,0],![0,0,0,0],![0,1,0,0],![2,2,0,15]]
def kd160 : Fin 2 → Fin 3 → ℕ := ![![1,1,3],![1,8,1]]
def ka160 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku160 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-8,9]],![![0,0],![-3,9],![1,0]]]
def out160 : List (List U) := output (37 : U) children160
theorem cover160 (w : X → ℝ) (hw : w ∈ space vertices basis160) (hv : good w) : Located chart out160 w := by
  apply W160IntegerNode.internal vertices rows basis160 (37 : U) fs160 ix160 cb160 children160 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd160 du160 (by decide +kernel) kd160 ka160 ku160 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover029
  · exact cover030

def basis161 : Fin 3 → U := ![6,15,47]
def out161 : List (List U) := [List.ofFn basis161]
theorem cover161 (w : X → ℝ) (hw : w ∈ space vertices basis161) (hv : good w) : Located chart out161 w :=
  terminal vertices rows basis161 (![10,1,0] : Fin 3 → H) (by decide +kernel) w hw hv

def basis162 : Fin 3 → U := ![4,6,43]
def fs162 : Fin 4 → H := ![0,15,14,10]
def ix162 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb162 : Fin 2 → Fin 2 → U := ![basis031,basis033]
def children162 : Fin 2 → List (List U) := ![out031,out033]
def dd162 : H → ℕ := ![1,1,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du162 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,0,0],![5,1,0,1],![10,0,1,1],![5,0,0,1],![5,0,0,1],![5,0,0,1],![5,0,0,1],![5,0,0,1],![20,0,0,2],![0,0,0,1],![5,0,1,1],![0,1,0,1],![15,0,0,2],![0,0,1,0],![0,1,0,0],![0,0,0,0],![5,0,1,0],![0,1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd162 : Fin 2 → Fin 3 → ℕ := ![![1,1,3],![1,4,1]]
def ka162 : Fin 2 → Fin 3 → ℤ := ![![1,0,4],![1,4,0]]
def ku162 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-4,3]],![![0,0],![-3,3],![1,0]]]
def out162 : List (List U) := output (4 : U) children162
theorem cover162 (w : X → ℝ) (hw : w ∈ space vertices basis162) (hv : good w) : Located chart out162 w := by
  apply W160IntegerNode.internal vertices rows basis162 (4 : U) fs162 ix162 cb162 children162 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd162 du162 (by decide +kernel) kd162 ka162 ku162 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover031
  · exact cover033

def basis163 : Fin 3 → U := ![14,15,43]
def fs163 : Fin 4 → H := ![0,15,14,1]
def ix163 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb163 : Fin 2 → Fin 2 → U := ![basis032,basis033]
def children163 : Fin 2 → List (List U) := ![out032,out033]
def dd163 : H → ℕ := ![1,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du163 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,0,1],![5,1,0,10],![10,0,1,5],![1,0,0,1],![1,0,0,1],![1,0,0,1],![1,0,0,1],![1,0,0,1],![4,0,0,4],![0,0,0,0],![5,0,1,0],![0,1,0,5],![15,0,0,15],![0,0,1,0],![0,1,0,0],![0,0,0,0],![5,0,1,0],![0,1,0,5],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd163 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,1,1]]
def ka163 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku163 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-1,1],![1,0]]]
def out163 : List (List U) := output (14 : U) children163
theorem cover163 (w : X → ℝ) (hw : w ∈ space vertices basis163) (hv : good w) : Located chart out163 w := by
  apply W160IntegerNode.internal vertices rows basis163 (14 : U) fs163 ix163 cb163 children163 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd163 du163 (by decide +kernel) kd163 ka163 ku163 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover032
  · exact cover033

def basis164 : Fin 3 → U := ![14,34,43]
def fs164 : Fin 4 → H := ![0,16,11,12]
def ix164 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb164 : Fin 2 → Fin 2 → U := ![basis034,basis035]
def children164 : Fin 2 → List (List U) := ![out034,out035]
def dd164 : H → ℕ := ![1,5,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du164 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,1,0,1],![5,0,0,2],![5,0,1,1],![5,0,0,1],![5,0,0,1],![5,0,0,1],![5,0,0,1],![5,0,0,1],![20,0,0,4],![0,0,0,0],![0,0,1,0],![0,0,0,1],![0,0,1,1],![10,0,0,2],![0,0,0,0],![0,1,0,0],![15,0,0,2],![0,1,0,1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd164 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,3,1]]
def ka164 : Fin 2 → Fin 3 → ℤ := ![![1,0,3],![1,3,0]]
def ku164 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-3,2]],![![0,0],![-2,2],![1,0]]]
def out164 : List (List U) := output (14 : U) children164
theorem cover164 (w : X → ℝ) (hw : w ∈ space vertices basis164) (hv : good w) : Located chart out164 w := by
  apply W160IntegerNode.internal vertices rows basis164 (14 : U) fs164 ix164 cb164 children164 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd164 du164 (by decide +kernel) kd164 ka164 ku164 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover034
  · exact cover035

def basis165 : Fin 3 → U := ![10,31,40]
def fs165 : Fin 4 → H := ![0,19,11,12]
def ix165 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb165 : Fin 2 → Fin 2 → U := ![basis036,basis037]
def children165 : Fin 2 → List (List U) := ![out036,out037]
def dd165 : H → ℕ := ![1,5,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du165 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,1,0,1],![5,0,0,1],![5,0,0,1],![5,0,0,2],![5,0,1,1],![5,0,0,1],![5,0,0,1],![20,0,0,4],![5,0,0,1],![0,0,1,1],![0,0,1,0],![0,0,0,1],![0,0,0,0],![10,0,0,2],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,1,0,0],![15,0,0,2],![0,1,0,1],![0,0,0,0],![0,0,0,0]]
def kd165 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,3,1]]
def ka165 : Fin 2 → Fin 3 → ℤ := ![![1,0,3],![1,3,0]]
def ku165 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-3,2]],![![0,0],![-2,2],![1,0]]]
def out165 : List (List U) := output (10 : U) children165
theorem cover165 (w : X → ℝ) (hw : w ∈ space vertices basis165) (hv : good w) : Located chart out165 w := by
  apply W160IntegerNode.internal vertices rows basis165 (10 : U) fs165 ix165 cb165 children165 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd165 du165 (by decide +kernel) kd165 ka165 ku165 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover036
  · exact cover037

def basis166 : Fin 3 → U := ![2,7,40]
def fs166 : Fin 4 → H := ![0,19,4,12]
def ix166 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb166 : Fin 2 → Fin 2 → U := ![basis038,basis039]
def children166 : Fin 2 → List (List U) := ![out038,out039]
def dd166 : H → ℕ := ![1,1,5,5,1,1,5,5,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du166 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,0,0],![5,0,0,1],![5,0,0,1],![0,0,1,0],![2,0,2,0],![5,0,0,1],![5,0,0,1],![2,0,2,0],![5,0,0,1],![5,0,10,0],![10,0,5,1],![0,0,0,1],![0,1,0,1],![5,0,5,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,1,0,0],![10,0,5,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd166 : Fin 2 → Fin 3 → ℕ := ![![1,1,3],![1,1,1]]
def ka166 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku166 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,2]],![![0,0],![-3,2],![1,0]]]
def out166 : List (List U) := output (2 : U) children166
theorem cover166 (w : X → ℝ) (hw : w ∈ space vertices basis166) (hv : good w) : Located chart out166 w := by
  apply W160IntegerNode.internal vertices rows basis166 (2 : U) fs166 ix166 cb166 children166 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd166 du166 (by decide +kernel) kd166 ka166 ku166 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover038
  · exact cover039

def basis167 : Fin 3 → U := ![40,43,53]
def fs167 : Fin 4 → H := ![19,17,10,4]
def ix167 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb167 : Fin 2 → Fin 2 → U := ![basis040,basis041]
def children167 : Fin 2 → List (List U) := ![out040,out041]
def dd167 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du167 : H → Fin 4 → ℕ := ![![1,0,0,5],![0,0,0,0],![1,0,0,5],![1,1,0,5],![0,0,0,1],![1,0,1,5],![1,0,0,5],![1,0,0,5],![1,0,1,5],![1,1,0,5],![0,0,1,0],![2,0,0,15],![0,0,0,0],![1,1,0,0],![1,0,0,10],![0,0,0,0],![0,0,0,0],![0,1,0,0],![0,0,0,0],![1,0,0,0],![1,0,1,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd167 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,1,1]]
def ka167 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku167 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,2]],![![0,0],![-2,2],![1,0]]]
def out167 : List (List U) := output (40 : U) children167
theorem cover167 (w : X → ℝ) (hw : w ∈ space vertices basis167) (hv : good w) : Located chart out167 w := by
  apply W160IntegerNode.internal vertices rows basis167 (40 : U) fs167 ix167 cb167 children167 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd167 du167 (by decide +kernel) kd167 ka167 ku167 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover040
  · exact cover041

def basis168 : Fin 3 → U := ![43,44,55]
def fs168 : Fin 4 → H := ![20,21,14,4]
def ix168 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb168 : Fin 2 → Fin 2 → U := ![basis042,basis043]
def children168 : Fin 2 → List (List U) := ![out042,out043]
def dd168 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du168 : H → Fin 4 → ℕ := ![![1,0,0,5],![0,0,0,0],![1,0,0,5],![2,0,0,20],![0,0,0,1],![1,0,0,5],![1,1,0,5],![1,0,0,5],![1,0,0,5],![1,0,1,10],![0,0,0,0],![2,0,0,15],![0,0,0,0],![2,0,0,15],![0,0,1,0],![0,0,0,0],![0,0,0,0],![0,0,1,5],![0,0,0,0],![1,1,0,0],![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,1,0,0]]
def kd168 : Fin 2 → Fin 3 → ℕ := ![![1,1,4],![1,3,1]]
def ka168 : Fin 2 → Fin 3 → ℤ := ![![1,0,3],![1,3,0]]
def ku168 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-3,4]],![![0,0],![-4,4],![1,0]]]
def out168 : List (List U) := output (43 : U) children168
theorem cover168 (w : X → ℝ) (hw : w ∈ space vertices basis168) (hv : good w) : Located chart out168 w := by
  apply W160IntegerNode.internal vertices rows basis168 (43 : U) fs168 ix168 cb168 children168 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd168 du168 (by decide +kernel) kd168 ka168 ku168 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover042
  · exact cover043

def basis169 : Fin 3 → U := ![53,55,56]
def out169 : List (List U) := [List.ofFn basis169]
theorem cover169 (w : X → ℝ) (hw : w ∈ space vertices basis169) (hv : good w) : Located chart out169 w :=
  terminal vertices rows basis169 (![10,17,21] : Fin 3 → H) (by decide +kernel) w hw hv

def basis170 : Fin 3 → U := ![9,43,57]
def out170 : List (List U) := [List.ofFn basis170]
theorem cover170 (w : X → ℝ) (hw : w ∈ space vertices basis170) (hv : good w) : Located chart out170 w :=
  terminal vertices rows basis170 (![12,6,20] : Fin 3 → H) (by decide +kernel) w hw hv

def basis171 : Fin 3 → U := ![5,9,54]
def fs171 : Fin 4 → H := ![0,13,10,12]
def ix171 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb171 : Fin 2 → Fin 2 → U := ![basis044,basis046]
def children171 : Fin 2 → List (List U) := ![out044,out046]
def dd171 : H → ℕ := ![1,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du171 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,0,0,0],![5,0,0,1],![5,1,0,0],![5,0,0,1],![5,0,1,0],![0,0,0,0],![5,0,0,1],![5,0,1,0],![5,1,0,0],![0,0,1,0],![5,0,0,0],![0,0,0,1],![0,1,0,0],![5,0,0,0],![0,0,0,0],![0,0,0,0],![5,1,0,0],![0,0,0,0],![0,0,0,0],![5,0,1,0],![0,0,0,0],![5,0,0,1],![0,0,0,0]]
def kd171 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,1,1]]
def ka171 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku171 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,2]],![![0,0],![-2,2],![1,0]]]
def out171 : List (List U) := output (5 : U) children171
theorem cover171 (w : X → ℝ) (hw : w ∈ space vertices basis171) (hv : good w) : Located chart out171 w := by
  apply W160IntegerNode.internal vertices rows basis171 (5 : U) fs171 ix171 cb171 children171 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd171 du171 (by decide +kernel) kd171 ka171 ku171 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover044
  · exact cover046

def basis172 : Fin 3 → U := ![40,43,54]
def fs172 : Fin 4 → H := ![22,13,10,6]
def ix172 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb172 : Fin 2 → Fin 2 → U := ![basis045,basis046]
def children172 : Fin 2 → List (List U) := ![out045,out046]
def dd172 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du172 : H → Fin 4 → ℕ := ![![1,0,0,5],![0,0,0,0],![1,0,0,5],![1,1,0,5],![1,0,0,5],![1,0,1,5],![0,0,0,1],![1,0,0,5],![1,0,1,5],![1,1,0,5],![0,0,1,0],![1,0,0,15],![0,0,0,0],![0,1,0,0],![1,0,0,10],![0,0,0,0],![0,0,0,0],![1,1,0,0],![0,0,0,0],![0,0,0,0],![1,0,1,0],![0,0,0,0],![1,0,0,0],![0,0,0,0]]
def kd172 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,1,1]]
def ka172 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku172 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,2]],![![0,0],![-2,2],![1,0]]]
def out172 : List (List U) := output (40 : U) children172
theorem cover172 (w : X → ℝ) (hw : w ∈ space vertices basis172) (hv : good w) : Located chart out172 w := by
  apply W160IntegerNode.internal vertices rows basis172 (40 : U) fs172 ix172 cb172 children172 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd172 du172 (by decide +kernel) kd172 ka172 ku172 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover045
  · exact cover046

def basis173 : Fin 3 → U := ![43,45,57]
def fs173 : Fin 4 → H := ![20,21,14,6]
def ix173 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb173 : Fin 2 → Fin 2 → U := ![basis048,basis049]
def children173 : Fin 2 → List (List U) := ![out048,out049]
def dd173 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du173 : H → Fin 4 → ℕ := ![![1,0,0,5],![0,0,0,0],![1,0,0,5],![2,0,0,20],![1,1,0,5],![1,0,0,5],![0,0,0,1],![1,0,0,5],![1,0,0,5],![1,0,1,10],![0,0,0,0],![0,0,1,5],![0,0,0,0],![0,0,1,5],![0,0,1,0],![0,0,0,0],![0,0,0,0],![2,0,0,15],![0,0,0,0],![0,0,0,0],![1,0,0,0],![0,1,0,0],![1,1,0,0],![0,1,0,0]]
def kd173 : Fin 2 → Fin 3 → ℕ := ![![1,1,4],![1,3,1]]
def ka173 : Fin 2 → Fin 3 → ℤ := ![![1,0,3],![1,3,0]]
def ku173 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-3,4]],![![0,0],![-4,4],![1,0]]]
def out173 : List (List U) := output (43 : U) children173
theorem cover173 (w : X → ℝ) (hw : w ∈ space vertices basis173) (hv : good w) : Located chart out173 w := by
  apply W160IntegerNode.internal vertices rows basis173 (43 : U) fs173 ix173 cb173 children173 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd173 du173 (by decide +kernel) kd173 ka173 ku173 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover048
  · exact cover049

def basis174 : Fin 3 → U := ![54,57,58]
def out174 : List (List U) := [List.ofFn basis174]
theorem cover174 (w : X → ℝ) (hw : w ∈ space vertices basis174) (hv : good w) : Located chart out174 w :=
  terminal vertices rows basis174 (![10,13,21] : Fin 3 → H) (by decide +kernel) w hw hv

def basis175 : Fin 3 → U := ![40,46,54]
def fs175 : Fin 4 → H := ![17,18,14,6]
def ix175 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb175 : Fin 2 → Fin 2 → U := ![basis051,basis052]
def children175 : Fin 2 → List (List U) := ![out051,out052]
def dd175 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du175 : H → Fin 4 → ℕ := ![![1,0,0,5],![0,0,0,0],![1,1,0,5],![1,0,0,5],![1,0,0,5],![2,0,0,20],![0,0,0,1],![1,0,0,5],![1,0,1,10],![1,0,0,5],![0,0,1,5],![0,0,1,5],![0,0,0,0],![0,0,0,0],![0,0,1,0],![0,0,0,0],![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,0,0],![2,0,0,15],![0,0,0,0],![1,1,0,0],![0,1,0,0]]
def kd175 : Fin 2 → Fin 3 → ℕ := ![![1,1,4],![1,3,1]]
def ka175 : Fin 2 → Fin 3 → ℤ := ![![1,0,3],![1,3,0]]
def ku175 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-3,4]],![![0,0],![-4,4],![1,0]]]
def out175 : List (List U) := output (40 : U) children175
theorem cover175 (w : X → ℝ) (hw : w ∈ space vertices basis175) (hv : good w) : Located chart out175 w := by
  apply W160IntegerNode.internal vertices rows basis175 (40 : U) fs175 ix175 cb175 children175 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd175 du175 (by decide +kernel) kd175 ka175 ku175 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover051
  · exact cover052

end W160ConcreteFan
