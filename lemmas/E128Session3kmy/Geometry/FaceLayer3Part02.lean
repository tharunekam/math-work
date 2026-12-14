import FaceLayer2
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def basis392 : Fin 4 → U := ![3,6,42,47]
def fs392 : Fin 6 → H := ![18,20,17,21,13,10]
def ix392 : Fin 6 → Fin 2 := ![0,0,0,1,0,0]
def cb392 : Fin 2 → Fin 3 → U := ![basis218,basis220]
def children392 : Fin 2 → List (List U) := ![out218,out220]
def dd392 : H → ℕ := ![5,1,15,15,5,10,15,15,10,15,1,3,3,1,1,1,1,1,1,1,1,1,1,1]
def du392 : H → Fin 6 → ℕ := ![![0,1,1,0,0,0],![0,0,0,0,0,0],![3,0,0,0,1,1],![0,0,3,0,1,1],![0,0,1,0,0,1],![1,1,0,0,0,1],![0,0,0,0,1,1],![0,0,0,0,1,1],![1,1,0,2,0,1],![3,0,3,0,1,1],![0,0,0,0,0,1],![0,0,0,0,1,1],![0,0,0,0,2,2],![0,0,0,0,1,0],![0,0,0,0,0,0],![1,0,0,1,0,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![1,0,0,0,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0]]
def kd392 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,3],![2,1,3,1]]
def ka392 : Fin 2 → Fin 4 → ℤ := ![![0,0,0,1],![1,0,2,0]]
def ku392 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![-2,4,0]],![![4,-3,0],![1,0,0],![6,-6,1],![0,1,0]]]
def out392 : List (List U) := output (67 : U) children392
theorem cover392 (w : X → ℝ) (hw : w ∈ space vertices basis392) (hv : good w) : Located chart out392 w := by
  apply W160IntegerNode.internal vertices rows basis392 (67 : U) fs392 ix392 cb392 children392 1 (![2,-4,0,3] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd392 du392 (by decide +kernel) kd392 ka392 ku392 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover218
  · exact cover220

def basis393 : Fin 4 → U := ![9,58,59,67]
def fs393 : Fin 5 → H := ![15,18,21,23,12]
def ix393 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb393 : Fin 1 → Fin 3 → U := ![basis226]
def children393 : Fin 1 → List (List U) := ![out226]
def dd393 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du393 : H → Fin 5 → ℕ := ![![1,0,0,1,0],![0,0,0,0,0],![0,1,0,1,1],![0,0,1,1,1],![0,0,1,1,1],![0,1,0,1,0],![0,0,0,0,0],![0,0,0,1,1],![1,0,0,1,0],![1,0,0,1,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,1],![0,0,0,0,0],![1,0,0,0,0],![0,0,0,0,0],![0,0,1,1,1],![0,1,0,0,0],![0,0,0,0,0],![0,1,0,1,0],![0,0,1,0,0],![0,0,0,2,1],![0,0,0,1,0]]
def kd393 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka393 : Fin 1 → Fin 4 → ℤ := ![![1,0,0,0]]
def ku393 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]]]
def out393 : List (List U) := output (9 : U) children393
theorem cover393 (w : X → ℝ) (hw : w ∈ space vertices basis393) (hv : good w) : Located chart out393 w := by
  apply W160IntegerNode.internal vertices rows basis393 (9 : U) fs393 ix393 cb393 children393 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd393 du393 (by decide +kernel) kd393 ka393 ku393 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover226

def basis394 : Fin 4 → U := ![22,27,38,67]
def fs394 : Fin 7 → H := ![15,20,18,17,21,7,1]
def ix394 : Fin 7 → Fin 3 := ![0,0,0,1,2,0,0]
def cb394 : Fin 3 → Fin 3 → U := ![basis176,basis217,basis222]
def children394 : Fin 3 → List (List U) := ![out176,out217,out222]
def dd394 : H → ℕ := ![5,1,5,5,5,5,1,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du394 : H → Fin 7 → ℕ := ![![1,0,0,0,0,5,0],![0,0,0,0,0,0,1],![0,1,0,0,0,0,5],![0,0,0,1,0,0,5],![0,0,0,1,0,0,5],![0,1,0,0,0,0,5],![0,0,0,0,0,0,1],![0,0,0,0,0,1,0],![1,0,0,0,0,5,5],![1,0,0,0,0,5,5],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,1,0,0,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,10,5],![0,0,0,0,0,5,10]]
def kd394 : Fin 3 → Fin 4 → ℕ := ![![1,1,1,1],![2,1,1,1],![1,2,1,1]]
def ka394 : Fin 3 → Fin 4 → ℤ := ![![0,0,0,1],![1,0,1,1],![1,1,1,1]]
def ku394 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]],![![2,0,-1],![1,0,0],![0,1,-1],![0,0,0]],![![2,-1,-1],![4,-2,-1],![1,0,-1],![0,0,0]]]
def out394 : List (List U) := output (67 : U) children394
theorem cover394 (w : X → ℝ) (hw : w ∈ space vertices basis394) (hv : good w) : Located chart out394 w := by
  apply W160IntegerNode.internal vertices rows basis394 (67 : U) fs394 ix394 cb394 children394 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd394 du394 (by decide +kernel) kd394 ka394 ku394 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover176
  · exact cover217
  · exact cover222

def basis395 : Fin 4 → U := ![8,45,58,67]
def fs395 : Fin 6 → H := ![15,20,18,21,7,6]
def ix395 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb395 : Fin 2 → Fin 3 → U := ![basis194,basis226]
def children395 : Fin 2 → List (List U) := ![out194,out226]
def dd395 : H → ℕ := ![5,1,5,5,5,5,1,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du395 : H → Fin 6 → ℕ := ![![1,0,0,0,5,0],![0,0,0,0,0,0],![0,1,0,0,0,5],![0,0,0,1,5,5],![0,0,0,1,5,0],![0,1,0,0,0,5],![0,0,0,0,0,1],![0,0,0,0,1,0],![1,0,0,0,5,0],![1,0,0,0,5,5],![0,0,0,0,0,0],![0,0,0,0,0,5],![0,0,0,0,0,0],![0,0,0,0,0,5],![0,0,0,0,0,0],![1,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,1,5,0],![0,0,1,0,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,10,0],![0,0,0,0,5,5]]
def kd395 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,3,1,1]]
def ka395 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,0],![1,1,0,0]]
def ku395 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]],![![0,0,0],![4,-2,0],![1,0,0],![0,0,1]]]
def out395 : List (List U) := output (8 : U) children395
theorem cover395 (w : X → ℝ) (hw : w ∈ space vertices basis395) (hv : good w) : Located chart out395 w := by
  apply W160IntegerNode.internal vertices rows basis395 (8 : U) fs395 ix395 cb395 children395 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd395 du395 (by decide +kernel) kd395 ka395 ku395 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover194
  · exact cover226

def basis396 : Fin 4 → U := ![57,58,59,67]
def fs396 : Fin 5 → H := ![15,18,21,23,11]
def ix396 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb396 : Fin 1 → Fin 3 → U := ![basis226]
def children396 : Fin 1 → List (List U) := ![out226]
def dd396 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du396 : H → Fin 5 → ℕ := ![![1,0,0,1,1],![0,0,0,0,0],![0,1,0,1,1],![0,0,1,1,2],![0,0,1,1,1],![0,1,0,1,1],![0,0,0,0,0],![0,0,0,1,1],![1,0,0,1,1],![1,0,0,1,2],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,1],![1,0,0,0,0],![0,0,0,0,0],![0,0,1,1,2],![0,1,0,0,0],![0,0,0,0,0],![0,1,0,1,1],![0,0,1,0,0],![0,0,0,2,1],![0,0,0,1,0]]
def kd396 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka396 : Fin 1 → Fin 4 → ℤ := ![![1,0,0,0]]
def ku396 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]]]
def out396 : List (List U) := output (57 : U) children396
theorem cover396 (w : X → ℝ) (hw : w ∈ space vertices basis396) (hv : good w) : Located chart out396 w := by
  apply W160IntegerNode.internal vertices rows basis396 (57 : U) fs396 ix396 cb396 children396 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd396 du396 (by decide +kernel) kd396 ka396 ku396 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover226

def basis397 : Fin 4 → U := ![41,46,51,65]
def fs397 : Fin 7 → H := ![15,2,17,16,22,6,23]
def ix397 : Fin 7 → Fin 2 := ![0,1,0,0,0,0,0]
def cb397 : Fin 2 → Fin 3 → U := ![basis198,basis199]
def children397 : Fin 2 → List (List U) := ![out198,out199]
def dd397 : H → ℕ := ![10,1,1,10,10,5,1,10,5,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du397 : H → Fin 7 → ℕ := ![![2,0,1,0,0,0,1],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,1],![0,0,1,0,0,0,1],![1,0,0,0,0,0,2],![0,0,0,0,0,1,0],![0,0,1,0,0,0,1],![1,0,0,0,0,0,1],![2,0,1,0,0,0,1],![0,0,0,0,0,5,0],![0,0,0,0,0,5,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,0,0,0],![0,0,0,1,0,0,0],![0,0,1,0,0,0,0],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,5,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,0,1]]
def kd397 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,2],![3,3,1,1]]
def ka397 : Fin 2 → Fin 4 → ℤ := ![![0,0,0,1],![1,3,0,0]]
def ku397 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![-3,0,4]],![![4,-2,0],![4,-6,2],![1,0,0],![0,1,0]]]
def out397 : List (List U) := output (72 : U) children397
theorem cover397 (w : X → ℝ) (hw : w ∈ space vertices basis397) (hv : good w) : Located chart out397 w := by
  apply W160IntegerNode.internal vertices rows basis397 (72 : U) fs397 ix397 cb397 children397 1 (![3,0,-4,2] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd397 du397 (by decide +kernel) kd397 ka397 ku397 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover198
  · exact cover199

def basis398 : Fin 4 → U := ![58,59,67,68]
def fs398 : Fin 5 → H := ![15,18,16,21,23]
def ix398 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb398 : Fin 1 → Fin 3 → U := ![basis226]
def children398 : Fin 1 → List (List U) := ![out226]
def dd398 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du398 : H → Fin 5 → ℕ := ![![1,0,1,0,1],![0,0,0,0,0],![0,1,0,0,1],![0,0,1,1,1],![0,0,1,1,1],![0,1,0,0,1],![0,0,0,0,0],![0,0,1,0,1],![1,0,0,0,1],![1,0,1,0,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![1,0,0,0,0],![0,0,1,0,0],![0,0,2,1,1],![0,1,0,0,0],![0,0,0,0,0],![0,1,0,0,1],![0,0,0,1,0],![0,0,1,0,2],![0,0,0,0,1]]
def kd398 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka398 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku398 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out398 : List (List U) := output (68 : U) children398
theorem cover398 (w : X → ℝ) (hw : w ∈ space vertices basis398) (hv : good w) : Located chart out398 w := by
  apply W160IntegerNode.internal vertices rows basis398 (68 : U) fs398 ix398 cb398 children398 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd398 du398 (by decide +kernel) kd398 ka398 ku398 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover226

def basis399 : Fin 4 → U := ![8,59,68,70]
def fs399 : Fin 6 → H := ![15,20,16,6,22,23]
def ix399 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb399 : Fin 2 → Fin 3 → U := ![basis227,basis229]
def children399 : Fin 2 → List (List U) := ![out227,out229]
def dd399 : H → ℕ := ![10,1,10,5,10,10,1,10,10,5,1,1,1,1,1,1,1,2,1,1,1,1,1,1]
def du399 : H → Fin 6 → ℕ := ![![2,0,1,0,1,0],![0,0,0,0,0,0],![1,1,0,0,0,2],![0,0,1,0,0,1],![0,0,1,0,1,0],![1,1,0,0,0,2],![0,0,0,1,0,0],![0,0,1,0,1,0],![1,1,0,0,0,0],![1,0,1,0,0,1],![0,0,0,0,0,0],![0,0,0,5,0,0],![0,0,0,0,0,0],![0,0,0,5,0,0],![0,0,0,0,0,0],![1,0,0,0,0,0],![0,0,1,0,0,0],![0,0,3,0,1,0],![1,0,0,0,0,1],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,1]]
def kd399 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,3],![1,2,1,1]]
def ka399 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,1],![1,1,0,0]]
def ku399 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![-2,2,2]],![![0,0,0],![2,-3,2],![1,0,0],![0,1,0]]]
def out399 : List (List U) := output (8 : U) children399
theorem cover399 (w : X → ℝ) (hw : w ∈ space vertices basis399) (hv : good w) : Located chart out399 w := by
  apply W160IntegerNode.internal vertices rows basis399 (8 : U) fs399 ix399 cb399 children399 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd399 du399 (by decide +kernel) kd399 ka399 ku399 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover227
  · exact cover229

def basis400 : Fin 4 → U := ![65,68,70,72]
def out400 : List (List U) := [List.ofFn basis400]
theorem cover400 (w : X → ℝ) (hw : w ∈ space vertices basis400) (hv : good w) : Located chart out400 w :=
  terminal vertices rows basis400 (![10,22,13,20] : Fin 4 → H) (by decide +kernel) w hw hv

def basis401 : Fin 4 → U := ![8,36,56,71]
def fs401 : Fin 5 → H := ![15,18,7,1,23]
def ix401 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb401 : Fin 2 → Fin 3 → U := ![basis209,basis231]
def children401 : Fin 2 → List (List U) := ![out209,out231]
def dd401 : H → ℕ := ![5,1,5,5,1,5,5,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du401 : H → Fin 5 → ℕ := ![![1,0,5,0,0],![0,0,0,1,0],![1,0,0,5,1],![0,0,5,0,1],![0,0,0,0,0],![1,0,0,5,1],![0,0,5,0,1],![0,0,1,0,0],![1,0,5,5,0],![1,0,0,5,1],![0,0,0,0,0],![0,0,5,0,1],![0,0,0,0,0],![0,0,5,0,1],![0,0,0,5,0],![1,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,1,0,0,0],![0,0,10,0,0],![1,0,5,5,0],![0,0,5,0,0],![0,0,0,0,0],![0,0,0,0,1]]
def kd401 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,1,2,1]]
def ka401 : Fin 2 → Fin 4 → ℤ := ![![1,1,0,0],![1,0,1,0]]
def ku401 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![-2,2,0],![1,0,0],![0,0,1]],![![0,0,0],![1,0,0],![-1,2,0],![0,0,1]]]
def out401 : List (List U) := output (8 : U) children401
theorem cover401 (w : X → ℝ) (hw : w ∈ space vertices basis401) (hv : good w) : Located chart out401 w := by
  apply W160IntegerNode.internal vertices rows basis401 (8 : U) fs401 ix401 cb401 children401 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd401 du401 (by decide +kernel) kd401 ka401 ku401 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover209
  · exact cover231

def basis402 : Fin 4 → U := ![5,7,9,73]
def out402 : List (List U) := [List.ofFn basis402]
theorem cover402 (w : X → ℝ) (hw : w ∈ space vertices basis402) (hv : good w) : Located chart out402 w :=
  terminal vertices rows basis402 (![10,6,17,0] : Fin 4 → H) (by decide +kernel) w hw hv

def basis403 : Fin 4 → U := ![2,5,7,40]
def fs403 : Fin 7 → H := ![0,19,22,14,13,4,12]
def ix403 : Fin 7 → Fin 3 := ![0,0,0,0,0,1,2]
def cb403 : Fin 3 → Fin 3 → U := ![basis166,basis234,basis235]
def children403 : Fin 3 → List (List U) := ![out166,out234,out235]
def dd403 : H → ℕ := ![1,1,5,10,1,5,10,5,5,10,1,2,1,1,1,1,1,1,1,1,1,1,1,1]
def du403 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,0,0,0,0,0,0],![5,0,0,0,0,0,1],![0,0,0,1,1,0,0],![0,0,0,0,0,1,0],![5,0,0,1,0,5,0],![0,0,0,1,1,0,0],![5,0,0,0,0,0,1],![5,0,0,1,0,5,0],![0,0,0,1,1,0,0],![0,0,0,1,0,5,0],![0,0,0,3,1,0,0],![0,0,0,0,0,0,1],![0,0,0,0,1,0,0],![0,0,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0],![10,0,0,0,0,5,0],![0,0,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0]]
def kd403 : Fin 3 → Fin 4 → ℕ := ![![1,1,1,1],![2,1,1,3],![2,1,1,1]]
def ka403 : Fin 3 → Fin 4 → ℤ := ![![0,1,0,0],![1,1,0,1],![1,1,1,0]]
def ku403 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,0,0],![0,1,0],![0,0,1]],![![0,2,-1],![0,0,0],![1,0,0],![-1,4,-1]],![![0,2,-1],![0,0,0],![-3,4,-1],![1,0,0]]]
def out403 : List (List U) := output (5 : U) children403
theorem cover403 (w : X → ℝ) (hw : w ∈ space vertices basis403) (hv : good w) : Located chart out403 w := by
  apply W160IntegerNode.internal vertices rows basis403 (5 : U) fs403 ix403 cb403 children403 1 (![0,1,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd403 du403 (by decide +kernel) kd403 ka403 ku403 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover166
  · exact cover234
  · exact cover235

def basis404 : Fin 4 → U := ![5,40,54,73]
def out404 : List (List U) := [List.ofFn basis404]
theorem cover404 (w : X → ℝ) (hw : w ∈ space vertices basis404) (hv : good w) : Located chart out404 w :=
  terminal vertices rows basis404 (![12,6,17,19] : Fin 4 → H) (by decide +kernel) w hw hv

def basis405 : Fin 4 → U := ![1,8,46,56]
def fs405 : Fin 6 → H := ![19,22,13,21,18,4]
def ix405 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb405 : Fin 2 → Fin 3 → U := ![basis233,basis236]
def children405 : Fin 2 → List (List U) := ![out233,out236]
def dd405 : H → ℕ := ![10,1,10,5,1,10,5,10,10,10,1,1,1,1,1,1,1,1,1,1,2,1,1,2]
def du405 : H → Fin 6 → ℕ := ![![1,1,0,0,0,0],![0,0,0,0,0,0],![1,1,0,0,2,0],![0,0,1,0,0,5],![0,0,0,0,0,1],![1,1,0,0,2,10],![0,0,1,0,0,5],![1,1,0,0,0,0],![1,1,0,0,0,10],![0,0,1,0,1,0],![0,0,0,0,0,5],![0,0,1,0,0,5],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,1,0],![1,0,0,0,0,0],![1,3,0,0,0,0],![0,0,0,1,0,0],![0,1,0,0,0,0],![0,0,1,0,1,10]]
def kd405 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,2],![1,1,3,1]]
def ka405 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,1],![1,0,1,0]]
def ku405 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![2,-3,2]],![![0,0,0],![1,0,0],![2,-2,2],![0,1,0]]]
def out405 : List (List U) := output (1 : U) children405
theorem cover405 (w : X → ℝ) (hw : w ∈ space vertices basis405) (hv : good w) : Located chart out405 w := by
  apply W160IntegerNode.internal vertices rows basis405 (1 : U) fs405 ix405 cb405 children405 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd405 du405 (by decide +kernel) kd405 ka405 ku405 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover233
  · exact cover236

def basis406 : Fin 4 → U := ![5,9,54,73]
def fs406 : Fin 5 → H := ![19,11,13,10,12]
def ix406 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb406 : Fin 1 → Fin 3 → U := ![basis171]
def children406 : Fin 1 → List (List U) := ![out171]
def dd406 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du406 : H → Fin 5 → ℕ := ![![1,1,0,0,0],![0,0,0,0,0],![1,1,0,0,1],![0,1,1,0,0],![0,1,0,0,1],![1,1,0,1,0],![0,0,0,0,0],![1,1,0,0,1],![1,1,0,1,0],![0,1,1,0,0],![0,0,0,1,0],![0,1,0,0,0],![0,0,0,0,1],![0,0,1,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,1,1,0,0],![0,0,0,0,0],![1,0,0,0,0],![2,1,0,1,0],![0,0,0,0,0],![1,1,0,0,1],![0,0,0,0,0]]
def kd406 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka406 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku406 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out406 : List (List U) := output (73 : U) children406
theorem cover406 (w : X → ℝ) (hw : w ∈ space vertices basis406) (hv : good w) : Located chart out406 w := by
  apply W160IntegerNode.internal vertices rows basis406 (73 : U) fs406 ix406 cb406 children406 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd406 du406 (by decide +kernel) kd406 ka406 ku406 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover171

def basis407 : Fin 4 → U := ![40,43,53,54]
def fs407 : Fin 7 → H := ![22,19,17,13,4,6,10]
def ix407 : Fin 7 → Fin 2 := ![0,1,0,0,0,0,0]
def cb407 : Fin 2 → Fin 3 → U := ![basis167,basis172]
def children407 : Fin 2 → List (List U) := ![out167,out172]
def dd407 : H → ℕ := ![5,1,5,5,1,5,1,5,5,5,1,2,1,1,2,1,1,1,1,1,1,1,1,1]
def du407 : H → Fin 7 → ℕ := ![![1,0,0,0,0,5,0],![0,0,0,0,0,0,0],![1,0,0,0,0,5,0],![0,0,1,0,0,5,0],![0,0,0,0,1,0,0],![1,0,0,0,0,5,1],![0,0,0,0,0,1,0],![1,0,0,0,0,5,0],![1,0,0,0,0,5,1],![0,0,1,0,0,5,0],![0,0,0,0,0,0,1],![0,0,1,0,0,15,1],![0,0,0,0,0,0,0],![0,0,0,1,0,0,0],![0,0,1,0,0,5,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0],![1,1,0,0,0,0,1],![0,0,0,0,0,0,0],![1,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
def kd407 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,2],![1,1,2,1]]
def ka407 : Fin 2 → Fin 4 → ℤ := ![![0,0,0,1],![0,0,1,0]]
def ku407 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![2,1,-2]],![![1,0,0],![0,1,0],![2,1,-2],![0,0,1]]]
def out407 : List (List U) := output (73 : U) children407
theorem cover407 (w : X → ℝ) (hw : w ∈ space vertices basis407) (hv : good w) : Located chart out407 w := by
  apply W160IntegerNode.internal vertices rows basis407 (73 : U) fs407 ix407 cb407 children407 1 (![-2,-1,2,2] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd407 du407 (by decide +kernel) kd407 ka407 ku407 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover167
  · exact cover172

def basis408 : Fin 4 → U := ![5,46,59,73]
def out408 : List (List U) := [List.ofFn basis408]
theorem cover408 (w : X → ℝ) (hw : w ∈ space vertices basis408) (hv : good w) : Located chart out408 w :=
  terminal vertices rows basis408 (![12,6,17,19] : Fin 4 → H) (by decide +kernel) w hw hv

def basis409 : Fin 4 → U := ![40,46,54,73]
def fs409 : Fin 5 → H := ![19,17,18,14,6]
def ix409 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb409 : Fin 1 → Fin 3 → U := ![basis175]
def children409 : Fin 1 → List (List U) := ![out175]
def dd409 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du409 : H → Fin 5 → ℕ := ![![1,1,0,0,5],![0,0,0,0,0],![1,1,1,0,5],![0,1,0,0,5],![0,1,0,0,5],![1,2,0,0,20],![0,0,0,0,1],![1,1,0,0,5],![1,1,0,1,10],![0,1,0,0,5],![0,0,0,1,5],![0,0,0,1,5],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,0],![0,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![1,0,0,0,0],![2,2,0,0,15],![0,0,0,0,0],![1,1,1,0,0],![0,0,1,0,0]]
def kd409 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka409 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku409 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out409 : List (List U) := output (73 : U) children409
theorem cover409 (w : X → ℝ) (hw : w ∈ space vertices basis409) (hv : good w) : Located chart out409 w := by
  apply W160IntegerNode.internal vertices rows basis409 (73 : U) fs409 ix409 cb409 children409 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd409 du409 (by decide +kernel) kd409 ka409 ku409 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover175

def basis410 : Fin 4 → U := ![1,46,58,73]
def fs410 : Fin 5 → H := ![19,17,18,21,6]
def ix410 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb410 : Fin 1 → Fin 3 → U := ![basis178]
def children410 : Fin 1 → List (List U) := ![out178]
def dd410 : H → ℕ := ![10,1,10,5,5,10,1,10,10,10,1,1,1,1,1,1,1,1,1,1,2,1,1,2]
def du410 : H → Fin 5 → ℕ := ![![2,1,1,0,0],![0,0,0,0,0],![2,1,3,0,0],![0,1,0,0,5],![0,1,0,0,5],![2,1,3,0,10],![0,0,0,0,1],![2,1,1,0,0],![2,1,1,0,10],![0,1,1,0,0],![0,0,0,0,5],![0,0,0,0,5],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![1,0,0,0,0],![4,1,3,0,0],![0,0,0,1,0],![1,1,1,0,0],![0,1,1,0,10]]
def kd410 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka410 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku410 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out410 : List (List U) := output (73 : U) children410
theorem cover410 (w : X → ℝ) (hw : w ∈ space vertices basis410) (hv : good w) : Located chart out410 w := by
  apply W160IntegerNode.internal vertices rows basis410 (73 : U) fs410 ix410 cb410 children410 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd410 du410 (by decide +kernel) kd410 ka410 ku410 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover178

def basis411 : Fin 4 → U := ![40,53,64,73]
def out411 : List (List U) := [List.ofFn basis411]
theorem cover411 (w : X → ℝ) (hw : w ∈ space vertices basis411) (hv : good w) : Located chart out411 w :=
  terminal vertices rows basis411 (![4,13,16,22] : Fin 4 → H) (by decide +kernel) w hw hv

def basis412 : Fin 4 → U := ![55,56,66,73]
def out412 : List (List U) := [List.ofFn basis412]
theorem cover412 (w : X → ℝ) (hw : w ∈ space vertices basis412) (hv : good w) : Located chart out412 w :=
  terminal vertices rows basis412 (![14,21,16,22] : Fin 4 → H) (by decide +kernel) w hw hv

def basis413 : Fin 4 → U := ![7,64,66,73]
def out413 : List (List U) := [List.ofFn basis413]
theorem cover413 (w : X → ℝ) (hw : w ∈ space vertices basis413) (hv : good w) : Located chart out413 w :=
  terminal vertices rows basis413 (![12,10,17,22] : Fin 4 → H) (by decide +kernel) w hw hv

def basis414 : Fin 4 → U := ![53,55,64,73]
def fs414 : Fin 5 → H := ![22,16,17,10,14]
def ix414 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb414 : Fin 1 → Fin 3 → U := ![basis189]
def children414 : Fin 1 → List (List U) := ![out189]
def dd414 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du414 : H → Fin 5 → ℕ := ![![1,1,0,0,1],![0,0,0,0,0],![1,0,0,0,1],![0,0,1,0,1],![0,0,0,0,0],![1,0,0,1,1],![0,1,0,0,1],![1,1,0,0,1],![1,0,0,1,1],![0,0,1,0,1],![0,0,0,1,0],![0,1,0,0,2],![0,0,0,0,0],![0,0,1,0,1],![0,0,0,0,1],![0,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![1,1,0,0,1],![2,0,0,1,1],![0,0,0,0,0],![1,0,0,0,0],![0,0,0,0,0]]
def kd414 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka414 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku414 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out414 : List (List U) := output (73 : U) children414
theorem cover414 (w : X → ℝ) (hw : w ∈ space vertices basis414) (hv : good w) : Located chart out414 w := by
  apply W160IntegerNode.internal vertices rows basis414 (73 : U) fs414 ix414 cb414 children414 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd414 du414 (by decide +kernel) kd414 ka414 ku414 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover189

def basis415 : Fin 4 → U := ![5,9,68,73]
def out415 : List (List U) := [List.ofFn basis415]
theorem cover415 (w : X → ℝ) (hw : w ∈ space vertices basis415) (hv : good w) : Located chart out415 w :=
  terminal vertices rows basis415 (![10,13,16,19] : Fin 4 → H) (by decide +kernel) w hw hv

def basis416 : Fin 4 → U := ![9,57,68,73]
def out416 : List (List U) := [List.ofFn basis416]
theorem cover416 (w : X → ℝ) (hw : w ∈ space vertices basis416) (hv : good w) : Located chart out416 w :=
  terminal vertices rows basis416 (![12,11,16,19] : Fin 4 → H) (by decide +kernel) w hw hv

def basis417 : Fin 4 → U := ![57,58,68,73]
def out417 : List (List U) := [List.ofFn basis417]
theorem cover417 (w : X → ℝ) (hw : w ∈ space vertices basis417) (hv : good w) : Located chart out417 w :=
  terminal vertices rows basis417 (![11,21,16,19] : Fin 4 → H) (by decide +kernel) w hw hv

def basis418 : Fin 4 → U := ![5,59,68,73]
def out418 : List (List U) := [List.ofFn basis418]
theorem cover418 (w : X → ℝ) (hw : w ∈ space vertices basis418) (hv : good w) : Located chart out418 w :=
  terminal vertices rows basis418 (![10,18,16,19] : Fin 4 → H) (by decide +kernel) w hw hv

def basis419 : Fin 4 → U := ![54,59,68,73]
def out419 : List (List U) := [List.ofFn basis419]
theorem cover419 (w : X → ℝ) (hw : w ∈ space vertices basis419) (hv : good w) : Located chart out419 w :=
  terminal vertices rows basis419 (![10,18,16,19] : Fin 4 → H) (by decide +kernel) w hw hv

def basis420 : Fin 4 → U := ![41,46,51,64]
def fs420 : Fin 7 → H := ![22,19,2,16,17,6,18]
def ix420 : Fin 7 → Fin 3 := ![0,0,0,1,0,2,0]
def cb420 : Fin 3 → Fin 3 → U := ![basis198,basis238,basis243]
def children420 : Fin 3 → List (List U) := ![out198,out238,out243]
def dd420 : H → ℕ := ![10,1,1,10,10,5,1,10,5,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du420 : H → Fin 7 → ℕ := ![![1,1,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,0,1,0,1],![0,0,0,0,1,0,1],![0,1,0,0,0,0,2],![0,0,0,0,0,1,0],![1,1,0,1,0,0,0],![0,1,0,0,0,0,1],![0,0,0,0,1,0,1],![0,0,0,0,0,5,0],![0,0,0,0,0,5,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,0,1],![0,1,0,0,0,0,0],![0,1,5,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,0,0,0],![0,0,0,0,0,0,1]]
def kd420 : Fin 3 → Fin 4 → ℕ := ![![1,1,1,1],![3,1,1,1],![3,3,1,1]]
def ka420 : Fin 3 → Fin 4 → ℤ := ![![0,0,0,1],![2,0,1,1],![3,1,1,1]]
def ku420 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]],![![3,0,-2],![1,0,0],![0,1,-1],![0,0,0]],![![4,-1,-3],![4,-1,-1],![1,0,-1],![0,0,0]]]
def out420 : List (List U) := output (64 : U) children420
theorem cover420 (w : X → ℝ) (hw : w ∈ space vertices basis420) (hv : good w) : Located chart out420 w := by
  apply W160IntegerNode.internal vertices rows basis420 (64 : U) fs420 ix420 cb420 children420 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd420 du420 (by decide +kernel) kd420 ka420 ku420 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover198
  · exact cover238
  · exact cover243

def basis421 : Fin 4 → U := ![7,9,66,73]
def fs421 : Fin 5 → H := ![5,16,4,6,12]
def ix421 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb421 : Fin 1 → Fin 3 → U := ![basis200]
def children421 : Fin 1 → List (List U) := ![out200]
def dd421 : H → ℕ := ![5,1,5,5,1,1,1,5,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du421 : H → Fin 5 → ℕ := ![![5,1,0,0,0],![0,0,0,0,0],![5,0,0,0,1],![0,1,0,0,1],![0,0,1,0,0],![1,0,0,0,0],![0,0,0,1,0],![5,1,0,0,1],![1,0,0,0,0],![0,1,0,0,1],![0,0,0,0,0],![0,0,0,5,0],![0,0,0,0,1],![0,0,0,5,1],![0,0,0,0,0],![0,0,0,0,0],![0,1,0,0,0],![0,1,5,0,0],![0,0,0,0,0],![5,0,0,5,0],![10,0,0,0,0],![0,0,0,0,0],![5,0,5,0,0],![0,0,0,0,0]]
def kd421 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka421 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku421 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out421 : List (List U) := output (73 : U) children421
theorem cover421 (w : X → ℝ) (hw : w ∈ space vertices basis421) (hv : good w) : Located chart out421 w := by
  apply W160IntegerNode.internal vertices rows basis421 (73 : U) fs421 ix421 cb421 children421 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd421 du421 (by decide +kernel) kd421 ka421 ku421 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover200

def basis422 : Fin 4 → U := ![43,55,57,66]
def fs422 : Fin 7 → H := ![22,19,20,16,4,6,14]
def ix422 : Fin 7 → Fin 3 := ![0,0,0,0,0,1,2]
def cb422 : Fin 3 → Fin 3 → U := ![basis239,basis241,basis244]
def children422 : Fin 3 → List (List U) := ![out239,out241,out244]
def dd422 : H → ℕ := ![5,1,10,5,1,10,1,5,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du422 : H → Fin 7 → ℕ := ![![1,0,0,0,0,5,0],![0,0,0,0,0,0,0],![0,0,1,0,0,0,1],![0,0,0,1,0,0,2],![0,0,0,0,1,0,0],![0,0,1,0,0,0,1],![0,0,0,0,0,1,0],![1,0,0,0,0,5,0],![0,0,1,0,0,0,1],![0,0,0,1,0,0,2],![0,0,0,0,0,0,0],![0,0,0,0,0,5,1],![0,0,0,0,0,0,0],![0,0,0,0,0,5,1],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,1,5,0,1],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
def kd422 : Fin 3 → Fin 4 → ℕ := ![![1,1,2,1],![1,2,1,1],![1,4,4,1]]
def ka422 : Fin 3 → Fin 4 → ℤ := ![![1,0,3,0],![1,3,0,3],![1,3,3,0]]
def ku422 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![-2,0,1],![0,1,0]],![![0,0,0],![-2,0,1],![1,0,0],![-4,1,1]],![![0,0,0],![1,-1,1],![-1,1,1],![1,0,0]]]
def out422 : List (List U) := output (43 : U) children422
theorem cover422 (w : X → ℝ) (hw : w ∈ space vertices basis422) (hv : good w) : Located chart out422 w := by
  apply W160IntegerNode.internal vertices rows basis422 (43 : U) fs422 ix422 cb422 children422 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd422 du422 (by decide +kernel) kd422 ka422 ku422 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover239
  · exact cover241
  · exact cover244

def basis423 : Fin 4 → U := ![44,45,56,66]
def fs423 : Fin 7 → H := ![22,19,20,16,4,6,21]
def ix423 : Fin 7 → Fin 3 := ![0,0,0,1,0,2,0]
def cb423 : Fin 3 → Fin 3 → U := ![basis197,basis237,basis242]
def children423 : Fin 3 → List (List U) := ![out197,out237,out242]
def dd423 : H → ℕ := ![10,1,10,5,1,10,1,10,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du423 : H → Fin 7 → ℕ := ![![1,1,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,1,0,0,0,1],![0,0,0,1,0,0,2],![0,0,0,0,1,0,0],![0,0,1,0,0,0,1],![0,0,0,0,0,1,0],![1,1,0,1,0,0,0],![0,0,1,0,0,0,1],![0,0,0,1,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,5,0],![0,0,0,0,0,0,0],![0,0,0,0,0,5,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,1,5,0,0],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,1],![1,0,0,0,0,0,0],![0,0,0,0,0,0,1]]
def kd423 : Fin 3 → Fin 4 → ℕ := ![![3,1,1,1],![1,1,1,1],![3,3,1,1]]
def ka423 : Fin 3 → Fin 4 → ℤ := ![![2,0,1,1],![0,0,0,1],![3,1,1,1]]
def ku423 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![3,0,-2],![1,0,0],![0,1,-1],![0,0,0]],![![1,0,0],![0,1,0],![0,0,1],![0,0,0]],![![4,-3,-1],![4,-1,-1],![1,-1,0],![0,0,0]]]
def out423 : List (List U) := output (66 : U) children423
theorem cover423 (w : X → ℝ) (hw : w ∈ space vertices basis423) (hv : good w) : Located chart out423 w := by
  apply W160IntegerNode.internal vertices rows basis423 (66 : U) fs423 ix423 cb423 children423 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd423 du423 (by decide +kernel) kd423 ka423 ku423 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover197
  · exact cover237
  · exact cover242

def basis424 : Fin 4 → U := ![64,66,68,73]
def out424 : List (List U) := [List.ofFn basis424]
theorem cover424 (w : X → ℝ) (hw : w ∈ space vertices basis424) (hv : good w) : Located chart out424 w :=
  terminal vertices rows basis424 (![10,13,4,2] : Fin 4 → H) (by decide +kernel) w hw hv

def basis425 : Fin 4 → U := ![1,58,67,69]
def fs425 : Fin 6 → H := ![19,22,15,6,17,23]
def ix425 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb425 : Fin 2 → Fin 3 → U := ![basis240,basis245]
def children425 : Fin 2 → List (List U) := ![out240,out245]
def dd425 : H → ℕ := ![10,1,10,10,10,5,1,10,5,10,1,1,1,1,1,1,1,1,1,1,2,1,1,1]
def du425 : H → Fin 6 → ℕ := ![![2,0,1,0,1,0],![0,0,0,0,0,0],![1,1,0,0,0,0],![0,0,1,0,1,2],![0,0,1,0,1,2],![1,0,0,0,0,1],![0,0,0,1,0,0],![1,1,0,0,0,0],![1,0,1,0,0,1],![0,0,1,0,1,0],![0,0,0,5,0,0],![0,0,0,5,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,0],![1,0,0,0,0,0],![3,1,0,0,0,0],![0,0,1,0,0,1],![0,1,0,0,0,0],![0,0,0,0,0,1]]
def kd425 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,3],![1,2,1,1]]
def ka425 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,1],![1,1,0,0]]
def ku425 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![-2,2,2]],![![0,0,0],![2,-3,2],![1,0,0],![0,1,0]]]
def out425 : List (List U) := output (1 : U) children425
theorem cover425 (w : X → ℝ) (hw : w ∈ space vertices basis425) (hv : good w) : Located chart out425 w := by
  apply W160IntegerNode.internal vertices rows basis425 (1 : U) fs425 ix425 cb425 children425 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd425 du425 (by decide +kernel) kd425 ka425 ku425 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover240
  · exact cover245

def basis426 : Fin 4 → U := ![7,53,71,73]
def out426 : List (List U) := [List.ofFn basis426]
theorem cover426 (w : X → ℝ) (hw : w ∈ space vertices basis426) (hv : good w) : Located chart out426 w :=
  terminal vertices rows basis426 (![12,10,15,22] : Fin 4 → H) (by decide +kernel) w hw hv

def basis427 : Fin 4 → U := ![56,66,71,73]
def out427 : List (List U) := [List.ofFn basis427]
theorem cover427 (w : X → ℝ) (hw : w ∈ space vertices basis427) (hv : good w) : Located chart out427 w :=
  terminal vertices rows basis427 (![23,16,15,22] : Fin 4 → H) (by decide +kernel) w hw hv

def basis428 : Fin 4 → U := ![44,45,56,67]
def fs428 : Fin 7 → H := ![20,19,22,15,6,4,23]
def ix428 : Fin 7 → Fin 2 := ![0,0,0,0,0,1,0]
def cb428 : Fin 2 → Fin 3 → U := ![basis237,basis247]
def children428 : Fin 2 → List (List U) := ![out237,out247]
def dd428 : H → ℕ := ![10,1,10,5,1,10,1,10,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du428 : H → Fin 7 → ℕ := ![![1,0,0,2,0,0,1],![0,0,0,0,0,0,0],![1,0,0,0,0,0,1],![0,0,0,1,0,0,2],![0,0,0,0,0,1,0],![1,0,0,0,0,0,1],![0,0,0,0,1,0,0],![1,0,0,0,0,0,1],![1,0,0,2,0,0,1],![0,0,0,1,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,5,0,0],![0,0,0,0,0,0,0],![0,0,0,0,5,0,0],![0,0,0,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,5,0],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0],![1,0,0,0,0,0,0],![0,0,0,1,0,0,1],![0,0,1,0,0,0,0],![0,0,0,0,0,0,1]]
def kd428 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![3,3,1,1]]
def ka428 : Fin 2 → Fin 4 → ℤ := ![![0,0,0,1],![1,3,0,1]]
def ku428 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]],![![4,-2,0],![4,-6,2],![1,0,0],![0,0,0]]]
def out428 : List (List U) := output (67 : U) children428
theorem cover428 (w : X → ℝ) (hw : w ∈ space vertices basis428) (hv : good w) : Located chart out428 w := by
  apply W160IntegerNode.internal vertices rows basis428 (67 : U) fs428 ix428 cb428 children428 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd428 du428 (by decide +kernel) kd428 ka428 ku428 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover237
  · exact cover247

def basis429 : Fin 4 → U := ![3,5,7,42]
def fs429 : Fin 7 → H := ![0,19,22,15,13,4,12]
def ix429 : Fin 7 → Fin 3 := ![0,0,0,0,0,1,2]
def cb429 : Fin 3 → Fin 3 → U := ![basis210,basis246,basis248]
def children429 : Fin 3 → List (List U) := ![out210,out246,out248]
def dd429 : H → ℕ := ![1,1,15,10,1,10,10,15,1,10,1,2,1,1,1,1,1,1,1,1,1,1,1,1]
def du429 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,0,0,0,0,0,0],![5,0,2,0,1,0,1],![0,0,0,1,1,0,0],![0,0,0,0,0,1,0],![5,0,1,0,0,5,0],![0,0,0,1,1,0,0],![5,0,2,0,1,0,1],![1,0,0,0,0,1,0],![0,0,0,1,1,0,0],![0,0,0,0,0,5,0],![0,0,0,1,1,0,0],![0,0,0,0,0,0,1],![0,0,0,0,1,0,0],![0,0,0,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0],![5,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0]]
def kd429 : Fin 3 → Fin 4 → ℕ := ![![1,1,1,1],![1,1,1,3],![1,1,1,3]]
def ka429 : Fin 3 → Fin 4 → ℤ := ![![0,1,0,0],![1,1,0,3],![1,1,1,2]]
def ku429 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,0,0],![0,1,0],![0,0,1]],![![0,1,-1],![0,0,0],![1,0,0],![-1,4,-3]],![![0,1,-1],![0,0,0],![-3,4,-1],![3,0,-2]]]
def out429 : List (List U) := output (5 : U) children429
theorem cover429 (w : X → ℝ) (hw : w ∈ space vertices basis429) (hv : good w) : Located chart out429 w := by
  apply W160IntegerNode.internal vertices rows basis429 (5 : U) fs429 ix429 cb429 children429 1 (![0,1,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd429 du429 (by decide +kernel) kd429 ka429 ku429 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover210
  · exact cover246
  · exact cover248

def basis430 : Fin 4 → U := ![40,53,69,73]
def fs430 : Fin 5 → H := ![22,15,13,4,14]
def ix430 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb430 : Fin 1 → Fin 3 → U := ![basis211]
def children430 : Fin 1 → List (List U) := ![out211]
def dd430 : H → ℕ := ![10,1,10,10,1,5,10,10,5,10,1,2,1,1,1,1,1,1,1,1,2,1,1,1]
def du430 : H → Fin 5 → ℕ := ![![2,3,1,0,1],![0,0,0,0,0],![2,1,1,0,1],![0,1,1,0,1],![0,0,0,1,0],![1,1,0,0,2],![0,1,1,0,1],![2,1,1,0,1],![1,2,0,0,2],![0,1,1,0,1],![0,0,0,5,1],![0,1,1,0,3],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,0,1],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![1,1,1,0,0],![4,3,1,0,3],![0,1,0,0,0],![1,0,0,0,0],![0,0,0,0,0]]
def kd430 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka430 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku430 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out430 : List (List U) := output (73 : U) children430
theorem cover430 (w : X → ℝ) (hw : w ∈ space vertices basis430) (hv : good w) : Located chart out430 w := by
  apply W160IntegerNode.internal vertices rows basis430 (73 : U) fs430 ix430 cb430 children430 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd430 du430 (by decide +kernel) kd430 ka430 ku430 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover211

def basis431 : Fin 4 → U := ![1,56,69,73]
def fs431 : Fin 5 → H := ![22,15,13,4,23]
def ix431 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb431 : Fin 1 → Fin 3 → U := ![basis212]
def children431 : Fin 1 → List (List U) := ![out212]
def dd431 : H → ℕ := ![10,1,10,10,1,5,10,10,5,10,1,2,1,1,1,1,1,1,1,1,2,1,1,1]
def du431 : H → Fin 5 → ℕ := ![![2,3,1,0,0],![0,0,0,0,0],![2,1,1,0,0],![0,1,1,0,2],![0,0,0,1,0],![1,1,0,0,1],![0,1,1,0,2],![2,1,1,0,0],![1,2,0,0,1],![0,1,1,0,0],![0,0,0,5,0],![0,1,1,0,2],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![1,1,1,0,0],![4,3,1,0,0],![0,1,0,0,1],![1,0,0,0,0],![0,0,0,0,1]]
def kd431 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka431 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku431 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out431 : List (List U) := output (73 : U) children431
theorem cover431 (w : X → ℝ) (hw : w ∈ space vertices basis431) (hv : good w) : Located chart out431 w := by
  apply W160IntegerNode.internal vertices rows basis431 (73 : U) fs431 ix431 cb431 children431 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd431 du431 (by decide +kernel) kd431 ka431 ku431 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover212

def basis432 : Fin 4 → U := ![5,9,72,73]
def out432 : List (List U) := [List.ofFn basis432]
theorem cover432 (w : X → ℝ) (hw : w ∈ space vertices basis432) (hv : good w) : Located chart out432 w :=
  terminal vertices rows basis432 (![10,3,15,19] : Fin 4 → H) (by decide +kernel) w hw hv

end W160ConcreteFan
