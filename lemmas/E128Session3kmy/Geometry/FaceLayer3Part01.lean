import FaceLayer2
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def basis352 : Fin 4 → U := ![40,43,50,53]
def fs352 : Fin 8 → H := ![19,16,13,17,20,10,2,4]
def ix352 : Fin 8 → Fin 4 := ![0,0,0,0,0,1,2,3]
def cb352 : Fin 4 → Fin 3 → U := ![basis186,basis187,basis188,basis189]
def children352 : Fin 4 → List (List U) := ![out186,out187,out188,out189]
def dd352 : H → ℕ := ![5,1,1,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du352 : H → Fin 8 → ℕ := ![![1,0,0,0,0,0,0,5],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0],![0,0,1,0,0,0,0,5],![0,0,0,0,0,0,0,1],![0,0,0,0,1,0,0,5],![1,0,0,0,0,0,0,5],![1,0,0,0,0,0,0,5],![0,0,0,0,1,0,0,5],![0,0,1,0,0,0,0,5],![0,0,0,0,0,1,0,0],![1,0,0,0,0,0,5,10],![0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,5,5],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0]]
def kd352 : Fin 4 → Fin 4 → ℕ := ![![1,1,2,2],![1,1,2,2],![1,1,1,2],![1,1,2,1]]
def ka352 : Fin 4 → Fin 4 → ℤ := ![![1,0,1,2],![1,0,2,1],![1,1,0,3],![1,1,3,0]]
def ku352 : Fin 4 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![-1,2,0],![1,-2,1]],![![0,0,0],![1,0,0],![1,-2,1],![-1,2,0]],![![0,0,0],![-2,2,0],![1,0,0],![-4,2,1]],![![0,0,0],![-2,2,0],![-4,2,1],![1,0,0]]]
def out352 : List (List U) := output (40 : U) children352
theorem cover352 (w : X → ℝ) (hw : w ∈ space vertices basis352) (hv : good w) : Located chart out352 w := by
  apply W160IntegerNode.internal vertices rows basis352 (40 : U) fs352 ix352 cb352 children352 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd352 du352 (by decide +kernel) kd352 ka352 ku352 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover186
  · exact cover187
  · exact cover188
  · exact cover189

def basis353 : Fin 4 → U := ![3,5,9,42]
def fs353 : Fin 6 → H := ![0,17,20,6,22,13]
def ix353 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb353 : Fin 2 → Fin 3 → U := ![basis190,basis192]
def children353 : Fin 2 → List (List U) := ![out190,out192]
def dd353 : H → ℕ := ![1,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du353 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,0,0,0,0],![0,0,1,0,0,1],![5,0,0,0,0,1],![5,0,1,5,0,1],![0,0,1,5,0,0],![0,0,0,1,0,0],![0,0,1,0,0,1],![5,0,1,10,0,0],![5,0,0,0,0,1],![0,0,1,10,0,0],![0,0,0,5,0,0],![0,0,1,5,0,1],![0,0,0,0,0,1],![0,0,0,0,0,0],![5,0,0,5,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![5,0,0,5,0,0],![0,0,0,0,1,0],![0,0,0,0,0,0]]
def kd353 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,3],![1,1,1,1]]
def ka353 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,2],![1,0,2,0]]
def ku353 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![1,-1,1]],![![0,0,0],![1,0,0],![1,-3,1],![0,1,0]]]
def out353 : List (List U) := output (3 : U) children353
theorem cover353 (w : X → ℝ) (hw : w ∈ space vertices basis353) (hv : good w) : Located chart out353 w := by
  apply W160IntegerNode.internal vertices rows basis353 (3 : U) fs353 ix353 cb353 children353 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd353 du353 (by decide +kernel) kd353 ka353 ku353 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover190
  · exact cover192

def basis354 : Fin 4 → U := ![3,6,9,47]
def fs354 : Fin 5 → H := ![0,21,18,22,10]
def ix354 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb354 : Fin 1 → Fin 3 → U := ![basis193]
def children354 : Fin 1 → List (List U) := ![out193]
def dd354 : H → ℕ := ![1,1,10,10,5,10,10,10,5,10,1,2,1,2,1,2,1,1,1,1,1,1,1,1]
def du354 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,0,0,0,0],![0,0,3,2,1],![10,0,1,2,1],![5,0,0,1,1],![0,0,1,0,1],![0,0,1,0,1],![0,0,1,2,1],![5,0,0,0,1],![10,0,3,2,1],![0,0,0,0,1],![0,0,1,0,1],![0,0,1,1,1],![0,0,3,2,1],![0,0,0,0,0],![10,0,1,0,1],![0,0,0,0,0],![5,0,0,1,0],![0,0,1,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,1,0,0,0],![0,0,0,1,0],![0,0,0,0,0]]
def kd354 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka354 : Fin 1 → Fin 4 → ℤ := ![![0,0,1,0]]
def ku354 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,0],![0,0,1]]]
def out354 : List (List U) := output (9 : U) children354
theorem cover354 (w : X → ℝ) (hw : w ∈ space vertices basis354) (hv : good w) : Located chart out354 w := by
  apply W160IntegerNode.internal vertices rows basis354 (9 : U) fs354 ix354 cb354 children354 1 (![0,0,1,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd354 du354 (by decide +kernel) kd354 ka354 ku354 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover193

def basis355 : Fin 4 → U := ![3,6,11,47]
def fs355 : Fin 6 → H := ![0,21,18,11,1,10]
def ix355 : Fin 6 → Fin 2 := ![0,0,0,0,1,0]
def cb355 : Fin 2 → Fin 3 → U := ![basis191,basis193]
def children355 : Fin 2 → List (List U) := ![out191,out193]
def dd355 : H → ℕ := ![1,1,15,15,5,15,15,15,5,15,1,1,1,1,1,2,1,1,1,1,1,1,1,1]
def du355 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,0,0,1,0],![0,0,4,1,0,1],![15,0,1,1,0,1],![5,0,0,0,5,1],![0,0,1,1,0,1],![0,0,1,1,0,1],![0,0,1,1,0,1],![5,0,0,0,5,1],![15,0,4,1,0,1],![0,0,0,0,0,1],![0,0,0,1,0,0],![0,0,1,0,0,1],![0,0,1,1,0,0],![0,0,0,0,0,0],![10,0,1,0,5,1],![0,0,0,0,0,0],![5,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0]]
def kd355 : Fin 2 → Fin 4 → ℕ := ![![1,2,1,3],![1,1,1,1]]
def ka355 : Fin 2 → Fin 4 → ℤ := ![![0,1,0,2],![0,0,1,0]]
def ku355 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![2,-1,0],![0,1,0],![2,-2,1]],![![1,0,0],![0,1,0],![2,-2,0],![0,0,1]]]
def out355 : List (List U) := output (15 : U) children355
theorem cover355 (w : X → ℝ) (hw : w ∈ space vertices basis355) (hv : good w) : Located chart out355 w := by
  apply W160IntegerNode.internal vertices rows basis355 (15 : U) fs355 ix355 cb355 children355 1 (![-2,2,1,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd355 du355 (by decide +kernel) kd355 ka355 ku355 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover191
  · exact cover193

def basis356 : Fin 4 → U := ![9,24,25,63]
def fs356 : Fin 5 → H := ![0,17,20,22,18]
def ix356 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb356 : Fin 1 → Fin 3 → U := ![basis195]
def children356 : Fin 1 → List (List U) := ![out195]
def dd356 : H → ℕ := ![1,5,5,5,5,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du356 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,0,1,0,1],![0,0,1,1,2],![5,0,0,1,1],![5,0,0,1,1],![0,0,0,0,0],![0,0,1,0,1],![0,0,1,1,1],![5,0,1,0,1],![5,0,0,1,2],![0,0,0,0,0],![0,0,0,0,0],![0,0,1,1,2],![0,0,1,1,2],![0,0,0,0,0],![5,0,0,0,1],![0,0,0,0,0],![0,1,0,0,0],![0,0,0,0,1],![0,0,2,0,1],![0,0,1,0,0],![5,0,1,0,1],![0,0,0,1,0],![0,0,0,0,0]]
def kd356 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka356 : Fin 1 → Fin 4 → ℤ := ![![0,1,0,0]]
def ku356 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,0,0],![0,1,0],![0,0,1]]]
def out356 : List (List U) := output (24 : U) children356
theorem cover356 (w : X → ℝ) (hw : w ∈ space vertices basis356) (hv : good w) : Located chart out356 w := by
  apply W160IntegerNode.internal vertices rows basis356 (24 : U) fs356 ix356 cb356 children356 1 (![0,1,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd356 du356 (by decide +kernel) kd356 ka356 ku356 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover195

def basis357 : Fin 4 → U := ![9,43,57,68]
def out357 : List (List U) := [List.ofFn basis357]
theorem cover357 (w : X → ℝ) (hw : w ∈ space vertices basis357) (hv : good w) : Located chart out357 w :=
  terminal vertices rows basis357 (![12,6,20,16] : Fin 4 → H) (by decide +kernel) w hw hv

def basis358 : Fin 4 → U := ![8,45,58,68]
def fs358 : Fin 5 → H := ![16,20,18,21,6]
def ix358 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb358 : Fin 1 → Fin 3 → U := ![basis177]
def children358 : Fin 1 → List (List U) := ![out177]
def dd358 : H → ℕ := ![10,1,5,10,10,5,1,10,10,10,1,1,1,1,1,1,1,2,1,1,1,1,1,2]
def du358 : H → Fin 5 → ℕ := ![![2,1,0,1,0],![0,0,0,0,0],![0,1,0,0,5],![2,1,0,3,10],![2,1,0,3,0],![0,1,0,0,5],![0,0,0,0,1],![2,1,0,1,0],![0,1,0,1,0],![2,1,0,1,10],![0,0,0,0,0],![0,0,0,0,5],![0,0,0,0,0],![0,0,0,0,5],![0,0,0,0,0],![0,0,0,0,0],![1,0,0,0,0],![4,1,0,3,0],![0,0,1,0,0],![0,0,0,0,0],![0,1,0,0,0],![0,0,0,1,0],![1,1,0,1,0],![0,1,0,1,10]]
def kd358 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka358 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku358 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out358 : List (List U) := output (68 : U) children358
theorem cover358 (w : X → ℝ) (hw : w ∈ space vertices basis358) (hv : good w) : Located chart out358 w := by
  apply W160IntegerNode.internal vertices rows basis358 (68 : U) fs358 ix358 cb358 children358 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd358 du358 (by decide +kernel) kd358 ka358 ku358 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover177

def basis359 : Fin 4 → U := ![50,51,64,68]
def out359 : List (List U) := [List.ofFn basis359]
theorem cover359 (w : X → ℝ) (hw : w ∈ space vertices basis359) (hv : good w) : Located chart out359 w :=
  terminal vertices rows basis359 (![14,18,19,22] : Fin 4 → H) (by decide +kernel) w hw hv

def basis360 : Fin 4 → U := ![51,64,65,68]
def out360 : List (List U) := [List.ofFn basis360]
theorem cover360 (w : X → ℝ) (hw : w ∈ space vertices basis360) (hv : good w) : Located chart out360 w :=
  terminal vertices rows basis360 (![23,19,15,22] : Fin 4 → H) (by decide +kernel) w hw hv

def basis361 : Fin 4 → U := ![50,52,64,68]
def fs361 : Fin 5 → H := ![22,19,13,20,14]
def ix361 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb361 : Fin 1 → Fin 3 → U := ![basis188]
def children361 : Fin 1 → List (List U) := ![out188]
def dd361 : H → ℕ := ![5,1,1,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du361 : H → Fin 5 → ℕ := ![![1,1,0,0,1],![0,0,0,0,0],![0,0,0,0,0],![1,0,1,0,1],![1,0,0,0,1],![0,0,0,1,1],![0,1,0,0,1],![1,1,0,0,1],![0,0,0,1,1],![1,0,1,0,1],![0,0,0,1,1],![0,1,0,0,2],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,0,1],![0,0,0,0,0],![1,1,0,0,1],![2,0,1,0,1],![0,0,0,0,0],![0,1,0,0,0],![0,0,0,1,0],![0,0,0,0,0],![1,0,0,0,0],![0,0,0,0,0]]
def kd361 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka361 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku361 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out361 : List (List U) := output (68 : U) children361
theorem cover361 (w : X → ℝ) (hw : w ∈ space vertices basis361) (hv : good w) : Located chart out361 w := by
  apply W160IntegerNode.internal vertices rows basis361 (68 : U) fs361 ix361 cb361 children361 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd361 du361 (by decide +kernel) kd361 ka361 ku361 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover188

def basis362 : Fin 4 → U := ![9,11,12,67]
def fs362 : Fin 5 → H := ![0,16,15,1,13]
def ix362 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb362 : Fin 1 → Fin 3 → U := ![basis201]
def children362 : Fin 1 → List (List U) := ![out201]
def dd362 : H → ℕ := ![1,1,5,5,5,1,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du362 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,0,0,1,0],![0,0,0,5,1],![5,0,0,5,1],![5,0,0,20,1],![0,0,0,1,0],![0,0,0,1,0],![0,1,0,5,1],![0,0,1,10,0],![5,0,0,5,1],![0,0,0,15,0],![0,0,0,0,0],![0,0,0,15,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,1,0,0],![0,1,0,0,0],![5,1,0,0,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,1,5,0],![0,1,0,0,1],![0,0,0,0,0]]
def kd362 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka362 : Fin 1 → Fin 4 → ℤ := ![![1,0,0,0]]
def ku362 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]]]
def out362 : List (List U) := output (9 : U) children362
theorem cover362 (w : X → ℝ) (hw : w ∈ space vertices basis362) (hv : good w) : Located chart out362 w := by
  apply W160IntegerNode.internal vertices rows basis362 (9 : U) fs362 ix362 cb362 children362 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd362 du362 (by decide +kernel) kd362 ka362 ku362 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover201

def basis363 : Fin 4 → U := ![11,12,13,38]
def fs363 : Fin 5 → H := ![0,16,15,23,10]
def ix363 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb363 : Fin 2 → Fin 3 → U := ![basis196,basis202]
def children363 : Fin 2 → List (List U) := ![out196,out202]
def dd363 : H → ℕ := ![1,15,15,15,15,15,15,15,15,15,1,1,1,1,1,1,1,1,1,1,1,3,1,1]
def du363 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,0,0,1,1],![0,0,0,1,1],![15,0,0,4,1],![15,0,0,4,4],![0,0,0,1,1],![0,0,0,1,1],![0,3,0,1,1],![0,0,3,2,2],![15,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,1,0,0],![0,1,0,0,0],![5,1,0,1,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,3,4,1],![0,1,0,1,0],![0,0,0,1,0]]
def kd363 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,3,9,1]]
def ka363 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,0],![1,3,3,0]]
def ku363 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]],![![0,0,0],![0,-2,2],![8,-2,0],![1,0,0]]]
def out363 : List (List U) := output (11 : U) children363
theorem cover363 (w : X → ℝ) (hw : w ∈ space vertices basis363) (hv : good w) : Located chart out363 w := by
  apply W160IntegerNode.internal vertices rows basis363 (11 : U) fs363 ix363 cb363 children363 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd363 du363 (by decide +kernel) kd363 ka363 ku363 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover196
  · exact cover202

def basis364 : Fin 4 → U := ![38,58,67,68]
def out364 : List (List U) := [List.ofFn basis364]
theorem cover364 (w : X → ℝ) (hw : w ∈ space vertices basis364) (hv : good w) : Located chart out364 w :=
  terminal vertices rows basis364 (![1,20,15,16] : Fin 4 → H) (by decide +kernel) w hw hv

def basis365 : Fin 4 → U := ![8,43,51,65]
def fs365 : Fin 5 → H := ![15,2,10,14,23]
def ix365 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb365 : Fin 2 → Fin 3 → U := ![basis185,basis205]
def children365 : Fin 2 → List (List U) := ![out185,out205]
def dd365 : H → ℕ := ![10,1,1,5,10,10,10,10,10,5,1,2,1,1,1,1,1,2,1,1,1,1,1,1]
def du365 : H → Fin 5 → ℕ := ![![3,0,1,1,0],![0,0,0,0,0],![0,1,0,0,0],![1,0,0,2,1],![1,0,1,1,0],![1,0,1,1,2],![1,0,1,1,2],![1,0,1,1,0],![1,0,1,1,0],![2,0,0,2,1],![0,0,1,0,0],![1,0,1,3,2],![0,0,0,0,0],![0,5,0,1,0],![0,0,0,1,0],![1,0,0,0,0],![1,0,1,0,0],![3,0,1,3,0],![1,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,1]]
def kd365 : Fin 2 → Fin 4 → ℕ := ![![1,3,1,1],![1,1,2,1]]
def ka365 : Fin 2 → Fin 4 → ℤ := ![![1,1,0,0],![1,0,1,0]]
def ku365 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![-2,4,0],![1,0,0],![0,0,1]],![![0,0,0],![1,0,0],![-3,4,0],![0,0,1]]]
def out365 : List (List U) := output (8 : U) children365
theorem cover365 (w : X → ℝ) (hw : w ∈ space vertices basis365) (hv : good w) : Located chart out365 w := by
  apply W160IntegerNode.internal vertices rows basis365 (8 : U) fs365 ix365 cb365 children365 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd365 du365 (by decide +kernel) kd365 ka365 ku365 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover185
  · exact cover205

def basis366 : Fin 4 → U := ![43,52,65,68]
def fs366 : Fin 5 → H := ![15,2,22,10,14]
def ix366 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb366 : Fin 1 → Fin 3 → U := ![basis205]
def children366 : Fin 1 → List (List U) := ![out205]
def dd366 : H → ℕ := ![10,1,1,5,10,10,10,10,10,5,1,2,1,1,1,1,1,2,1,1,1,1,1,1]
def du366 : H → Fin 5 → ℕ := ![![3,0,2,1,1],![0,0,0,0,0],![0,1,0,0,0],![1,0,1,0,2],![1,0,2,1,1],![1,0,0,1,1],![1,0,0,1,1],![1,0,2,1,1],![1,0,0,1,1],![2,0,1,0,2],![0,0,0,1,0],![1,0,0,1,3],![0,0,0,0,0],![0,5,0,0,1],![0,0,0,0,1],![1,0,0,0,0],![1,0,1,1,0],![3,0,4,1,3],![1,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,0,0]]
def kd366 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka366 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku366 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out366 : List (List U) := output (68 : U) children366
theorem cover366 (w : X → ℝ) (hw : w ∈ space vertices basis366) (hv : good w) : Located chart out366 w := by
  apply W160IntegerNode.internal vertices rows basis366 (68 : U) fs366 ix366 cb366 children366 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd366 du366 (by decide +kernel) kd366 ka366 ku366 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover205

def basis367 : Fin 4 → U := ![43,66,68,70]
def out367 : List (List U) := [List.ofFn basis367]
theorem cover367 (w : X → ℝ) (hw : w ∈ space vertices basis367) (hv : good w) : Located chart out367 w :=
  terminal vertices rows basis367 (![14,19,22,15] : Fin 4 → H) (by decide +kernel) w hw hv

def basis368 : Fin 4 → U := ![7,9,47,66]
def fs368 : Fin 5 → H := ![16,5,22,19,12]
def ix368 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb368 : Fin 2 → Fin 3 → U := ![basis206,basis207]
def children368 : Fin 2 → List (List U) := ![out206,out207]
def dd368 : H → ℕ := ![5,1,5,5,5,1,5,10,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du368 : H → Fin 5 → ℕ := ![![1,5,0,0,0],![0,0,0,0,0],![0,5,0,0,1],![1,0,0,0,1],![0,5,1,0,0],![0,1,0,0,0],![0,5,0,1,0],![1,0,1,1,1],![0,1,0,0,0],![1,10,0,0,1],![0,0,0,0,0],![0,5,0,1,0],![0,0,0,0,1],![0,5,0,1,1],![0,0,0,0,0],![0,10,0,0,0],![1,0,0,0,0],![1,5,1,0,0],![0,10,0,0,0],![0,0,0,1,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,0,0]]
def kd368 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,1,3,1]]
def ka368 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,1],![1,1,2,0]]
def ku368 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![-1,0,1]],![![0,0,0],![-1,1,0],![-2,0,3],![1,0,0]]]
def out368 : List (List U) := output (7 : U) children368
theorem cover368 (w : X → ℝ) (hw : w ∈ space vertices basis368) (hv : good w) : Located chart out368 w := by
  apply W160IntegerNode.internal vertices rows basis368 (7 : U) fs368 ix368 cb368 children368 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd368 du368 (by decide +kernel) kd368 ka368 ku368 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover206
  · exact cover207

def basis369 : Fin 4 → U := ![65,66,68,70]
def out369 : List (List U) := [List.ofFn basis369]
theorem cover369 (w : X → ℝ) (hw : w ∈ space vertices basis369) (hv : good w) : Located chart out369 w :=
  terminal vertices rows basis369 (![10,19,22,2] : Fin 4 → H) (by decide +kernel) w hw hv

def basis370 : Fin 4 → U := ![53,55,64,71]
def fs370 : Fin 5 → H := ![15,16,17,10,14]
def ix370 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb370 : Fin 1 → Fin 3 → U := ![basis189]
def children370 : Fin 1 → List (List U) := ![out189]
def dd370 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du370 : H → Fin 5 → ℕ := ![![2,1,0,0,1],![0,0,0,0,0],![1,0,0,0,1],![1,0,1,0,1],![0,0,0,0,0],![1,0,0,1,1],![1,1,0,0,1],![1,1,0,0,1],![2,0,0,1,1],![1,0,1,0,1],![0,0,0,1,0],![1,1,0,0,2],![0,0,0,0,0],![1,0,1,0,1],![0,0,0,0,1],![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![2,1,0,0,1],![2,0,0,1,1],![1,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0]]
def kd370 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka370 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku370 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out370 : List (List U) := output (71 : U) children370
theorem cover370 (w : X → ℝ) (hw : w ∈ space vertices basis370) (hv : good w) : Located chart out370 w := by
  apply W160IntegerNode.internal vertices rows basis370 (71 : U) fs370 ix370 cb370 children370 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd370 du370 (by decide +kernel) kd370 ka370 ku370 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover189

def basis371 : Fin 4 → U := ![2,3,7,40]
def fs371 : Fin 7 → H := ![0,19,15,13,4,14,12]
def ix371 : Fin 7 → Fin 3 := ![0,0,0,1,0,0,2]
def cb371 : Fin 3 → Fin 3 → U := ![basis156,basis203,basis211]
def children371 : Fin 3 → List (List U) := ![out156,out203,out211]
def dd371 : H → ℕ := ![1,1,15,15,1,10,15,15,5,15,1,3,1,1,1,1,1,1,1,1,1,1,1,1]
def du371 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,0,0,0,0,0,0],![5,0,0,1,0,1,1],![5,0,0,1,0,1,1],![0,0,0,0,1,0,0],![5,0,0,0,5,3,0],![5,0,0,1,0,1,1],![5,0,0,1,0,1,1],![5,0,0,0,5,1,0],![5,0,0,1,0,1,1],![0,0,0,0,5,1,0],![5,0,0,1,0,4,1],![0,0,0,0,0,0,1],![0,0,0,1,0,0,0],![0,0,0,0,0,1,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0],![5,0,0,0,0,1,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
def kd371 : Fin 3 → Fin 4 → ℕ := ![![1,1,1,1],![8,8,1,1],![2,4,1,1]]
def ka371 : Fin 3 → Fin 4 → ℤ := ![![0,0,1,0],![2,2,1,0],![1,4,1,0]]
def ku371 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,0],![0,0,1]],![![6,3,-3],![0,9,-3],![0,0,0],![1,0,0]],![![3,-2,0],![9,-12,3],![0,0,0],![1,0,0]]]
def out371 : List (List U) := output (7 : U) children371
theorem cover371 (w : X → ℝ) (hw : w ∈ space vertices basis371) (hv : good w) : Located chart out371 w := by
  apply W160IntegerNode.internal vertices rows basis371 (7 : U) fs371 ix371 cb371 children371 1 (![0,0,1,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd371 du371 (by decide +kernel) kd371 ka371 ku371 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover156
  · exact cover203
  · exact cover211

def basis372 : Fin 4 → U := ![1,40,53,69]
def fs372 : Fin 5 → H := ![15,13,4,23,14]
def ix372 : Fin 5 → Fin 2 := ![0,0,0,1,0]
def cb372 : Fin 2 → Fin 3 → U := ![basis208,basis211]
def children372 : Fin 2 → List (List U) := ![out208,out211]
def dd372 : H → ℕ := ![10,1,10,10,1,5,10,10,5,10,1,2,1,1,1,1,1,1,1,1,2,1,1,1]
def du372 : H → Fin 5 → ℕ := ![![3,1,0,0,1],![0,0,0,0,0],![1,1,0,0,1],![1,1,0,2,1],![0,0,1,0,0],![1,0,0,1,2],![1,1,0,2,1],![1,1,0,0,1],![2,0,0,1,2],![1,1,0,0,1],![0,0,5,0,1],![1,1,0,2,3],![0,0,0,0,0],![0,1,0,0,0],![0,0,0,0,1],![1,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![1,1,0,0,0],![3,1,0,0,3],![1,0,0,1,0],![0,0,0,0,0],![0,0,0,1,0]]
def kd372 : Fin 2 → Fin 4 → ℕ := ![![1,3,1,3],![1,1,1,1]]
def ka372 : Fin 2 → Fin 4 → ℤ := ![![1,1,0,1],![1,0,0,0]]
def ku372 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![4,-2,0],![1,0,0],![0,-2,4]],![![0,0,0],![1,0,0],![0,1,0],![0,0,1]]]
def out372 : List (List U) := output (1 : U) children372
theorem cover372 (w : X → ℝ) (hw : w ∈ space vertices basis372) (hv : good w) : Located chart out372 w := by
  apply W160IntegerNode.internal vertices rows basis372 (1 : U) fs372 ix372 cb372 children372 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd372 du372 (by decide +kernel) kd372 ka372 ku372 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover208
  · exact cover211

def basis373 : Fin 4 → U := ![11,15,21,72]
def fs373 : Fin 5 → H := ![0,23,13,10,7]
def ix373 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb373 : Fin 1 → Fin 3 → U := ![basis138]
def children373 : Fin 1 → List (List U) := ![out138]
def dd373 : H → ℕ := ![1,5,5,5,5,5,5,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du373 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,1,0,0,5],![5,1,1,0,5],![0,1,0,0,5],![0,1,0,1,5],![5,1,0,0,5],![0,1,0,0,5],![0,0,0,0,1],![5,1,0,1,5],![5,1,1,0,5],![0,0,0,1,0],![0,0,0,0,0],![0,1,0,0,15],![0,0,1,0,0],![0,0,0,0,0],![5,1,0,0,10],![0,0,0,0,0],![0,0,0,0,0],![5,1,1,0,0],![0,0,0,0,0],![5,0,0,0,0],![0,1,0,1,0],![0,0,0,0,0],![0,1,0,0,0]]
def kd373 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka373 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku373 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out373 : List (List U) := output (72 : U) children373
theorem cover373 (w : X → ℝ) (hw : w ∈ space vertices basis373) (hv : good w) : Located chart out373 w := by
  apply W160IntegerNode.internal vertices rows basis373 (72 : U) fs373 ix373 cb373 children373 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd373 du373 (by decide +kernel) kd373 ka373 ku373 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover138

def basis374 : Fin 4 → U := ![15,17,26,39]
def fs374 : Fin 6 → H := ![0,15,22,7,21,12]
def ix374 : Fin 6 → Fin 2 := ![0,0,0,0,1,0]
def cb374 : Fin 2 → Fin 3 → U := ![basis215,basis216]
def children374 : Fin 2 → List (List U) := ![out215,out216]
def dd374 : H → ℕ := ![1,15,15,15,15,15,15,1,15,15,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du374 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,1,0,2,1],![15,0,4,0,2,4],![0,0,1,0,2,1],![0,0,1,0,2,1],![15,0,4,0,2,1],![0,0,1,0,2,1],![0,0,0,1,0,0],![15,0,1,0,2,1],![15,0,1,0,2,4],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![5,0,1,0,1,1],![0,0,0,0,0,0],![5,0,1,0,0,0],![0,0,0,0,1,0],![0,0,1,0,0,0],![0,0,1,0,1,0]]
def kd374 : Fin 2 → Fin 4 → ℕ := ![![1,3,1,4],![1,1,4,1]]
def ka374 : Fin 2 → Fin 4 → ℤ := ![![0,4,0,6],![0,0,4,0]]
def ku374 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![3,-4,0],![0,1,0],![3,-6,1]],![![1,0,0],![0,1,0],![3,-3,0],![0,0,1]]]
def out374 : List (List U) := output (27 : U) children374
theorem cover374 (w : X → ℝ) (hw : w ∈ space vertices basis374) (hv : good w) : Located chart out374 w := by
  apply W160IntegerNode.internal vertices rows basis374 (27 : U) fs374 ix374 cb374 children374 4 (![-3,3,4,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd374 du374 (by decide +kernel) kd374 ka374 ku374 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover215
  · exact cover216

def basis375 : Fin 4 → U := ![3,6,11,42]
def fs375 : Fin 6 → H := ![0,18,21,11,1,13]
def ix375 : Fin 6 → Fin 2 := ![0,0,0,0,1,0]
def cb375 : Fin 2 → Fin 3 → U := ![basis214,basis218]
def children375 : Fin 2 → List (List U) := ![out214,out218]
def dd375 : H → ℕ := ![1,1,5,15,15,15,15,15,15,5,1,1,1,1,1,2,1,1,1,1,1,1,1,1]
def du375 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,0,0,1,0],![5,0,0,0,5,1],![0,0,1,1,0,1],![0,0,4,1,0,1],![15,0,1,1,0,1],![0,0,1,1,0,1],![0,0,1,1,0,1],![15,0,4,1,0,1],![5,0,0,0,5,1],![0,0,1,1,0,0],![0,0,0,1,0,0],![0,0,1,0,0,1],![0,0,0,0,0,1],![0,0,0,0,0,0],![10,0,1,0,5,1],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![5,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0]]
def kd375 : Fin 2 → Fin 4 → ℕ := ![![2,1,1,3],![1,1,1,1]]
def ka375 : Fin 2 → Fin 4 → ℤ := ![![1,0,1,2],![0,0,1,0]]
def ku375 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![2,-1,0],![1,0,0],![0,0,0],![2,-2,1]],![![1,0,0],![0,1,0],![0,0,0],![0,0,1]]]
def out375 : List (List U) := output (11 : U) children375
theorem cover375 (w : X → ℝ) (hw : w ∈ space vertices basis375) (hv : good w) : Located chart out375 w := by
  apply W160IntegerNode.internal vertices rows basis375 (11 : U) fs375 ix375 cb375 children375 1 (![0,0,1,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd375 du375 (by decide +kernel) kd375 ka375 ku375 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover214
  · exact cover218

def basis376 : Fin 4 → U := ![2,3,6,40]
def fs376 : Fin 5 → H := ![0,18,21,14,13]
def ix376 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb376 : Fin 2 → Fin 3 → U := ![basis218,basis219]
def children376 : Fin 2 → List (List U) := ![out218,out219]
def dd376 : H → ℕ := ![1,1,5,10,10,10,10,10,10,5,2,2,1,1,1,1,1,1,1,1,1,1,1,1]
def du376 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,0,0,0,0],![5,0,0,0,1],![0,0,1,1,1],![0,0,3,1,1],![10,0,1,3,1],![0,0,1,1,1],![0,0,1,1,1],![10,0,3,3,1],![5,0,0,0,1],![0,0,3,3,1],![0,0,1,3,1],![0,0,1,0,1],![0,0,0,0,1],![0,0,0,1,0],![0,1,1,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,1,0,0,0],![0,0,0,0,0],![5,0,0,1,0],![0,0,1,0,0],![0,0,0,0,0],![0,0,0,0,0]]
def kd376 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,3],![1,4,2,1]]
def ka376 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,4],![1,4,4,0]]
def ku376 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![-4,0,3]],![![0,0,0],![-3,3,0],![-3,0,1],![1,0,0]]]
def out376 : List (List U) := output (2 : U) children376
theorem cover376 (w : X → ℝ) (hw : w ∈ space vertices basis376) (hv : good w) : Located chart out376 w := by
  apply W160IntegerNode.internal vertices rows basis376 (2 : U) fs376 ix376 cb376 children376 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd376 du376 (by decide +kernel) kd376 ka376 ku376 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover218
  · exact cover219

def basis377 : Fin 4 → U := ![5,6,9,47]
def fs377 : Fin 6 → H := ![0,20,17,6,22,10]
def ix377 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb377 : Fin 2 → Fin 3 → U := ![basis213,basis221]
def children377 : Fin 2 → List (List U) := ![out213,out221]
def dd377 : H → ℕ := ![1,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du377 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,0,0,0,0],![5,0,1,5,0,1],![0,0,1,5,0,0],![0,0,1,0,0,1],![5,0,0,0,0,1],![0,0,0,1,0,0],![0,0,1,0,0,1],![5,0,0,0,0,1],![5,0,1,10,0,0],![0,0,0,0,0,1],![0,0,0,5,0,0],![0,0,1,5,0,1],![0,0,1,10,0,0],![0,0,0,0,0,0],![5,0,0,5,0,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![5,0,0,5,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,0]]
def kd377 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,3],![1,1,1,1]]
def ka377 : Fin 2 → Fin 4 → ℤ := ![![0,1,0,2],![2,1,0,0]]
def ku377 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,0,0],![0,1,0],![-1,1,1]],![![1,-3,1],![0,0,0],![1,0,0],![0,1,0]]]
def out377 : List (List U) := output (6 : U) children377
theorem cover377 (w : X → ℝ) (hw : w ∈ space vertices basis377) (hv : good w) : Located chart out377 w := by
  apply W160IntegerNode.internal vertices rows basis377 (6 : U) fs377 ix377 cb377 children377 1 (![0,1,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd377 du377 (by decide +kernel) kd377 ka377 ku377 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover213
  · exact cover221

def basis378 : Fin 4 → U := ![6,15,47,72]
def out378 : List (List U) := [List.ofFn basis378]
theorem cover378 (w : X → ℝ) (hw : w ∈ space vertices basis378) (hv : good w) : Located chart out378 w :=
  terminal vertices rows basis378 (![10,1,17,20] : Fin 4 → H) (by decide +kernel) w hw hv

def basis379 : Fin 4 → U := ![5,9,54,72]
def fs379 : Fin 5 → H := ![15,11,13,10,12]
def ix379 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb379 : Fin 1 → Fin 3 → U := ![basis171]
def children379 : Fin 1 → List (List U) := ![out171]
def dd379 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du379 : H → Fin 5 → ℕ := ![![1,1,0,0,0],![0,0,0,0,0],![1,1,0,0,1],![0,1,1,0,0],![0,1,0,0,1],![1,1,0,1,0],![0,0,0,0,0],![0,1,0,0,1],![1,1,0,1,0],![1,1,1,0,0],![0,0,0,1,0],![0,1,0,0,0],![0,0,0,0,1],![0,0,1,0,0],![0,1,0,0,0],![1,0,0,0,0],![0,0,0,0,0],![0,1,1,0,0],![1,0,0,0,0],![0,0,0,0,0],![1,1,0,1,0],![0,0,0,0,0],![0,1,0,0,1],![0,0,0,0,0]]
def kd379 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka379 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku379 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out379 : List (List U) := output (72 : U) children379
theorem cover379 (w : X → ℝ) (hw : w ∈ space vertices basis379) (hv : good w) : Located chart out379 w := by
  apply W160IntegerNode.internal vertices rows basis379 (72 : U) fs379 ix379 cb379 children379 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd379 du379 (by decide +kernel) kd379 ka379 ku379 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover171

def basis380 : Fin 4 → U := ![5,9,59,72]
def out380 : List (List U) := [List.ofFn basis380]
theorem cover380 (w : X → ℝ) (hw : w ∈ space vertices basis380) (hv : good w) : Located chart out380 w :=
  terminal vertices rows basis380 (![10,13,23,15] : Fin 4 → H) (by decide +kernel) w hw hv

def basis381 : Fin 4 → U := ![9,15,17,39]
def fs381 : Fin 6 → H := ![0,15,23,17,1,12]
def ix381 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb381 : Fin 2 → Fin 3 → U := ![basis216,basis222]
def children381 : Fin 2 → List (List U) := ![out216,out222]
def dd381 : H → ℕ := ![1,1,5,15,15,5,1,15,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du381 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,0,0,1,0],![5,0,1,0,5,1],![0,0,1,2,0,1],![0,0,1,2,0,1],![5,0,1,0,5,0],![0,0,0,0,1,0],![0,0,1,2,0,1],![1,0,0,0,1,0],![5,0,0,0,5,1],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,1,0,0],![5,0,0,0,15,0],![0,0,0,0,0,0],![5,0,1,0,0,0],![0,0,0,0,0,0],![0,0,1,1,0,0],![0,0,1,0,0,0]]
def kd381 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,3,3,1]]
def ka381 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,0],![1,3,1,0]]
def ku381 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]],![![0,0,0],![4,-6,2],![4,-2,0],![1,0,0]]]
def out381 : List (List U) := output (9 : U) children381
theorem cover381 (w : X → ℝ) (hw : w ∈ space vertices basis381) (hv : good w) : Located chart out381 w := by
  apply W160IntegerNode.internal vertices rows basis381 (9 : U) fs381 ix381 cb381 children381 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd381 du381 (by decide +kernel) kd381 ka381 ku381 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover216
  · exact cover222

def basis382 : Fin 4 → U := ![5,46,59,72]
def out382 : List (List U) := [List.ofFn basis382]
theorem cover382 (w : X → ℝ) (hw : w ∈ space vertices basis382) (hv : good w) : Located chart out382 w :=
  terminal vertices rows basis382 (![12,6,17,15] : Fin 4 → H) (by decide +kernel) w hw hv

def basis383 : Fin 4 → U := ![40,46,54,72]
def fs383 : Fin 5 → H := ![15,17,23,14,6]
def ix383 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb383 : Fin 1 → Fin 3 → U := ![basis175]
def children383 : Fin 1 → List (List U) := ![out175]
def dd383 : H → ℕ := ![5,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du383 : H → Fin 5 → ℕ := ![![1,1,0,0,5],![0,0,0,0,0],![1,1,1,0,5],![0,1,0,0,5],![0,1,0,0,5],![1,2,0,0,20],![0,0,0,0,1],![0,1,0,0,5],![1,1,0,1,10],![1,1,0,0,5],![0,0,0,1,5],![0,0,0,1,5],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![1,0,0,0,0],![0,0,0,0,0],![0,1,0,0,0],![1,0,1,0,0],![0,0,0,0,0],![1,2,0,0,15],![0,0,0,0,0],![0,1,1,0,0],![0,0,1,0,0]]
def kd383 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka383 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku383 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out383 : List (List U) := output (72 : U) children383
theorem cover383 (w : X → ℝ) (hw : w ∈ space vertices basis383) (hv : good w) : Located chart out383 w := by
  apply W160IntegerNode.internal vertices rows basis383 (72 : U) fs383 ix383 cb383 children383 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd383 du383 (by decide +kernel) kd383 ka383 ku383 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover175

def basis384 : Fin 4 → U := ![18,23,61,72]
def out384 : List (List U) := [List.ofFn basis384]
theorem cover384 (w : X → ℝ) (hw : w ∈ space vertices basis384) (hv : good w) : Located chart out384 w :=
  terminal vertices rows basis384 (![21,13,17,20] : Fin 4 → H) (by decide +kernel) w hw hv

def basis385 : Fin 4 → U := ![5,19,23,61]
def fs385 : Fin 5 → H := ![0,20,17,13,22]
def ix385 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb385 : Fin 1 → Fin 3 → U := ![basis223]
def children385 : Fin 1 → List (List U) := ![out223]
def dd385 : H → ℕ := ![1,5,5,1,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du385 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,0,1,1,0],![5,0,0,2,1],![0,0,0,0,0],![0,0,1,1,1],![5,0,0,1,1],![0,0,1,1,0],![0,0,1,1,1],![5,0,0,1,1],![5,0,1,2,0],![0,0,1,1,1],![0,0,0,0,0],![0,0,1,2,1],![0,0,0,1,0],![0,0,0,0,0],![5,0,0,1,0],![0,0,2,1,0],![0,0,1,0,0],![5,0,1,2,0],![0,0,0,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,0]]
def kd385 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka385 : Fin 1 → Fin 4 → ℤ := ![![0,0,1,0]]
def ku385 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,0],![0,0,1]]]
def out385 : List (List U) := output (23 : U) children385
theorem cover385 (w : X → ℝ) (hw : w ∈ space vertices basis385) (hv : good w) : Located chart out385 w := by
  apply W160IntegerNode.internal vertices rows basis385 (23 : U) fs385 ix385 cb385 children385 1 (![0,0,1,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd385 du385 (by decide +kernel) kd385 ka385 ku385 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover223

def basis386 : Fin 4 → U := ![5,19,32,61]
def fs386 : Fin 5 → H := ![0,20,6,14,22]
def ix386 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb386 : Fin 2 → Fin 3 → U := ![basis181,basis224]
def children386 : Fin 2 → List (List U) := ![out181,out224]
def dd386 : H → ℕ := ![1,5,5,1,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du386 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,0,5,1,0],![5,0,0,1,1],![0,0,0,0,0],![0,0,5,0,1],![5,0,0,1,1],![0,0,1,0,0],![0,0,5,0,1],![5,0,0,1,1],![5,0,5,1,0],![0,0,5,0,1],![0,0,0,0,0],![0,0,5,0,1],![0,0,0,0,0],![0,0,0,1,0],![5,0,0,0,0],![0,0,10,0,0],![0,0,5,0,0],![5,0,5,1,0],![0,0,0,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,0]]
def kd386 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,2,1,1]]
def ka386 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,0],![1,1,0,0]]
def ku386 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]],![![0,0,0],![2,-1,0],![1,0,0],![0,0,1]]]
def out386 : List (List U) := output (5 : U) children386
theorem cover386 (w : X → ℝ) (hw : w ∈ space vertices basis386) (hv : good w) : Located chart out386 w := by
  apply W160IntegerNode.internal vertices rows basis386 (5 : U) fs386 ix386 cb386 children386 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd386 du386 (by decide +kernel) kd386 ka386 ku386 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover181
  · exact cover224

def basis387 : Fin 4 → U := ![53,55,64,72]
def fs387 : Fin 5 → H := ![15,16,17,10,14]
def ix387 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb387 : Fin 1 → Fin 3 → U := ![basis189]
def children387 : Fin 1 → List (List U) := ![out189]
def dd387 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du387 : H → Fin 5 → ℕ := ![![1,1,0,0,1],![0,0,0,0,0],![1,0,0,0,1],![0,0,1,0,1],![0,0,0,0,0],![1,0,0,1,1],![0,1,0,0,1],![0,1,0,0,1],![1,0,0,1,1],![1,0,1,0,1],![0,0,0,1,0],![0,1,0,0,2],![0,0,0,0,0],![0,0,1,0,1],![0,0,0,0,1],![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![1,0,0,0,0],![0,1,0,0,1],![1,0,0,1,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0]]
def kd387 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka387 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku387 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out387 : List (List U) := output (72 : U) children387
theorem cover387 (w : X → ℝ) (hw : w ∈ space vertices basis387) (hv : good w) : Located chart out387 w := by
  apply W160IntegerNode.internal vertices rows basis387 (72 : U) fs387 ix387 cb387 children387 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd387 du387 (by decide +kernel) kd387 ka387 ku387 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover189

def basis388 : Fin 4 → U := ![15,26,67,72]
def out388 : List (List U) := [List.ofFn basis388]
theorem cover388 (w : X → ℝ) (hw : w ∈ space vertices basis388) (hv : good w) : Located chart out388 w :=
  terminal vertices rows basis388 (![7,23,17,20] : Fin 4 → H) (by decide +kernel) w hw hv

def basis389 : Fin 4 → U := ![22,26,27,67]
def fs389 : Fin 5 → H := ![0,20,17,22,12]
def ix389 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb389 : Fin 1 → Fin 3 → U := ![basis225]
def children389 : Fin 1 → List (List U) := ![out225]
def dd389 : H → ℕ := ![1,5,5,5,5,5,5,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du389 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,0,0,1,1],![0,1,0,1,2],![0,0,1,1,1],![0,0,1,1,1],![0,1,0,1,1],![0,0,0,1,1],![0,0,0,0,0],![5,0,0,1,1],![5,0,0,1,2],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,1],![0,0,0,0,0],![5,0,0,0,1],![0,0,0,0,0],![0,0,1,0,0],![0,1,0,1,2],![0,0,0,0,0],![0,1,0,0,0],![0,0,1,1,1],![0,0,0,1,0],![0,0,0,2,1]]
def kd389 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka389 : Fin 1 → Fin 4 → ℤ := ![![0,1,0,0]]
def ku389 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,0,0],![0,1,0],![0,0,1]]]
def out389 : List (List U) := output (26 : U) children389
theorem cover389 (w : X → ℝ) (hw : w ∈ space vertices basis389) (hv : good w) : Located chart out389 w := by
  apply W160IntegerNode.internal vertices rows basis389 (26 : U) fs389 ix389 cb389 children389 1 (![0,1,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd389 du389 (by decide +kernel) kd389 ka389 ku389 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover225

def basis390 : Fin 4 → U := ![8,47,67,72]
def out390 : List (List U) := [List.ofFn basis390]
theorem cover390 (w : X → ℝ) (hw : w ∈ space vertices basis390) (hv : good w) : Located chart out390 w :=
  terminal vertices rows basis390 (![23,7,21,20] : Fin 4 → H) (by decide +kernel) w hw hv

def basis391 : Fin 4 → U := ![9,47,67,72]
def out391 : List (List U) := [List.ofFn basis391]
theorem cover391 (w : X → ℝ) (hw : w ∈ space vertices basis391) (hv : good w) : Located chart out391 w :=
  terminal vertices rows basis391 (![22,6,21,20] : Fin 4 → H) (by decide +kernel) w hw hv

end W160ConcreteFan
