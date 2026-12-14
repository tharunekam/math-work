import FaceLayer1
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def basis284 : Fin 3 → U := ![66,70,74]
def fs284 : Fin 4 → H := ![1,19,2,11]
def ix284 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb284 : Fin 2 → Fin 2 → U := ![basis102,basis117]
def children284 : Fin 2 → List (List U) := ![out102,out117]
def dd284 : H → ℕ := ![5,1,1,5,1,1,5,5,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du284 : H → Fin 4 → ℕ := ![![5,0,10,1],![1,0,0,0],![0,0,1,0],![0,0,5,1],![0,0,1,0],![0,0,1,0],![5,0,0,1],![5,0,0,1],![0,0,1,0],![5,0,15,1],![0,0,0,0],![0,0,0,1],![0,0,0,0],![0,0,0,1],![0,0,0,0],![0,0,10,0],![10,0,5,1],![5,0,10,1],![5,0,10,0],![0,1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0]]
def kd284 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,3,1]]
def ka284 : Fin 2 → Fin 3 → ℤ := ![![1,0,0],![1,1,0]]
def ku284 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![3,-1],![1,0]]]
def out284 : List (List U) := output (66 : U) children284
theorem cover284 (w : X → ℝ) (hw : w ∈ space vertices basis284) (hv : good w) : Located chart out284 w := by
  apply W160IntegerNode.internal vertices rows basis284 (66 : U) fs284 ix284 cb284 children284 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd284 du284 (by decide +kernel) kd284 ka284 ku284 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover102
  · exact cover117

def basis285 : Fin 3 → U := ![72,74,76]
def out285 : List (List U) := [List.ofFn basis285]
theorem cover285 (w : X → ℝ) (hw : w ∈ space vertices basis285) (hv : good w) : Located chart out285 w :=
  terminal vertices rows basis285 (![20,3,19] : Fin 3 → H) (by decide +kernel) w hw hv

def basis286 : Fin 3 → U := ![28,35,77]
def out286 : List (List U) := [List.ofFn basis286]
theorem cover286 (w : X → ℝ) (hw : w ∈ space vertices basis286) (hv : good w) : Located chart out286 w :=
  terminal vertices rows basis286 (![4,2,0] : Fin 3 → H) (by decide +kernel) w hw hv

def basis287 : Fin 3 → U := ![28,31,49]
def fs287 : Fin 4 → H := ![0,16,2,10]
def ix287 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb287 : Fin 2 → Fin 2 → U := ![basis036,basis122]
def children287 : Fin 2 → List (List U) := ![out036,out122]
def dd287 : H → ℕ := ![1,5,1,1,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du287 : H → Fin 4 → ℕ := ![![1,0,0,0],![5,0,10,1],![0,0,1,0],![0,0,1,0],![0,0,5,1],![0,0,1,0],![5,0,0,1],![5,0,0,1],![5,0,15,1],![0,0,1,0],![0,0,0,1],![0,0,0,0],![0,0,0,1],![0,0,0,0],![0,0,10,0],![0,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,0,0],![10,0,5,1],![5,0,10,0],![5,0,10,1],![0,0,0,0],![0,0,0,0]]
def kd287 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,3,1]]
def ka287 : Fin 2 → Fin 3 → ℤ := ![![1,0,0],![1,1,0]]
def ku287 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![3,-1],![1,0]]]
def out287 : List (List U) := output (28 : U) children287
theorem cover287 (w : X → ℝ) (hw : w ∈ space vertices basis287) (hv : good w) : Located chart out287 w := by
  apply W160IntegerNode.internal vertices rows basis287 (28 : U) fs287 ix287 cb287 children287 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd287 du287 (by decide +kernel) kd287 ka287 ku287 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover036
  · exact cover122

def basis288 : Fin 3 → U := ![8,37,56]
def fs288 : Fin 4 → H := ![0,1,3,18]
def ix288 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb288 : Fin 2 → Fin 2 → U := ![basis121,basis123]
def children288 : Fin 2 → List (List U) := ![out121,out123]
def dd288 : H → ℕ := ![1,1,10,1,1,10,10,1,1,10,1,1,1,1,1,1,1,1,1,1,1,1,1,2]
def du288 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,1,0,0],![0,0,5,1],![0,0,1,0],![0,0,0,0],![0,0,5,1],![10,0,5,1],![1,0,0,0],![1,0,0,0],![0,0,5,1],![0,0,0,0],![0,0,5,0],![0,0,0,0],![0,0,5,0],![0,0,0,0],![0,0,0,0],![0,5,0,0],![0,0,0,0],![0,0,0,1],![10,0,0,0],![5,0,0,0],![5,0,0,0],![0,0,0,0],![0,0,5,1]]
def kd288 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,1,1]]
def ka288 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku288 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-2,1],![1,0]]]
def out288 : List (List U) := output (8 : U) children288
theorem cover288 (w : X → ℝ) (hw : w ∈ space vertices basis288) (hv : good w) : Located chart out288 w := by
  apply W160IntegerNode.internal vertices rows basis288 (8 : U) fs288 ix288 cb288 children288 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd288 du288 (by decide +kernel) kd288 ka288 ku288 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover121
  · exact cover123

def basis289 : Fin 3 → U := ![20,28,63]
def fs289 : Fin 4 → H := ![0,16,2,10]
def ix289 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb289 : Fin 2 → Fin 2 → U := ![basis118,basis125]
def children289 : Fin 2 → List (List U) := ![out118,out125]
def dd289 : H → ℕ := ![1,5,1,1,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du289 : H → Fin 4 → ℕ := ![![1,0,0,0],![5,0,0,1],![0,0,1,0],![0,0,1,0],![0,0,5,1],![0,0,0,0],![5,0,0,1],![5,0,0,1],![5,0,5,1],![0,0,1,0],![0,0,0,1],![0,0,0,0],![0,0,5,1],![0,0,5,0],![0,0,0,0],![0,0,5,0],![0,1,0,0],![0,0,0,0],![0,0,0,0],![10,0,0,1],![5,0,0,0],![5,0,5,1],![0,0,0,0],![0,0,0,0]]
def kd289 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,1,1]]
def ka289 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku289 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-2,1],![1,0]]]
def out289 : List (List U) := output (20 : U) children289
theorem cover289 (w : X → ℝ) (hw : w ∈ space vertices basis289) (hv : good w) : Located chart out289 w := by
  apply W160IntegerNode.internal vertices rows basis289 (20 : U) fs289 ix289 cb289 children289 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd289 du289 (by decide +kernel) kd289 ka289 ku289 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover118
  · exact cover125

def basis290 : Fin 3 → U := ![24,35,63]
def fs290 : Fin 4 → H := ![0,16,3,18]
def ix290 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb290 : Fin 2 → Fin 2 → U := ![basis120,basis125]
def children290 : Fin 2 → List (List U) := ![out120,out125]
def dd290 : H → ℕ := ![1,5,5,1,1,1,5,5,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du290 : H → Fin 4 → ℕ := ![![1,0,0,0],![5,0,0,1],![0,0,5,1],![0,0,1,0],![0,0,1,0],![0,0,0,0],![5,0,0,1],![5,0,0,1],![1,0,1,0],![0,0,5,1],![0,0,0,0],![0,0,0,0],![0,0,5,1],![0,0,5,1],![0,0,0,0],![0,0,5,0],![0,1,0,0],![0,0,0,0],![0,0,0,1],![10,0,0,1],![5,0,0,0],![5,0,5,0],![0,0,0,0],![0,0,0,0]]
def kd290 : Fin 2 → Fin 3 → ℕ := ![![1,1,2],![1,1,1]]
def ka290 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku290 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-2,1],![1,0]]]
def out290 : List (List U) := output (24 : U) children290
theorem cover290 (w : X → ℝ) (hw : w ∈ space vertices basis290) (hv : good w) : Located chart out290 w := by
  apply W160IntegerNode.internal vertices rows basis290 (24 : U) fs290 ix290 cb290 children290 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd290 du290 (by decide +kernel) kd290 ka290 ku290 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover120
  · exact cover125

def basis291 : Fin 3 → U := ![0,28,64]
def fs291 : Fin 4 → H := ![0,1,5,4]
def ix291 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb291 : Fin 2 → Fin 2 → U := ![basis118,basis126]
def children291 : Fin 2 → List (List U) := ![out118,out126]
def dd291 : H → ℕ := ![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du291 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,1],![0,0,1,0],![1,0,0,1],![1,0,0,1],![1,0,0,1],![0,0,0,0],![0,0,5,5],![0,0,5,0],![0,0,0,5],![0,0,0,0],![0,0,0,0],![0,0,0,0],![5,0,0,5],![0,0,0,0],![0,0,0,0],![5,5,0,0],![5,0,0,0],![0,5,0,0],![0,0,0,0],![0,0,0,0]]
def kd291 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,1,1]]
def ka291 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku291 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-1,1],![1,0]]]
def out291 : List (List U) := output (0 : U) children291
theorem cover291 (w : X → ℝ) (hw : w ∈ space vertices basis291) (hv : good w) : Located chart out291 w := by
  apply W160IntegerNode.internal vertices rows basis291 (0 : U) fs291 ix291 cb291 children291 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd291 du291 (by decide +kernel) kd291 ka291 ku291 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover118
  · exact cover126

def basis292 : Fin 3 → U := ![1,30,64]
def fs292 : Fin 4 → H := ![0,1,5,3]
def ix292 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb292 : Fin 2 → Fin 2 → U := ![basis119,basis126]
def children292 : Fin 2 → List (List U) := ![out119,out126]
def dd292 : H → ℕ := ![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du292 : H → Fin 4 → ℕ := ![![1,0,0,0],![0,1,0,0],![0,0,0,0],![0,0,0,1],![0,0,0,1],![0,0,1,0],![1,0,0,1],![1,0,0,0],![1,0,0,1],![0,0,0,0],![0,0,5,0],![0,0,5,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![5,0,0,0],![0,0,0,0],![0,0,0,0],![5,5,0,0],![5,0,0,0],![0,5,0,5],![0,0,0,0],![0,0,0,5]]
def kd292 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,1,1]]
def ka292 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku292 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-1,1],![1,0]]]
def out292 : List (List U) := output (1 : U) children292
theorem cover292 (w : X → ℝ) (hw : w ∈ space vertices basis292) (hv : good w) : Located chart out292 w := by
  apply W160IntegerNode.internal vertices rows basis292 (1 : U) fs292 ix292 cb292 children292 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd292 du292 (by decide +kernel) kd292 ka292 ku292 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover119
  · exact cover126

def basis293 : Fin 3 → U := ![55,62,66]
def fs293 : Fin 4 → H := ![16,1,17,2]
def ix293 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb293 : Fin 2 → Fin 2 → U := ![basis124,basis127]
def children293 : Fin 2 → List (List U) := ![out124,out127]
def dd293 : H → ℕ := ![5,1,1,5,1,1,5,5,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du293 : H → Fin 4 → ℕ := ![![1,0,0,5],![0,1,0,0],![0,0,0,1],![0,0,1,5],![0,0,0,0],![0,0,0,1],![1,0,0,5],![1,0,0,5],![0,1,0,1],![0,0,1,5],![0,0,0,0],![0,0,1,5],![0,0,0,0],![0,0,1,5],![0,0,0,5],![0,0,0,0],![1,0,0,0],![0,0,1,0],![0,0,0,0],![1,5,0,5],![0,5,0,5],![0,5,0,0],![0,0,0,0],![0,0,0,0]]
def kd293 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,2,1]]
def ka293 : Fin 2 → Fin 3 → ℤ := ![![1,0,2],![1,2,0]]
def ku293 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-2,1]],![![0,0],![-1,1],![1,0]]]
def out293 : List (List U) := output (55 : U) children293
theorem cover293 (w : X → ℝ) (hw : w ∈ space vertices basis293) (hv : good w) : Located chart out293 w := by
  apply W160IntegerNode.internal vertices rows basis293 (55 : U) fs293 ix293 cb293 children293 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd293 du293 (by decide +kernel) kd293 ka293 ku293 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover124
  · exact cover127

def basis294 : Fin 3 → U := ![56,71,77]
def out294 : List (List U) := [List.ofFn basis294]
theorem cover294 (w : X → ℝ) (hw : w ∈ space vertices basis294) (hv : good w) : Located chart out294 w :=
  terminal vertices rows basis294 (![23,15,1] : Fin 3 → H) (by decide +kernel) w hw hv

def basis295 : Fin 3 → U := ![71,72,77]
def out295 : List (List U) := [List.ofFn basis295]
theorem cover295 (w : X → ℝ) (hw : w ∈ space vertices basis295) (hv : good w) : Located chart out295 w :=
  terminal vertices rows basis295 (![3,18,1] : Fin 3 → H) (by decide +kernel) w hw hv

def basis296 : Fin 3 → U := ![11,28,75]
def fs296 : Fin 4 → H := ![0,16,2,10]
def ix296 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb296 : Fin 2 → Fin 2 → U := ![basis118,basis128]
def children296 : Fin 2 → List (List U) := ![out118,out128]
def dd296 : H → ℕ := ![1,15,1,1,5,1,15,15,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du296 : H → Fin 4 → ℕ := ![![1,0,0,0],![5,2,0,1],![0,0,1,0],![0,0,1,0],![0,0,5,1],![0,0,1,0],![5,2,0,1],![5,2,0,1],![5,0,5,1],![0,0,1,0],![0,0,0,1],![0,0,0,0],![0,0,0,1],![0,0,0,0],![0,0,0,0],![0,0,10,0],![0,1,0,0],![0,0,0,0],![0,0,0,0],![5,1,0,0],![5,0,0,0],![5,0,0,1],![0,0,0,0],![0,0,0,0]]
def kd296 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,1,1]]
def ka296 : Fin 2 → Fin 3 → ℤ := ![![1,0,1],![1,1,0]]
def ku296 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![-1,1]],![![0,0],![-1,1],![1,0]]]
def out296 : List (List U) := output (11 : U) children296
theorem cover296 (w : X → ℝ) (hw : w ∈ space vertices basis296) (hv : good w) : Located chart out296 w := by
  apply W160IntegerNode.internal vertices rows basis296 (11 : U) fs296 ix296 cb296 children296 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd296 du296 (by decide +kernel) kd296 ka296 ku296 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover118
  · exact cover128

def basis297 : Fin 3 → U := ![30,75,77]
def out297 : List (List U) := [List.ofFn basis297]
theorem cover297 (w : X → ℝ) (hw : w ∈ space vertices basis297) (hv : good w) : Located chart out297 w :=
  terminal vertices rows basis297 (![23,2,16] : Fin 3 → H) (by decide +kernel) w hw hv

def basis298 : Fin 3 → U := ![49,75,77]
def out298 : List (List U) := [List.ofFn basis298]
theorem cover298 (w : X → ℝ) (hw : w ∈ space vertices basis298) (hv : good w) : Located chart out298 w :=
  terminal vertices rows basis298 (![14,15,16] : Fin 3 → H) (by decide +kernel) w hw hv

def basis299 : Fin 3 → U := ![63,75,77]
def out299 : List (List U) := [List.ofFn basis299]
theorem cover299 (w : X → ℝ) (hw : w ∈ space vertices basis299) (hv : good w) : Located chart out299 w :=
  terminal vertices rows basis299 (![12,5,16] : Fin 3 → H) (by decide +kernel) w hw hv

def basis300 : Fin 3 → U := ![64,69,75]
def fs300 : Fin 4 → H := ![1,16,2,10]
def ix300 : Fin 4 → Fin 2 := ![0,0,0,1]
def cb300 : Fin 2 → Fin 2 → U := ![basis106,basis128]
def children300 : Fin 2 → List (List U) := ![out106,out128]
def dd300 : H → ℕ := ![5,1,1,1,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du300 : H → Fin 4 → ℕ := ![![5,0,10,1],![1,0,0,0],![0,0,1,0],![0,0,1,0],![0,0,1,0],![0,0,5,1],![5,0,0,1],![5,0,0,1],![5,0,15,1],![0,0,1,0],![0,0,0,1],![0,0,0,1],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,10,0],![0,1,0,0],![0,0,0,0],![0,0,0,0],![10,0,5,1],![5,0,10,1],![5,0,10,0],![0,0,0,0],![0,0,0,0]]
def kd300 : Fin 2 → Fin 3 → ℕ := ![![1,1,1],![1,3,1]]
def ka300 : Fin 2 → Fin 3 → ℤ := ![![1,0,0],![1,1,0]]
def ku300 : Fin 2 → Fin 3 → Fin 2 → ℤ := ![![![0,0],![1,0],![0,1]],![![0,0],![3,-1],![1,0]]]
def out300 : List (List U) := output (64 : U) children300
theorem cover300 (w : X → ℝ) (hw : w ∈ space vertices basis300) (hv : good w) : Located chart out300 w := by
  apply W160IntegerNode.internal vertices rows basis300 (64 : U) fs300 ix300 cb300 children300 1 (![1,0,0] : Fin 3 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd300 du300 (by decide +kernel) kd300 ka300 ku300 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover106
  · exact cover128

def basis301 : Fin 3 → U := ![72,75,77]
def out301 : List (List U) := [List.ofFn basis301]
theorem cover301 (w : X → ℝ) (hw : w ∈ space vertices basis301) (hv : good w) : Located chart out301 w :=
  terminal vertices rows basis301 (![18,3,16] : Fin 3 → H) (by decide +kernel) w hw hv

def basis302 : Fin 3 → U := ![73,75,77]
def out302 : List (List U) := [List.ofFn basis302]
theorem cover302 (w : X → ℝ) (hw : w ∈ space vertices basis302) (hv : good w) : Located chart out302 w :=
  terminal vertices rows basis302 (![22,3,16] : Fin 3 → H) (by decide +kernel) w hw hv

def basis303 : Fin 3 → U := ![28,76,77]
def out303 : List (List U) := [List.ofFn basis303]
theorem cover303 (w : X → ℝ) (hw : w ∈ space vertices basis303) (hv : good w) : Located chart out303 w :=
  terminal vertices rows basis303 (![4,9,20] : Fin 3 → H) (by decide +kernel) w hw hv

def basis304 : Fin 3 → U := ![35,76,77]
def out304 : List (List U) := [List.ofFn basis304]
theorem cover304 (w : X → ℝ) (hw : w ∈ space vertices basis304) (hv : good w) : Located chart out304 w :=
  terminal vertices rows basis304 (![2,17,8] : Fin 3 → H) (by decide +kernel) w hw hv

def basis305 : Fin 3 → U := ![66,76,77]
def out305 : List (List U) := [List.ofFn basis305]
theorem cover305 (w : X → ℝ) (hw : w ∈ space vertices basis305) (hv : good w) : Located chart out305 w :=
  terminal vertices rows basis305 (![3,18,8] : Fin 3 → H) (by decide +kernel) w hw hv

def basis306 : Fin 3 → U := ![72,76,77]
def out306 : List (List U) := [List.ofFn basis306]
theorem cover306 (w : X → ℝ) (hw : w ∈ space vertices basis306) (hv : good w) : Located chart out306 w :=
  terminal vertices rows basis306 (![2,17,21] : Fin 3 → H) (by decide +kernel) w hw hv

end W160ConcreteFan
