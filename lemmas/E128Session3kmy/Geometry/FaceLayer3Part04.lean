import FaceLayer2
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def basis466 : Fin 4 → U := ![9,15,35,68]
def fs466 : Fin 5 → H := ![0,19,5,22,12]
def ix466 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb466 : Fin 2 → Fin 3 → U := ![basis280,basis283]
def children466 : Fin 2 → List (List U) := ![out280,out283]
def dd466 : H → ℕ := ![1,5,5,5,5,1,5,15,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du466 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,1,5,0,0],![0,0,5,0,1],![0,0,5,1,0],![0,0,5,1,0],![0,0,1,0,0],![0,1,5,0,0],![5,2,0,2,1],![0,0,1,0,0],![5,0,5,0,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,10,0,0],![5,1,0,0,0],![5,0,0,1,0],![0,1,15,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,0]]
def kd466 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,1,1,1]]
def ka466 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,1],![1,1,1,0]]
def ku466 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![-1,0,1]],![![0,0,0],![-1,1,0],![-1,0,1],![1,0,0]]]
def out466 : List (List U) := output (9 : U) children466
theorem cover466 (w : X → ℝ) (hw : w ∈ space vertices basis466) (hv : good w) : Located chart out466 w := by
  apply W160IntegerNode.internal vertices rows basis466 (9 : U) fs466 ix466 cb466 children466 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd466 du466 (by decide +kernel) kd466 ka466 ku466 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover280
  · exact cover283

def basis467 : Fin 4 → U := ![48,68,74,76]
def out467 : List (List U) := [List.ofFn basis467]
theorem cover467 (w : X → ℝ) (hw : w ∈ space vertices basis467) (hv : good w) : Located chart out467 w :=
  terminal vertices rows basis467 (![14,22,15,19] : Fin 4 → H) (by decide +kernel) w hw hv

def basis468 : Fin 4 → U := ![19,61,68,76]
def fs468 : Fin 5 → H := ![19,3,15,22,10]
def ix468 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb468 : Fin 1 → Fin 3 → U := ![basis254]
def children468 : Fin 1 → List (List U) := ![out254]
def dd468 : H → ℕ := ![5,10,10,1,5,10,10,5,10,10,1,1,1,1,1,1,1,2,2,1,1,1,1,1]
def du468 : H → Fin 5 → ℕ := ![![1,5,1,0,0],![2,0,1,0,1],![0,0,1,0,1],![0,1,0,0,0],![0,5,0,0,1],![0,0,1,0,1],![2,0,1,0,1],![1,5,0,0,1],![0,0,1,0,1],![2,10,3,0,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,1,0,0],![2,5,1,0,1],![2,20,1,0,1],![2,0,3,0,1],![1,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,0]]
def kd468 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka468 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku468 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out468 : List (List U) := output (76 : U) children468
theorem cover468 (w : X → ℝ) (hw : w ∈ space vertices basis468) (hv : good w) : Located chart out468 w := by
  apply W160IntegerNode.internal vertices rows basis468 (76 : U) fs468 ix468 cb468 children468 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd468 du468 (by decide +kernel) kd468 ka468 ku468 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover254

def basis469 : Fin 4 → U := ![67,68,74,76]
def out469 : List (List U) := [List.ofFn basis469]
theorem cover469 (w : X → ℝ) (hw : w ∈ space vertices basis469) (hv : good w) : Located chart out469 w :=
  terminal vertices rows basis469 (![21,22,2,19] : Fin 4 → H) (by decide +kernel) w hw hv

def basis470 : Fin 4 → U := ![7,15,35,47]
def fs470 : Fin 7 → H := ![0,16,1,19,4,11,12]
def ix470 : Fin 7 → Fin 3 := ![0,0,0,0,0,1,2]
def cb470 : Fin 3 → Fin 3 → U := ![basis256,basis280,basis284]
def children470 : Fin 3 → List (List U) := ![out256,out280,out284]
def dd470 : H → ℕ := ![1,1,5,5,1,1,15,15,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du470 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,0,5,0,1],![0,0,0,0,5,1,0],![0,0,0,0,1,0,0],![0,0,0,0,1,0,0],![5,0,0,2,0,0,1],![5,0,0,2,0,0,1],![0,0,0,0,1,0,0],![5,0,0,0,5,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,0,0,0,0,1,1],![0,0,0,0,0,0,0],![0,0,0,0,10,0,0],![0,1,0,0,0,0,0],![5,0,0,0,0,0,0],![0,0,5,0,10,0,0],![0,0,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
def kd470 : Fin 3 → Fin 4 → ℕ := ![![1,1,2,1],![1,1,1,3],![1,1,1,3]]
def ka470 : Fin 3 → Fin 4 → ℤ := ![![1,0,2,0],![1,0,0,1],![1,1,1,2]]
def ku470 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![6,-9,3],![0,1,0]],![![0,0,0],![1,0,0],![0,1,0],![2,-1,1]],![![0,0,0],![-1,0,1],![0,-3,3],![-2,3,0]]]
def out470 : List (List U) := output (7 : U) children470
theorem cover470 (w : X → ℝ) (hw : w ∈ space vertices basis470) (hv : good w) : Located chart out470 w := by
  apply W160IntegerNode.internal vertices rows basis470 (7 : U) fs470 ix470 cb470 children470 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd470 du470 (by decide +kernel) kd470 ka470 ku470 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover256
  · exact cover280
  · exact cover284

def basis471 : Fin 4 → U := ![43,48,66,70]
def fs471 : Fin 5 → H := ![1,19,15,11,14]
def ix471 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb471 : Fin 2 → Fin 3 → U := ![basis281,basis284]
def children471 : Fin 2 → List (List U) := ![out281,out284]
def dd471 : H → ℕ := ![15,1,10,10,10,10,15,15,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du471 : H → Fin 5 → ℕ := ![![5,2,4,1,0],![1,0,0,0,0],![0,0,1,0,1],![0,0,1,2,1],![0,0,1,0,1],![0,0,1,0,1],![5,2,1,1,0],![5,2,1,1,0],![0,0,1,0,1],![10,0,3,2,1],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,1],![0,0,1,0,0],![5,1,1,0,0],![5,0,1,1,0],![5,0,1,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0]]
def kd471 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,3],![1,1,1,1]]
def ka471 : Fin 2 → Fin 4 → ℤ := ![![1,0,1,1],![1,1,0,0]]
def ku471 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![-1,0,1],![-1,3,0]],![![0,0,0],![0,-3,3],![1,0,0],![0,1,0]]]
def out471 : List (List U) := output (43 : U) children471
theorem cover471 (w : X → ℝ) (hw : w ∈ space vertices basis471) (hv : good w) : Located chart out471 w := by
  apply W160IntegerNode.internal vertices rows basis471 (43 : U) fs471 ix471 cb471 children471 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd471 du471 (by decide +kernel) kd471 ka471 ku471 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover281
  · exact cover284

def basis472 : Fin 4 → U := ![66,68,70,74]
def fs472 : Fin 5 → H := ![1,19,2,11,22]
def ix472 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb472 : Fin 1 → Fin 3 → U := ![basis284]
def children472 : Fin 1 → List (List U) := ![out284]
def dd472 : H → ℕ := ![5,1,1,5,5,1,5,5,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du472 : H → Fin 5 → ℕ := ![![5,0,10,1,1],![1,0,0,0,0],![0,0,1,0,0],![0,0,5,1,1],![0,0,5,0,1],![0,0,1,0,0],![5,0,0,1,0],![5,0,0,1,1],![0,0,1,0,0],![5,0,15,1,1],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,0],![0,0,10,0,0],![10,0,5,1,1],![5,0,10,1,2],![5,0,10,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,0]]
def kd472 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka472 : Fin 1 → Fin 4 → ℤ := ![![0,1,0,0]]
def ku472 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,0,0],![0,1,0],![0,0,1]]]
def out472 : List (List U) := output (68 : U) children472
theorem cover472 (w : X → ℝ) (hw : w ∈ space vertices basis472) (hv : good w) : Located chart out472 w := by
  apply W160IntegerNode.internal vertices rows basis472 (68 : U) fs472 ix472 cb472 children472 1 (![0,1,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd472 du472 (by decide +kernel) kd472 ka472 ku472 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover284

def basis473 : Fin 4 → U := ![15,35,72,74]
def fs473 : Fin 5 → H := ![17,19,3,20,12]
def ix473 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb473 : Fin 1 → Fin 3 → U := ![basis280]
def children473 : Fin 1 → List (List U) := ![out280]
def dd473 : H → ℕ := ![5,15,5,1,1,5,15,15,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du473 : H → Fin 5 → ℕ := ![![1,0,0,1,0],![1,2,0,0,1],![0,0,5,1,1],![0,0,1,0,0],![0,0,1,0,0],![0,0,5,1,0],![1,2,0,0,1],![1,2,0,0,1],![0,0,5,1,0],![1,0,5,1,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,10,1,0],![1,1,0,0,0],![1,0,0,0,0],![1,0,0,1,1],![0,1,0,0,0],![0,0,0,1,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0]]
def kd473 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka473 : Fin 1 → Fin 4 → ℤ := ![![0,0,1,0]]
def ku473 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,0],![0,0,1]]]
def out473 : List (List U) := output (72 : U) children473
theorem cover473 (w : X → ℝ) (hw : w ∈ space vertices basis473) (hv : good w) : Located chart out473 w := by
  apply W160IntegerNode.internal vertices rows basis473 (72 : U) fs473 ix473 cb473 children473 1 (![0,0,1,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd473 du473 (by decide +kernel) kd473 ka473 ku473 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover280

def basis474 : Fin 4 → U := ![68,72,73,74]
def fs474 : Fin 6 → H := ![1,19,15,3,20,22]
def ix474 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb474 : Fin 2 → Fin 3 → U := ![basis279,basis285]
def children474 : Fin 2 → List (List U) := ![out279,out285]
def dd474 : H → ℕ := ![5,1,10,1,1,10,1,5,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du474 : H → Fin 6 → ℕ := ![![5,0,1,0,0,1],![1,0,0,0,0,0],![0,0,1,0,1,0],![0,0,0,1,0,0],![0,0,0,1,0,0],![0,0,1,0,1,0],![1,0,0,0,0,0],![5,0,0,0,0,1],![0,0,1,0,1,0],![5,0,1,5,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![10,0,0,5,0,0],![5,0,0,10,0,0],![5,0,1,0,0,0],![0,1,0,0,0,0],![0,0,0,0,1,0],![0,0,0,0,0,0],![0,0,0,0,0,1],![0,0,0,0,0,0]]
def kd474 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,3],![1,1,1,1]]
def ka474 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,1],![1,0,1,0]]
def ku474 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![2,-1,1]],![![0,0,0],![1,0,0],![2,-3,1],![0,1,0]]]
def out474 : List (List U) := output (68 : U) children474
theorem cover474 (w : X → ℝ) (hw : w ∈ space vertices basis474) (hv : good w) : Located chart out474 w := by
  apply W160IntegerNode.internal vertices rows basis474 (68 : U) fs474 ix474 cb474 children474 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd474 du474 (by decide +kernel) kd474 ka474 ku474 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover279
  · exact cover285

def basis475 : Fin 4 → U := ![28,30,37,77]
def out475 : List (List U) := [List.ofFn basis475]
theorem cover475 (w : X → ℝ) (hw : w ∈ space vertices basis475) (hv : good w) : Located chart out475 w :=
  terminal vertices rows basis475 (![10,3,2,0] : Fin 4 → H) (by decide +kernel) w hw hv

def basis476 : Fin 4 → U := ![24,25,35,63]
def fs476 : Fin 5 → H := ![0,16,15,18,22]
def ix476 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb476 : Fin 1 → Fin 3 → U := ![basis290]
def children476 : Fin 1 → List (List U) := ![out290]
def dd476 : H → ℕ := ![1,5,5,5,5,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du476 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![5,0,0,1,1],![0,0,1,1,2],![0,0,1,0,1],![0,0,1,0,1],![0,0,0,0,0],![5,0,0,1,1],![5,0,0,1,2],![5,0,1,0,1],![0,0,1,1,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,1,1,2],![0,0,1,1,2],![0,0,0,0,0],![0,0,1,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![10,0,0,1,2],![5,0,0,0,1],![5,0,1,0,1],![0,0,0,0,1],![0,0,0,0,0]]
def kd476 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka476 : Fin 1 → Fin 4 → ℤ := ![![0,1,0,0]]
def ku476 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,0,0],![0,1,0],![0,0,1]]]
def out476 : List (List U) := output (25 : U) children476
theorem cover476 (w : X → ℝ) (hw : w ∈ space vertices basis476) (hv : good w) : Located chart out476 w := by
  apply W160IntegerNode.internal vertices rows basis476 (25 : U) fs476 ix476 cb476 children476 1 (![0,1,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd476 du476 (by decide +kernel) kd476 ka476 ku476 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover290

def basis477 : Fin 4 → U := ![20,24,28,63]
def fs477 : Fin 5 → H := ![0,16,3,18,10]
def ix477 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb477 : Fin 2 → Fin 3 → U := ![basis286,basis290]
def children477 : Fin 2 → List (List U) := ![out286,out290]
def dd477 : H → ℕ := ![1,5,5,1,5,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du477 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![5,0,0,1,1],![0,0,5,1,0],![0,0,1,0,0],![0,0,5,0,1],![0,0,0,0,0],![5,0,0,1,1],![5,0,0,1,1],![5,0,5,0,1],![0,0,5,1,0],![0,0,0,0,1],![0,0,0,0,0],![0,0,5,1,1],![0,0,5,1,0],![0,0,0,0,0],![0,0,5,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![10,0,0,1,1],![5,0,0,0,0],![5,0,5,0,1],![0,0,0,0,0],![0,0,0,0,0]]
def kd477 : Fin 2 → Fin 4 → ℕ := ![![1,2,1,2],![1,1,1,1]]
def ka477 : Fin 2 → Fin 4 → ℤ := ![![1,2,0,2],![1,0,2,0]]
def ku477 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![-1,1,0],![1,0,0],![-1,0,1]],![![0,0,0],![1,0,0],![-2,1,0],![0,0,1]]]
def out477 : List (List U) := output (20 : U) children477
theorem cover477 (w : X → ℝ) (hw : w ∈ space vertices basis477) (hv : good w) : Located chart out477 w := by
  apply W160IntegerNode.internal vertices rows basis477 (20 : U) fs477 ix477 cb477 children477 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd477 du477 (by decide +kernel) kd477 ka477 ku477 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover286
  · exact cover290

def basis478 : Fin 4 → U := ![0,28,37,64]
def fs478 : Fin 5 → H := ![0,21,11,2,4]
def ix478 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb478 : Fin 1 → Fin 3 → U := ![basis291]
def children478 : Fin 1 → List (List U) := ![out291]
def dd478 : H → ℕ := ![1,5,1,1,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du478 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,1,0,5,0],![0,0,0,1,0],![0,0,0,0,0],![0,0,0,0,1],![0,0,1,5,0],![1,0,0,1,1],![1,0,0,0,1],![1,0,0,0,1],![0,0,0,1,0],![0,0,1,0,5],![0,0,1,0,0],![0,0,0,0,5],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![5,0,0,5,5],![0,0,0,0,0],![0,0,0,10,0],![5,1,0,0,0],![5,0,0,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,5,0]]
def kd478 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka478 : Fin 1 → Fin 4 → ℤ := ![![0,0,1,0]]
def ku478 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,0],![0,0,1]]]
def out478 : List (List U) := output (37 : U) children478
theorem cover478 (w : X → ℝ) (hw : w ∈ space vertices basis478) (hv : good w) : Located chart out478 w := by
  apply W160IntegerNode.internal vertices rows basis478 (37 : U) fs478 ix478 cb478 children478 1 (![0,0,1,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd478 du478 (by decide +kernel) kd478 ka478 ku478 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover291

def basis479 : Fin 4 → U := ![1,30,37,41]
def fs479 : Fin 7 → H := ![0,19,1,21,10,2,3]
def ix479 : Fin 7 → Fin 2 := ![0,0,0,0,0,1,0]
def cb479 : Fin 2 → Fin 3 → U := ![basis184,basis292]
def children479 : Fin 2 → List (List U) := ![out184,out292]
def dd479 : H → ℕ := ![1,1,1,1,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du479 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,1],![0,0,0,0,1,5,0],![1,0,0,0,0,1,1],![1,0,0,0,0,0,0],![1,0,0,0,0,0,1],![0,0,0,0,0,1,0],![0,0,0,0,1,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![5,0,0,0,0,5,0],![0,0,0,0,0,0,0],![0,0,0,0,0,10,0],![0,1,0,0,0,0,0],![5,0,0,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,5,5]]
def kd479 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,1,1,3]]
def ka479 : Fin 2 → Fin 4 → ℤ := ![![0,1,1,0],![0,0,1,1]]
def ku479 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![2,-3,1],![0,0,0],![0,1,0]],![![1,0,0],![0,1,0],![0,0,0],![2,-1,1]]]
def out479 : List (List U) := output (37 : U) children479
theorem cover479 (w : X → ℝ) (hw : w ∈ space vertices basis479) (hv : good w) : Located chart out479 w := by
  apply W160IntegerNode.internal vertices rows basis479 (37 : U) fs479 ix479 cb479 children479 1 (![0,0,1,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd479 du479 (by decide +kernel) kd479 ka479 ku479 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover184
  · exact cover292

def basis480 : Fin 4 → U := ![1,30,56,64]
def fs480 : Fin 5 → H := ![16,1,10,2,4]
def ix480 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb480 : Fin 1 → Fin 3 → U := ![basis292]
def children480 : Fin 1 → List (List U) := ![out292]
def dd480 : H → ℕ := ![5,1,1,1,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du480 : H → Fin 5 → ℕ := ![![1,0,0,5,0],![0,1,0,0,0],![0,0,0,1,0],![0,0,0,2,1],![0,0,0,0,1],![0,0,1,5,0],![1,0,0,10,5],![1,0,0,5,0],![1,0,0,5,5],![0,0,0,1,0],![0,0,1,0,0],![0,0,1,10,0],![0,0,0,0,0],![0,0,0,10,0],![0,0,0,0,0],![0,0,0,0,0],![1,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![1,5,0,10,0],![1,0,0,5,0],![0,5,0,5,5],![0,0,0,0,0],![0,0,0,5,5]]
def kd480 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka480 : Fin 1 → Fin 4 → ℤ := ![![0,0,1,0]]
def ku480 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,0],![0,0,1]]]
def out480 : List (List U) := output (56 : U) children480
theorem cover480 (w : X → ℝ) (hw : w ∈ space vertices basis480) (hv : good w) : Located chart out480 w := by
  apply W160IntegerNode.internal vertices rows basis480 (56 : U) fs480 ix480 cb480 children480 1 (![0,0,1,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd480 du480 (by decide +kernel) kd480 ka480 ku480 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover292

def basis481 : Fin 4 → U := ![55,56,62,66]
def fs481 : Fin 5 → H := ![16,1,17,14,23]
def ix481 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb481 : Fin 1 → Fin 3 → U := ![basis293]
def children481 : Fin 1 → List (List U) := ![out293]
def dd481 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du481 : H → Fin 5 → ℕ := ![![1,0,0,1,1],![0,1,0,0,0],![0,0,0,1,1],![0,0,1,1,2],![0,0,0,0,0],![0,0,0,1,1],![1,0,0,1,2],![1,0,0,1,1],![0,5,0,1,1],![0,0,1,1,1],![0,0,0,0,0],![0,0,1,1,2],![0,0,0,0,0],![0,0,1,1,2],![0,0,0,1,0],![0,0,0,0,0],![1,0,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![1,5,0,1,2],![0,5,0,1,1],![0,5,0,0,1],![0,0,0,0,0],![0,0,0,0,1]]
def kd481 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka481 : Fin 1 → Fin 4 → ℤ := ![![0,1,0,0]]
def ku481 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,0,0],![0,1,0],![0,0,1]]]
def out481 : List (List U) := output (56 : U) children481
theorem cover481 (w : X → ℝ) (hw : w ∈ space vertices basis481) (hv : good w) : Located chart out481 w := by
  apply W160IntegerNode.internal vertices rows basis481 (56 : U) fs481 ix481 cb481 children481 1 (![0,1,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd481 du481 (by decide +kernel) kd481 ka481 ku481 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover293

def basis482 : Fin 4 → U := ![55,62,66,71]
def fs482 : Fin 5 → H := ![16,1,15,17,14]
def ix482 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb482 : Fin 1 → Fin 3 → U := ![basis293]
def children482 : Fin 1 → List (List U) := ![out293]
def dd482 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du482 : H → Fin 5 → ℕ := ![![1,0,2,0,1],![0,1,0,0,0],![0,0,1,0,1],![0,0,1,1,1],![0,0,0,0,0],![0,0,1,0,1],![1,0,1,0,1],![1,0,1,0,1],![0,5,2,0,1],![0,0,1,1,1],![0,0,0,0,0],![0,0,1,1,1],![0,0,0,0,0],![0,0,1,1,1],![0,0,0,0,1],![0,0,1,0,0],![1,0,0,0,0],![0,0,0,1,0],![0,0,0,0,0],![1,5,2,0,1],![0,5,2,0,1],![0,5,1,0,0],![0,0,0,0,0],![0,0,0,0,0]]
def kd482 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka482 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku482 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out482 : List (List U) := output (71 : U) children482
theorem cover482 (w : X → ℝ) (hw : w ∈ space vertices basis482) (hv : good w) : Located chart out482 w := by
  apply W160IntegerNode.internal vertices rows basis482 (71 : U) fs482 ix482 cb482 children482 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd482 du482 (by decide +kernel) kd482 ka482 ku482 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover293

def basis483 : Fin 4 → U := ![8,37,56,71]
def fs483 : Fin 6 → H := ![7,1,15,18,3,23]
def ix483 : Fin 6 → Fin 2 := ![0,0,0,1,0,0]
def cb483 : Fin 2 → Fin 3 → U := ![basis288,basis294]
def children483 : Fin 2 → List (List U) := ![out288,out294]
def dd483 : H → ℕ := ![5,1,5,1,1,5,5,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du483 : H → Fin 6 → ℕ := ![![5,0,1,0,0,0],![0,1,0,0,0,0],![0,0,1,0,0,1],![0,0,0,0,1,0],![0,0,0,0,0,0],![0,0,1,0,0,1],![5,0,0,0,0,1],![1,0,0,0,0,0],![5,0,1,0,0,0],![0,0,1,0,0,1],![0,0,0,0,0,0],![0,0,0,0,5,0],![0,0,0,0,0,0],![0,0,0,0,5,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![0,5,0,0,0,0],![0,0,0,0,0,0],![0,0,0,1,0,0],![10,0,0,0,0,0],![5,0,1,0,0,0],![5,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,1]]
def kd483 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,2],![1,1,1,1]]
def ka483 : Fin 2 → Fin 4 → ℤ := ![![0,0,0,1],![1,2,0,0]]
def ku483 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![-1,0,2]],![![2,-2,0],![2,-4,1],![1,0,0],![0,1,0]]]
def out483 : List (List U) := output (72 : U) children483
theorem cover483 (w : X → ℝ) (hw : w ∈ space vertices basis483) (hv : good w) : Located chart out483 w := by
  apply W160IntegerNode.internal vertices rows basis483 (72 : U) fs483 ix483 cb483 children483 1 (![1,0,-2,2] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd483 du483 (by decide +kernel) kd483 ka483 ku483 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover288
  · exact cover294

def basis484 : Fin 4 → U := ![30,49,75,77]
def out484 : List (List U) := [List.ofFn basis484]
theorem cover484 (w : X → ℝ) (hw : w ∈ space vertices basis484) (hv : good w) : Located chart out484 w :=
  terminal vertices rows basis484 (![23,14,15,16] : Fin 4 → H) (by decide +kernel) w hw hv

def basis485 : Fin 4 → U := ![11,28,31,49]
def fs485 : Fin 5 → H := ![0,16,15,14,10]
def ix485 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb485 : Fin 2 → Fin 3 → U := ![basis287,basis298]
def children485 : Fin 2 → List (List U) := ![out287,out298]
def dd485 : H → ℕ := ![1,15,10,10,10,10,15,15,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du485 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![5,2,0,4,1],![0,0,1,1,0],![0,0,1,1,0],![0,0,1,1,2],![0,0,1,1,0],![5,2,0,1,1],![5,2,0,1,1],![10,0,1,3,2],![0,0,1,1,0],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,1,0],![0,0,1,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![5,1,0,1,0],![5,0,0,1,0],![5,0,0,1,1],![0,0,0,0,0],![0,0,0,0,0]]
def kd485 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,1,3,1]]
def ka485 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,0],![1,1,1,0]]
def ku485 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]],![![0,0,0],![0,-1,1],![3,-1,0],![1,0,0]]]
def out485 : List (List U) := output (11 : U) children485
theorem cover485 (w : X → ℝ) (hw : w ∈ space vertices basis485) (hv : good w) : Located chart out485 w := by
  apply W160IntegerNode.internal vertices rows basis485 (11 : U) fs485 ix485 cb485 children485 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd485 du485 (by decide +kernel) kd485 ka485 ku485 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover287
  · exact cover298

def basis486 : Fin 4 → U := ![11,20,28,63]
def fs486 : Fin 5 → H := ![0,16,5,13,10]
def ix486 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb486 : Fin 2 → Fin 3 → U := ![basis289,basis299]
def children486 : Fin 2 → List (List U) := ![out289,out299]
def dd486 : H → ℕ := ![1,15,5,5,5,1,15,15,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du486 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![5,2,0,2,1],![0,0,5,1,0],![0,0,5,1,0],![0,0,5,1,1],![0,0,1,0,0],![5,2,0,2,1],![5,2,0,2,1],![5,0,5,1,1],![0,0,5,1,0],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,1,1],![0,0,0,1,0],![0,0,0,0,0],![0,0,10,1,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![5,1,0,1,0],![5,0,0,0,0],![5,0,0,1,1],![0,0,0,0,0],![0,0,0,0,0]]
def kd486 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,2,1,1]]
def ka486 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,0],![1,1,1,0]]
def ku486 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]],![![0,0,0],![2,-1,0],![0,-1,1],![1,0,0]]]
def out486 : List (List U) := output (11 : U) children486
theorem cover486 (w : X → ℝ) (hw : w ∈ space vertices basis486) (hv : good w) : Located chart out486 w := by
  apply W160IntegerNode.internal vertices rows basis486 (11 : U) fs486 ix486 cb486 children486 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd486 du486 (by decide +kernel) kd486 ka486 ku486 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover289
  · exact cover299

def basis487 : Fin 4 → U := ![33,49,63,77]
def fs487 : Fin 5 → H := ![16,15,5,12,14]
def ix487 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb487 : Fin 1 → Fin 3 → U := ![basis261]
def children487 : Fin 1 → List (List U) := ![out261]
def dd487 : H → ℕ := ![5,10,10,10,10,1,10,10,5,10,1,1,1,1,1,1,1,1,1,2,1,2,1,1]
def du487 : H → Fin 5 → ℕ := ![![1,1,5,0,0],![2,1,0,1,3],![0,1,0,1,1],![0,1,0,1,1],![0,1,0,1,1],![0,0,1,0,0],![2,1,0,1,1],![2,1,0,1,1],![1,2,0,0,2],![0,1,0,1,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,1,0],![0,0,0,0,1],![0,1,0,0,0],![1,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![4,3,0,1,3],![1,1,5,0,1],![2,3,0,1,3],![0,0,0,0,0],![0,0,0,0,0]]
def kd487 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka487 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku487 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out487 : List (List U) := output (77 : U) children487
theorem cover487 (w : X → ℝ) (hw : w ∈ space vertices basis487) (hv : good w) : Located chart out487 w := by
  apply W160IntegerNode.internal vertices rows basis487 (77 : U) fs487 ix487 cb487 children487 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd487 du487 (by decide +kernel) kd487 ka487 ku487 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover261

def basis488 : Fin 4 → U := ![1,30,64,69]
def fs488 : Fin 5 → H := ![1,16,2,10,23]
def ix488 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb488 : Fin 2 → Fin 3 → U := ![basis297,basis300]
def children488 : Fin 2 → List (List U) := ![out297,out300]
def dd488 : H → ℕ := ![5,1,1,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du488 : H → Fin 5 → ℕ := ![![0,1,15,0,0],![1,0,0,0,0],![0,0,1,0,0],![0,0,5,0,1],![0,0,5,0,1],![0,0,5,1,0],![5,0,0,1,0],![0,1,5,0,0],![5,0,15,1,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,1,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,10,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![5,1,10,0,0],![0,1,15,0,0],![5,0,10,0,1],![0,0,0,0,0],![0,0,0,0,1]]
def kd488 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,3],![1,1,1,1]]
def ka488 : Fin 2 → Fin 4 → ℤ := ![![1,0,1,1],![1,1,0,0]]
def ku488 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![-1,0,1],![-1,3,0]],![![0,0,0],![0,-3,3],![1,0,0],![0,1,0]]]
def out488 : List (List U) := output (1 : U) children488
theorem cover488 (w : X → ℝ) (hw : w ∈ space vertices basis488) (hv : good w) : Located chart out488 w := by
  apply W160IntegerNode.internal vertices rows basis488 (1 : U) fs488 ix488 cb488 children488 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd488 du488 (by decide +kernel) kd488 ka488 ku488 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover297
  · exact cover300

def basis489 : Fin 4 → U := ![0,11,28,42]
def fs489 : Fin 7 → H := ![0,19,1,16,2,11,12]
def ix489 : Fin 7 → Fin 3 := ![0,0,0,0,0,1,2]
def cb489 : Fin 3 → Fin 3 → U := ![basis262,basis296,basis300]
def children489 : Fin 3 → List (List U) := ![out262,out296,out300]
def dd489 : H → ℕ := ![1,1,1,1,5,5,15,15,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du489 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,1,0,0],![0,0,0,0,5,0,1],![0,0,0,0,5,1,0],![5,0,0,2,0,0,1],![5,0,0,2,0,0,1],![5,0,0,0,5,0,1],![0,0,0,0,1,0,0],![0,0,0,0,0,1,1],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,10,0,0],![0,0,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0],![5,0,0,0,0,0,0],![0,0,5,0,10,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
def kd489 : Fin 3 → Fin 4 → ℕ := ![![1,1,2,1],![1,1,1,3],![1,1,1,3]]
def ka489 : Fin 3 → Fin 4 → ℤ := ![![1,0,2,0],![1,0,0,1],![1,1,1,2]]
def ku489 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![6,-9,3],![0,1,0]],![![0,0,0],![1,0,0],![0,1,0],![2,-1,1]],![![0,0,0],![-1,0,1],![0,-3,3],![-2,3,0]]]
def out489 : List (List U) := output (0 : U) children489
theorem cover489 (w : X → ℝ) (hw : w ∈ space vertices basis489) (hv : good w) : Located chart out489 w := by
  apply W160IntegerNode.internal vertices rows basis489 (0 : U) fs489 ix489 cb489 children489 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd489 du489 (by decide +kernel) kd489 ka489 ku489 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover262
  · exact cover296
  · exact cover300

def basis490 : Fin 4 → U := ![40,49,64,69]
def fs490 : Fin 5 → H := ![1,16,15,10,14]
def ix490 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb490 : Fin 2 → Fin 3 → U := ![basis298,basis300]
def children490 : Fin 2 → List (List U) := ![out298,out300]
def dd490 : H → ℕ := ![15,1,10,10,10,10,15,15,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du490 : H → Fin 5 → ℕ := ![![5,2,4,1,0],![1,0,0,0,0],![0,0,1,0,1],![0,0,1,0,1],![0,0,1,0,1],![0,0,1,2,1],![5,2,1,1,0],![5,2,1,1,0],![10,0,3,2,1],![0,0,1,0,1],![0,0,0,1,0],![0,0,0,1,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,1],![0,0,1,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![5,1,1,0,0],![5,0,1,1,0],![5,0,1,0,0],![0,0,0,0,0],![0,0,0,0,0]]
def kd490 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,3],![1,1,1,1]]
def ka490 : Fin 2 → Fin 4 → ℤ := ![![1,0,1,1],![1,1,0,0]]
def ku490 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![-1,0,1],![-1,3,0]],![![0,0,0],![0,-3,3],![1,0,0],![0,1,0]]]
def out490 : List (List U) := output (40 : U) children490
theorem cover490 (w : X → ℝ) (hw : w ∈ space vertices basis490) (hv : good w) : Located chart out490 w := by
  apply W160IntegerNode.internal vertices rows basis490 (40 : U) fs490 ix490 cb490 children490 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd490 du490 (by decide +kernel) kd490 ka490 ku490 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover298
  · exact cover300

def basis491 : Fin 4 → U := ![49,62,71,77]
def fs491 : Fin 5 → H := ![16,15,4,11,14]
def ix491 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb491 : Fin 1 → Fin 3 → U := ![basis264]
def children491 : Fin 1 → List (List U) := ![out264]
def dd491 : H → ℕ := ![10,5,10,10,1,10,10,10,5,10,1,1,1,1,1,1,1,1,1,2,2,1,1,1]
def du491 : H → Fin 5 → ℕ := ![![2,3,0,1,1],![1,0,5,0,1],![0,1,0,1,1],![0,1,0,1,1],![0,0,1,0,0],![0,1,0,1,1],![2,1,0,1,1],![2,1,0,1,1],![1,2,0,0,2],![0,1,0,1,1],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,1],![0,1,0,0,0],![1,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![4,3,0,1,3],![2,3,0,1,3],![1,1,5,0,1],![0,0,0,0,0],![0,0,0,0,0]]
def kd491 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka491 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku491 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out491 : List (List U) := output (77 : U) children491
theorem cover491 (w : X → ℝ) (hw : w ∈ space vertices basis491) (hv : good w) : Located chart out491 w := by
  apply W160IntegerNode.internal vertices rows basis491 (77 : U) fs491 ix491 cb491 children491 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd491 du491 (by decide +kernel) kd491 ka491 ku491 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover264

def basis492 : Fin 4 → U := ![64,69,71,75]
def fs492 : Fin 5 → H := ![1,16,4,13,10]
def ix492 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb492 : Fin 1 → Fin 3 → U := ![basis300]
def children492 : Fin 1 → List (List U) := ![out300]
def dd492 : H → ℕ := ![5,1,5,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du492 : H → Fin 5 → ℕ := ![![5,0,10,2,1],![1,0,0,0,0],![0,0,5,1,0],![0,0,5,1,0],![0,0,1,0,0],![0,0,5,1,1],![5,0,0,1,1],![5,0,0,1,1],![5,0,15,2,1],![0,0,5,1,0],![0,0,0,0,1],![0,0,0,1,1],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,0],![0,0,10,1,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![10,0,5,2,1],![5,0,10,2,1],![5,0,10,1,0],![0,0,0,0,0],![0,0,0,0,0]]
def kd492 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka492 : Fin 1 → Fin 4 → ℤ := ![![0,0,1,0]]
def ku492 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,0],![0,0,1]]]
def out492 : List (List U) := output (71 : U) children492
theorem cover492 (w : X → ℝ) (hw : w ∈ space vertices basis492) (hv : good w) : Located chart out492 w := by
  apply W160IntegerNode.internal vertices rows basis492 (71 : U) fs492 ix492 cb492 children492 1 (![0,0,1,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd492 du492 (by decide +kernel) kd492 ka492 ku492 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover300

def basis493 : Fin 4 → U := ![15,24,35,63]
def fs493 : Fin 7 → H := ![0,21,16,5,3,18,12]
def ix493 : Fin 7 → Fin 3 := ![0,0,0,0,0,1,2]
def cb493 : Fin 3 → Fin 3 → U := ![basis265,basis299,basis301]
def children493 : Fin 3 → List (List U) := ![out265,out299,out301]
def dd493 : H → ℕ := ![1,15,5,1,1,1,15,15,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du493 : H → Fin 7 → ℕ := ![![1,0,0,0,0,0,0],![0,1,2,0,0,0,1],![0,0,0,5,0,0,1],![0,0,0,0,1,0,0],![0,0,0,0,1,0,0],![0,0,0,1,0,0,0],![0,1,2,0,0,0,1],![0,1,2,0,0,0,1],![1,0,0,0,1,0,0],![0,0,0,5,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,5,5,0,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,0],![0,1,1,0,0,0,0],![5,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
def kd493 : Fin 3 → Fin 4 → ℕ := ![![1,1,1,1],![1,2,1,1],![1,2,1,2]]
def ka493 : Fin 3 → Fin 4 → ℤ := ![![0,0,1,0],![1,1,1,0],![1,2,1,1]]
def ku493 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,0],![0,0,1]],![![0,1,-1],![2,0,-1],![0,0,0],![1,0,0]],![![0,1,-1],![-1,3,-2],![0,0,0],![-1,3,-1]]]
def out493 : List (List U) := output (35 : U) children493
theorem cover493 (w : X → ℝ) (hw : w ∈ space vertices basis493) (hv : good w) : Located chart out493 w := by
  apply W160IntegerNode.internal vertices rows basis493 (35 : U) fs493 ix493 cb493 children493 1 (![0,0,1,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd493 du493 (by decide +kernel) kd493 ka493 ku493 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover265
  · exact cover299
  · exact cover301

def basis494 : Fin 4 → U := ![5,11,28,73]
def fs494 : Fin 5 → H := ![0,16,3,22,10]
def ix494 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb494 : Fin 2 → Fin 3 → U := ![basis296,basis302]
def children494 : Fin 2 → List (List U) := ![out296,out302]
def dd494 : H → ℕ := ![1,5,5,1,5,5,5,15,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du494 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,1,5,0,0],![0,0,5,1,0],![0,0,1,0,0],![0,0,5,0,1],![0,0,5,1,0],![0,1,5,0,0],![5,2,0,2,1],![5,0,5,0,1],![0,0,1,0,0],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,10,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![5,1,0,0,0],![5,0,0,1,0],![0,1,15,0,0],![0,0,0,1,0],![0,0,0,0,0]]
def kd494 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,1,1,1]]
def ka494 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,1],![1,1,1,0]]
def ku494 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![-1,0,1]],![![0,0,0],![-1,1,0],![-1,0,1],![1,0,0]]]
def out494 : List (List U) := output (5 : U) children494
theorem cover494 (w : X → ℝ) (hw : w ∈ space vertices basis494) (hv : good w) : Located chart out494 w := by
  apply W160IntegerNode.internal vertices rows basis494 (5 : U) fs494 ix494 cb494 children494 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd494 du494 (by decide +kernel) kd494 ka494 ku494 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover296
  · exact cover302

def basis495 : Fin 4 → U := ![49,73,75,77]
def out495 : List (List U) := [List.ofFn basis495]
theorem cover495 (w : X → ℝ) (hw : w ∈ space vertices basis495) (hv : good w) : Located chart out495 w :=
  terminal vertices rows basis495 (![14,22,15,16] : Fin 4 → H) (by decide +kernel) w hw hv

def basis496 : Fin 4 → U := ![25,63,73,77]
def fs496 : Fin 5 → H := ![16,5,15,22,12]
def ix496 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb496 : Fin 1 → Fin 3 → U := ![basis267]
def children496 : Fin 1 → List (List U) := ![out267]
def dd496 : H → ℕ := ![5,10,5,10,10,1,10,5,10,10,1,1,1,1,1,1,1,1,1,1,2,2,1,1]
def du496 : H → Fin 5 → ℕ := ![![1,5,1,0,0],![2,0,1,0,1],![0,5,0,0,1],![0,0,1,0,1],![0,0,1,0,1],![0,1,0,0,0],![2,0,1,0,1],![1,5,0,0,1],![2,10,3,0,1],![0,0,1,0,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,1,0,0],![1,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![2,5,1,0,1],![2,20,1,0,1],![2,0,3,0,1],![0,0,0,1,0],![0,0,0,0,0]]
def kd496 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka496 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku496 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out496 : List (List U) := output (77 : U) children496
theorem cover496 (w : X → ℝ) (hw : w ∈ space vertices basis496) (hv : good w) : Located chart out496 w := by
  apply W160IntegerNode.internal vertices rows basis496 (77 : U) fs496 ix496 cb496 children496 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd496 du496 (by decide +kernel) kd496 ka496 ku496 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover267

def basis497 : Fin 4 → U := ![64,69,73,75]
def fs497 : Fin 5 → H := ![1,16,3,22,10]
def ix497 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb497 : Fin 1 → Fin 3 → U := ![basis300]
def children497 : Fin 1 → List (List U) := ![out300]
def dd497 : H → ℕ := ![5,1,5,1,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du497 : H → Fin 5 → ℕ := ![![5,0,10,1,1],![1,0,0,0,0],![0,0,5,1,0],![0,0,1,0,0],![0,0,1,0,0],![0,0,5,1,1],![5,0,0,0,1],![5,0,0,1,1],![5,0,15,1,1],![0,0,1,0,0],![0,0,0,0,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,10,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![10,0,5,1,1],![5,0,10,2,1],![5,0,10,0,0],![0,0,0,1,0],![0,0,0,0,0]]
def kd497 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka497 : Fin 1 → Fin 4 → ℤ := ![![0,0,1,0]]
def ku497 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,0],![0,0,1]]]
def out497 : List (List U) := output (73 : U) children497
theorem cover497 (w : X → ℝ) (hw : w ∈ space vertices basis497) (hv : good w) : Located chart out497 w := by
  apply W160IntegerNode.internal vertices rows basis497 (73 : U) fs497 ix497 cb497 children497 1 (![0,0,1,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd497 du497 (by decide +kernel) kd497 ka497 ku497 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover300

def basis498 : Fin 4 → U := ![72,73,75,77]
def out498 : List (List U) := [List.ofFn basis498]
theorem cover498 (w : X → ℝ) (hw : w ∈ space vertices basis498) (hv : good w) : Located chart out498 w :=
  terminal vertices rows basis498 (![18,22,3,16] : Fin 4 → H) (by decide +kernel) w hw hv

def basis499 : Fin 4 → U := ![36,37,76,77]
def out499 : List (List U) := [List.ofFn basis499]
theorem cover499 (w : X → ℝ) (hw : w ∈ space vertices basis499) (hv : good w) : Located chart out499 w :=
  terminal vertices rows basis499 (![14,23,17,21] : Fin 4 → H) (by decide +kernel) w hw hv

def basis500 : Fin 4 → U := ![36,55,62,66]
def fs500 : Fin 6 → H := ![16,21,17,18,3,2]
def ix500 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb500 : Fin 2 → Fin 3 → U := ![basis293,basis305]
def children500 : Fin 2 → List (List U) := ![out293,out305]
def dd500 : H → ℕ := ![10,5,1,1,1,1,10,10,5,5,1,1,1,1,1,1,1,1,1,2,1,1,1,1]
def du500 : H → Fin 6 → ℕ := ![![1,1,0,0,5,0],![0,1,0,1,0,0],![0,0,0,0,0,1],![0,0,0,0,1,0],![0,0,0,0,0,0],![0,0,0,0,0,1],![1,1,0,0,5,0],![1,1,0,0,5,0],![0,1,0,0,0,5],![0,0,1,0,0,5],![0,0,0,0,0,0],![0,0,0,0,5,0],![0,0,0,0,0,0],![0,0,0,0,5,0],![0,0,0,0,0,5],![0,0,0,0,0,0],![1,0,0,0,0,0],![0,0,1,0,0,0],![0,0,0,1,0,0],![1,3,0,0,5,0],![0,1,0,0,0,5],![0,1,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0]]
def kd500 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,2,2,1]]
def ka500 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,0],![1,1,1,0]]
def ku500 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]],![![0,0,0],![2,-1,0],![1,-1,1],![1,0,0]]]
def out500 : List (List U) := output (36 : U) children500
theorem cover500 (w : X → ℝ) (hw : w ∈ space vertices basis500) (hv : good w) : Located chart out500 w := by
  apply W160IntegerNode.internal vertices rows basis500 (36 : U) fs500 ix500 cb500 children500 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd500 du500 (by decide +kernel) kd500 ka500 ku500 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover293
  · exact cover305

end W160ConcreteFan
