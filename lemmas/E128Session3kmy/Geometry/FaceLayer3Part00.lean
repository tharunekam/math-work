import FaceLayer2
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace W160ConcreteFan
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode
def basis307 : Fin 4 → U := ![2,5,6,7]
def out307 : List (List U) := [List.ofFn basis307]
theorem cover307 (w : X → ℝ) (hw : w ∈ space vertices basis307) (hv : good w) : Located chart out307 w :=
  terminal vertices rows basis307 (![14,22,15,19] : Fin 4 → H) (by decide +kernel) w hw hv

def basis308 : Fin 4 → U := ![3,5,6,7]
def out308 : List (List U) := [List.ofFn basis308]
theorem cover308 (w : X → ℝ) (hw : w ∈ space vertices basis308) (hv : good w) : Located chart out308 w :=
  terminal vertices rows basis308 (![21,20,18,19] : Fin 4 → H) (by decide +kernel) w hw hv

def basis309 : Fin 4 → U := ![2,4,5,6]
def fs309 : Fin 5 → H := ![22,17,15,20,14]
def ix309 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb309 : Fin 1 → Fin 3 → U := ![basis129]
def children309 : Fin 1 → List (List U) := ![out129]
def dd309 : H → ℕ := ![1,1,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du309 : H → Fin 5 → ℕ := ![![0,0,0,0,0],![0,0,0,0,0],![1,0,2,0,1],![0,1,1,0,1],![1,0,1,0,1],![0,0,1,1,1],![0,0,1,0,1],![1,0,1,0,1],![0,0,1,1,1],![0,1,2,0,1],![0,0,1,1,1],![0,0,1,0,2],![1,0,2,0,1],![0,1,2,0,1],![0,0,0,0,1],![0,0,1,0,0],![0,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,0],![1,0,0,0,0],![0,0,0,0,0]]
def kd309 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka309 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku309 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out309 : List (List U) := output (6 : U) children309
theorem cover309 (w : X → ℝ) (hw : w ∈ space vertices basis309) (hv : good w) : Located chart out309 w := by
  apply W160IntegerNode.internal vertices rows basis309 (6 : U) fs309 ix309 cb309 children309 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd309 du309 (by decide +kernel) kd309 ka309 ku309 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover129

def basis310 : Fin 4 → U := ![2,4,5,7]
def fs310 : Fin 5 → H := ![22,17,19,20,14]
def ix310 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb310 : Fin 1 → Fin 3 → U := ![basis129]
def children310 : Fin 1 → List (List U) := ![out129]
def dd310 : H → ℕ := ![1,1,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du310 : H → Fin 5 → ℕ := ![![0,0,0,0,0],![0,0,0,0,0],![1,0,1,0,1],![0,1,1,0,1],![1,0,0,0,1],![0,0,0,1,1],![0,0,1,0,1],![1,0,1,0,1],![0,0,0,1,1],![0,1,1,0,1],![0,0,0,1,1],![0,0,1,0,2],![1,0,1,0,1],![0,1,2,0,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,0],![1,0,0,0,0],![0,0,0,0,0]]
def kd310 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka310 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku310 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out310 : List (List U) := output (7 : U) children310
theorem cover310 (w : X → ℝ) (hw : w ∈ space vertices basis310) (hv : good w) : Located chart out310 w := by
  apply W160IntegerNode.internal vertices rows basis310 (7 : U) fs310 ix310 cb310 children310 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd310 du310 (by decide +kernel) kd310 ka310 ku310 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover129

def basis311 : Fin 4 → U := ![1,3,6,11]
def fs311 : Fin 8 → H := ![1,18,21,23,13,10,7,11]
def ix311 : Fin 8 → Fin 4 := ![0,0,0,1,0,2,0,3]
def cb311 : Fin 4 → Fin 3 → U := ![basis131,basis132,basis136,basis138]
def children311 : Fin 4 → List (List U) := ![out131,out132,out136,out138]
def dd311 : H → ℕ := ![1,1,5,5,5,5,5,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du311 : H → Fin 8 → ℕ := ![![0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,0],![5,0,0,0,1,0,0,0],![5,0,0,0,0,0,0,1],![5,0,0,0,0,1,0,0],![5,0,0,0,0,0,0,1],![5,0,0,0,0,0,0,1],![0,0,0,0,0,0,1,0],![5,0,0,0,0,1,0,0],![5,0,0,0,1,0,0,0],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,1],![5,0,0,0,0,0,10,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0],![5,0,0,0,0,0,5,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0]]
def kd311 : Fin 4 → Fin 4 → ℕ := ![![1,2,1,1],![1,1,1,1],![1,2,2,1],![1,2,2,1]]
def ka311 : Fin 4 → Fin 4 → ℤ := ![![1,1,0,1],![1,0,0,0],![1,2,1,1],![1,1,1,0]]
def ku311 : Fin 4 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![2,-1,0],![1,0,0],![0,-1,1]],![![0,0,0],![1,0,0],![0,1,0],![0,0,1]],![![0,0,0],![-1,3,-2],![0,3,-2],![-1,1,0]],![![0,0,0],![2,1,-2],![1,2,-2],![1,0,0]]]
def out311 : List (List U) := output (1 : U) children311
theorem cover311 (w : X → ℝ) (hw : w ∈ space vertices basis311) (hv : good w) : Located chart out311 w := by
  apply W160IntegerNode.internal vertices rows basis311 (1 : U) fs311 ix311 cb311 children311 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd311 du311 (by decide +kernel) kd311 ka311 ku311 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover131
  · exact cover132
  · exact cover136
  · exact cover138

def basis312 : Fin 4 → U := ![9,11,13,15]
def fs312 : Fin 7 → H := ![18,23,15,13,17,10,7]
def ix312 : Fin 7 → Fin 3 := ![0,0,0,0,1,0,2]
def cb312 : Fin 3 → Fin 3 → U := ![basis133,basis138,basis139]
def children312 : Fin 3 → List (List U) := ![out133,out138,out139]
def dd312 : H → ℕ := ![1,15,5,15,15,15,15,1,15,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du312 : H → Fin 7 → ℕ := ![![0,0,0,0,0,0,0],![1,1,0,0,0,1,0],![1,0,0,0,0,0,5],![1,1,0,0,3,1,0],![1,1,0,0,3,4,0],![1,1,0,0,0,1,0],![1,1,0,0,0,1,0],![0,0,0,0,0,0,1],![1,1,0,0,0,4,0],![1,0,0,0,0,0,5],![0,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,1,0,0,0,5],![0,0,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,1,0,0],![1,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,1,0,0,0,1,0],![0,0,0,0,1,0,0],![0,1,0,0,0,0,0]]
def kd312 : Fin 3 → Fin 4 → ℕ := ![![1,1,1,2],![1,1,3,1],![1,3,3,3]]
def ka312 : Fin 3 → Fin 4 → ℤ := ![![1,0,0,2],![1,0,2,0],![1,1,1,1]]
def ku312 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![-1,-3,4]],![![0,0,0],![1,0,0],![-1,-2,4],![0,1,0]],![![0,0,0],![6,-2,-2],![2,2,-2],![0,-2,4]]]
def out312 : List (List U) := output (9 : U) children312
theorem cover312 (w : X → ℝ) (hw : w ∈ space vertices basis312) (hv : good w) : Located chart out312 w := by
  apply W160IntegerNode.internal vertices rows basis312 (9 : U) fs312 ix312 cb312 children312 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd312 du312 (by decide +kernel) kd312 ka312 ku312 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover133
  · exact cover138
  · exact cover139

def basis313 : Fin 4 → U := ![1,7,8,30]
def out313 : List (List U) := [List.ofFn basis313]
theorem cover313 (w : X → ℝ) (hw : w ∈ space vertices basis313) (hv : good w) : Located chart out313 w :=
  terminal vertices rows basis313 (![10,7,18,1] : Fin 4 → H) (by decide +kernel) w hw hv

def basis314 : Fin 4 → U := ![1,11,21,30]
def out314 : List (List U) := [List.ofFn basis314]
theorem cover314 (w : X → ℝ) (hw : w ∈ space vertices basis314) (hv : good w) : Located chart out314 w :=
  terminal vertices rows basis314 (![11,7,18,19] : Fin 4 → H) (by decide +kernel) w hw hv

def basis315 : Fin 4 → U := ![1,8,21,30]
def fs315 : Fin 5 → H := ![19,12,13,10,11]
def ix315 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb315 : Fin 1 → Fin 3 → U := ![basis137]
def children315 : Fin 1 → List (List U) := ![out137]
def dd315 : H → ℕ := ![1,5,5,5,5,5,5,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du315 : H → Fin 5 → ℕ := ![![0,0,0,0,0],![1,1,0,0,0],![0,1,1,0,0],![1,1,0,0,1],![1,1,0,1,0],![0,1,0,0,1],![1,1,0,0,1],![0,0,0,0,0],![1,1,0,1,0],![0,1,1,0,0],![0,0,0,1,0],![0,0,0,0,1],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,1,1,0,0],![1,0,0,0,0],![0,0,0,0,0],![2,1,0,1,0],![0,0,0,0,0],![1,1,0,0,1]]
def kd315 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka315 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku315 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out315 : List (List U) := output (30 : U) children315
theorem cover315 (w : X → ℝ) (hw : w ∈ space vertices basis315) (hv : good w) : Located chart out315 w := by
  apply W160IntegerNode.internal vertices rows basis315 (30 : U) fs315 ix315 cb315 children315 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd315 du315 (by decide +kernel) kd315 ka315 ku315 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover137

def basis316 : Fin 4 → U := ![11,15,20,21]
def fs316 : Fin 7 → H := ![23,19,18,13,5,7,10]
def ix316 : Fin 7 → Fin 2 := ![0,1,0,0,0,0,0]
def cb316 : Fin 2 → Fin 3 → U := ![basis135,basis138]
def children316 : Fin 2 → List (List U) := ![out135,out138]
def dd316 : H → ℕ := ![1,5,5,5,5,1,5,1,5,5,1,1,2,1,1,2,1,1,1,1,1,1,1,1]
def du316 : H → Fin 7 → ℕ := ![![0,0,0,0,0,0,0],![1,0,0,0,0,5,0],![0,0,1,0,0,5,0],![1,0,0,0,0,5,0],![1,0,0,0,0,5,1],![0,0,0,0,1,0,0],![1,0,0,0,0,5,0],![0,0,0,0,0,1,0],![1,0,0,0,0,5,1],![0,0,1,0,0,5,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,1,0,0,15,1],![0,0,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,1,0,0,5,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,1,0,0,0,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,1],![0,0,0,0,0,0,0],![1,0,0,0,0,0,0]]
def kd316 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,2],![1,1,2,1]]
def ka316 : Fin 2 → Fin 4 → ℤ := ![![0,0,0,1],![0,0,1,0]]
def ku316 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![2,1,-2]],![![1,0,0],![0,1,0],![2,1,-2],![0,0,1]]]
def out316 : List (List U) := output (30 : U) children316
theorem cover316 (w : X → ℝ) (hw : w ∈ space vertices basis316) (hv : good w) : Located chart out316 w := by
  apply W160IntegerNode.internal vertices rows basis316 (30 : U) fs316 ix316 cb316 children316 1 (![-2,-1,2,2] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd316 du316 (by decide +kernel) kd316 ka316 ku316 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover135
  · exact cover138

def basis317 : Fin 4 → U := ![0,6,7,15]
def fs317 : Fin 7 → H := ![1,16,19,15,10,3,11]
def ix317 : Fin 7 → Fin 3 := ![0,0,0,0,1,0,2]
def cb317 : Fin 3 → Fin 3 → U := ![basis130,basis141,basis143]
def children317 : Fin 3 → List (List U) := ![out130,out141,out143]
def dd317 : H → ℕ := ![1,1,5,1,10,10,5,5,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du317 : H → Fin 7 → ℕ := ![![0,0,0,0,0,0,0],![1,0,0,0,0,0,0],![5,0,0,1,0,5,0],![0,0,0,0,0,1,0],![0,0,0,1,1,0,0],![0,0,0,1,1,0,0],![5,0,0,0,0,0,1],![5,0,0,0,0,0,1],![0,0,0,1,1,0,0],![5,0,0,1,0,5,0],![0,0,0,0,1,0,0],![0,0,0,0,0,0,1],![5,0,0,1,0,0,1],![5,0,0,0,0,10,0],![0,0,0,0,0,0,0],![0,0,0,1,0,0,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![5,0,0,1,0,0,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]
def kd317 : Fin 3 → Fin 4 → ℕ := ![![1,1,1,1],![1,4,1,1],![1,2,1,1]]
def ka317 : Fin 3 → Fin 4 → ℤ := ![![1,0,0,0],![1,1,0,0],![1,1,1,0]]
def ku317 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]],![![0,0,0],![1,3,-1],![1,0,0],![0,1,0]],![![0,0,0],![3,-2,0],![3,-4,1],![1,0,0]]]
def out317 : List (List U) := output (0 : U) children317
theorem cover317 (w : X → ℝ) (hw : w ∈ space vertices basis317) (hv : good w) : Located chart out317 w := by
  apply W160IntegerNode.internal vertices rows basis317 (0 : U) fs317 ix317 cb317 children317 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd317 du317 (by decide +kernel) kd317 ka317 ku317 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover130
  · exact cover141
  · exact cover143

def basis318 : Fin 4 → U := ![0,19,23,35]
def out318 : List (List U) := [List.ofFn basis318]
theorem cover318 (w : X → ℝ) (hw : w ∈ space vertices basis318) (hv : good w) : Located chart out318 w :=
  terminal vertices rows basis318 (![11,17,15,19] : Fin 4 → H) (by decide +kernel) w hw hv

def basis319 : Fin 4 → U := ![11,15,18,20]
def fs319 : Fin 8 → H := ![19,16,13,18,21,10,3,5]
def ix319 : Fin 8 → Fin 4 := ![0,0,0,0,0,1,2,3]
def cb319 : Fin 4 → Fin 3 → U := ![basis143,basis144,basis146,basis147]
def children319 : Fin 4 → List (List U) := ![out143,out144,out146,out147]
def dd319 : H → ℕ := ![1,5,5,1,5,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du319 : H → Fin 8 → ℕ := ![![0,0,0,0,0,0,0,0],![1,0,0,0,0,0,0,5],![0,0,1,0,0,0,0,5],![0,0,0,0,0,0,1,0],![0,0,0,0,1,0,0,5],![0,0,0,0,0,0,0,1],![1,0,0,0,0,0,0,5],![1,0,0,0,0,0,0,5],![0,0,0,0,1,0,0,5],![0,0,1,0,0,0,0,5],![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0],![1,0,0,0,0,0,5,10],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,5,5],![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0]]
def kd319 : Fin 4 → Fin 4 → ℕ := ![![1,1,2,2],![1,1,2,2],![1,1,1,2],![1,1,2,1]]
def ka319 : Fin 4 → Fin 4 → ℤ := ![![1,0,1,2],![1,0,2,1],![1,1,0,3],![1,1,3,0]]
def ku319 : Fin 4 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![-1,2,0],![1,-2,1]],![![0,0,0],![1,0,0],![1,-2,1],![-1,2,0]],![![0,0,0],![-2,2,0],![1,0,0],![-4,2,1]],![![0,0,0],![-2,2,0],![-4,2,1],![1,0,0]]]
def out319 : List (List U) := output (11 : U) children319
theorem cover319 (w : X → ℝ) (hw : w ∈ space vertices basis319) (hv : good w) : Located chart out319 w := by
  apply W160IntegerNode.internal vertices rows basis319 (11 : U) fs319 ix319 cb319 children319 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd319 du319 (by decide +kernel) kd319 ka319 ku319 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover143
  · exact cover144
  · exact cover146
  · exact cover147

def basis320 : Fin 4 → U := ![24,25,30,35]
def out320 : List (List U) := [List.ofFn basis320]
theorem cover320 (w : X → ℝ) (hw : w ∈ space vertices basis320) (hv : good w) : Located chart out320 w :=
  terminal vertices rows basis320 (![15,20,23,16] : Fin 4 → H) (by decide +kernel) w hw hv

def basis321 : Fin 4 → U := ![7,28,30,35]
def out321 : List (List U) := [List.ofFn basis321]
theorem cover321 (w : X → ℝ) (hw : w ∈ space vertices basis321) (hv : good w) : Located chart out321 w :=
  terminal vertices rows basis321 (![11,10,23,18] : Fin 4 → H) (by decide +kernel) w hw hv

def basis322 : Fin 4 → U := ![20,24,28,30]
def fs322 : Fin 5 → H := ![16,18,23,10,15]
def ix322 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb322 : Fin 1 → Fin 3 → U := ![basis147]
def children322 : Fin 1 → List (List U) := ![out147]
def dd322 : H → ℕ := ![1,5,5,5,5,1,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du322 : H → Fin 5 → ℕ := ![![0,0,0,0,0],![1,0,1,0,1],![0,1,0,0,1],![0,0,1,0,1],![0,0,1,1,1],![0,0,0,0,0],![1,0,1,0,1],![1,0,0,0,1],![0,0,1,1,1],![0,1,0,0,1],![0,0,0,1,0],![0,0,0,0,0],![1,0,0,0,2],![0,1,0,0,1],![0,0,0,0,0],![0,0,0,0,1],![1,0,0,0,0],![0,0,0,0,0],![0,1,0,0,0],![1,0,1,0,1],![0,0,0,0,0],![0,0,2,1,1],![0,0,0,0,0],![0,0,1,0,0]]
def kd322 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka322 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku322 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out322 : List (List U) := output (30 : U) children322
theorem cover322 (w : X → ℝ) (hw : w ∈ space vertices basis322) (hv : good w) : Located chart out322 w := by
  apply W160IntegerNode.internal vertices rows basis322 (30 : U) fs322 ix322 cb322 children322 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd322 du322 (by decide +kernel) kd322 ka322 ku322 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover147

def basis323 : Fin 4 → U := ![8,15,26,37]
def out323 : List (List U) := [List.ofFn basis323]
theorem cover323 (w : X → ℝ) (hw : w ∈ space vertices basis323) (hv : good w) : Located chart out323 w :=
  terminal vertices rows basis323 (![11,7,21,16] : Fin 4 → H) (by decide +kernel) w hw hv

def basis324 : Fin 4 → U := ![1,8,21,37]
def fs324 : Fin 5 → H := ![16,12,13,10,11]
def ix324 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb324 : Fin 1 → Fin 3 → U := ![basis137]
def children324 : Fin 1 → List (List U) := ![out137]
def dd324 : H → ℕ := ![1,5,5,5,5,5,5,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du324 : H → Fin 5 → ℕ := ![![0,0,0,0,0],![1,1,0,0,0],![1,1,1,0,0],![0,1,0,0,1],![0,1,0,1,0],![1,1,0,0,1],![1,1,0,0,1],![0,0,0,0,0],![0,1,0,1,0],![1,1,1,0,0],![0,0,0,1,0],![0,0,0,0,1],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,0,0],![0,1,0,0,0],![1,0,0,0,0],![0,0,0,0,0],![2,1,1,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,1,0,1,0],![0,0,0,0,0],![1,1,0,0,1]]
def kd324 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka324 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku324 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out324 : List (List U) := output (37 : U) children324
theorem cover324 (w : X → ℝ) (hw : w ∈ space vertices basis324) (hv : good w) : Located chart out324 w := by
  apply W160IntegerNode.internal vertices rows basis324 (37 : U) fs324 ix324 cb324 children324 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd324 du324 (by decide +kernel) kd324 ka324 ku324 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover137

def basis325 : Fin 4 → U := ![11,15,18,21]
def fs325 : Fin 7 → H := ![23,16,13,21,3,10,7]
def ix325 : Fin 7 → Fin 2 := ![0,1,0,0,0,0,0]
def cb325 : Fin 2 → Fin 3 → U := ![basis134,basis138]
def children325 : Fin 2 → List (List U) := ![out134,out138]
def dd325 : H → ℕ := ![1,5,5,1,15,5,5,1,15,5,1,1,1,1,1,3,1,1,1,1,1,1,1,1]
def du325 : H → Fin 7 → ℕ := ![![0,0,0,0,0,0,0],![1,0,0,0,0,0,5],![1,0,1,0,0,0,5],![0,0,0,0,1,0,0],![0,0,1,2,0,2,0],![1,0,0,0,0,0,5],![1,0,0,0,0,0,5],![0,0,0,0,0,0,1],![0,0,1,2,0,2,0],![1,0,1,0,0,0,5],![0,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,1,0,0,1,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,2,1,0,1,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,0,0,0]]
def kd325 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,2],![1,1,2,1]]
def ka325 : Fin 2 → Fin 4 → ℤ := ![![0,0,0,1],![0,0,1,0]]
def ku325 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![3,0,-2]],![![1,0,0],![0,1,0],![3,0,-2],![0,0,1]]]
def out325 : List (List U) := output (37 : U) children325
theorem cover325 (w : X → ℝ) (hw : w ∈ space vertices basis325) (hv : good w) : Located chart out325 w := by
  apply W160IntegerNode.internal vertices rows basis325 (37 : U) fs325 ix325 cb325 children325 1 (![-3,0,2,2] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd325 du325 (by decide +kernel) kd325 ka325 ku325 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover134
  · exact cover138

def basis326 : Fin 4 → U := ![8,17,27,37]
def out326 : List (List U) := [List.ofFn basis326]
theorem cover326 (w : X → ℝ) (hw : w ∈ space vertices basis326) (hv : good w) : Located chart out326 w :=
  terminal vertices rows basis326 (![11,7,21,16] : Fin 4 → H) (by decide +kernel) w hw hv

def basis327 : Fin 4 → U := ![15,17,26,37]
def fs327 : Fin 5 → H := ![16,21,20,15,7]
def ix327 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb327 : Fin 1 → Fin 3 → U := ![basis140]
def children327 : Fin 1 → List (List U) := ![out140]
def dd327 : H → ℕ := ![1,5,5,5,5,5,5,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du327 : H → Fin 5 → ℕ := ![![0,0,0,0,0],![1,1,0,0,5],![1,2,0,0,20],![0,1,0,0,5],![0,1,0,0,5],![1,1,1,0,5],![1,1,0,0,5],![0,0,0,0,1],![0,1,0,0,5],![1,1,0,1,10],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,1,5],![0,0,0,1,5],![0,0,0,0,0],![0,0,0,1,0],![1,0,0,0,0],![0,0,0,0,0],![2,2,0,0,15],![0,0,0,0,0],![0,0,1,0,0],![0,1,0,0,0],![0,0,1,0,0],![1,1,1,0,0]]
def kd327 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka327 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku327 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out327 : List (List U) := output (37 : U) children327
theorem cover327 (w : X → ℝ) (hw : w ∈ space vertices basis327) (hv : good w) : Located chart out327 w := by
  apply W160IntegerNode.internal vertices rows basis327 (37 : U) fs327 ix327 cb327 children327 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd327 du327 (by decide +kernel) kd327 ka327 ku327 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover140

def basis328 : Fin 4 → U := ![1,8,30,37]
def out328 : List (List U) := [List.ofFn basis328]
theorem cover328 (w : X → ℝ) (hw : w ∈ space vertices basis328) (hv : good w) : Located chart out328 w :=
  terminal vertices rows basis328 (![10,13,19,16] : Fin 4 → H) (by decide +kernel) w hw hv

def basis329 : Fin 4 → U := ![8,26,30,37]
def out329 : List (List U) := [List.ofFn basis329]
theorem cover329 (w : X → ℝ) (hw : w ∈ space vertices basis329) (hv : good w) : Located chart out329 w :=
  terminal vertices rows basis329 (![11,12,19,16] : Fin 4 → H) (by decide +kernel) w hw hv

def basis330 : Fin 4 → U := ![8,27,30,37]
def out330 : List (List U) := [List.ofFn basis330]
theorem cover330 (w : X → ℝ) (hw : w ∈ space vertices basis330) (hv : good w) : Located chart out330 w :=
  terminal vertices rows basis330 (![11,20,19,16] : Fin 4 → H) (by decide +kernel) w hw hv

def basis331 : Fin 4 → U := ![26,27,30,37]
def out331 : List (List U) := [List.ofFn basis331]
theorem cover331 (w : X → ℝ) (hw : w ∈ space vertices basis331) (hv : good w) : Located chart out331 w :=
  terminal vertices rows basis331 (![12,20,19,16] : Fin 4 → H) (by decide +kernel) w hw hv

def basis332 : Fin 4 → U := ![15,23,35,37]
def out332 : List (List U) := [List.ofFn basis332]
theorem cover332 (w : X → ℝ) (hw : w ∈ space vertices basis332) (hv : good w) : Located chart out332 w :=
  terminal vertices rows basis332 (![3,10,19,23] : Fin 4 → H) (by decide +kernel) w hw hv

def basis333 : Fin 4 → U := ![18,23,28,37]
def fs333 : Fin 5 → H := ![23,19,13,21,15]
def ix333 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb333 : Fin 1 → Fin 3 → U := ![basis146]
def children333 : Fin 1 → List (List U) := ![out146]
def dd333 : H → ℕ := ![1,5,5,1,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du333 : H → Fin 5 → ℕ := ![![0,0,0,0,0],![1,1,0,0,1],![1,0,1,0,1],![0,0,0,0,0],![0,0,0,1,1],![1,0,0,0,1],![1,1,0,0,1],![0,1,0,0,1],![0,0,0,1,1],![1,0,1,0,1],![0,0,0,1,1],![0,0,0,0,0],![0,1,0,0,2],![0,0,1,0,0],![0,0,0,0,0],![0,0,0,0,1],![1,1,0,0,1],![0,0,0,0,0],![2,0,1,0,1],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,0],![1,0,0,0,0]]
def kd333 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka333 : Fin 1 → Fin 4 → ℤ := ![![0,0,0,1]]
def ku333 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,1],![0,0,0]]]
def out333 : List (List U) := output (37 : U) children333
theorem cover333 (w : X → ℝ) (hw : w ∈ space vertices basis333) (hv : good w) : Located chart out333 w := by
  apply W160IntegerNode.internal vertices rows basis333 (37 : U) fs333 ix333 cb333 children333 1 (![0,0,0,1] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd333 du333 (by decide +kernel) kd333 ka333 ku333 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover146

def basis334 : Fin 4 → U := ![7,8,30,35]
def fs334 : Fin 5 → H := ![16,5,7,4,11]
def ix334 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb334 : Fin 1 → Fin 3 → U := ![basis151]
def children334 : Fin 1 → List (List U) := ![out151]
def dd334 : H → ℕ := ![1,5,5,5,1,1,5,1,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du334 : H → Fin 5 → ℕ := ![![0,0,0,0,0],![1,0,0,5,0],![1,0,0,0,1],![0,0,0,5,1],![0,0,0,1,0],![0,1,0,0,0],![1,0,0,5,1],![0,0,1,0,0],![0,0,0,1,0],![1,0,0,0,1],![0,0,0,0,0],![0,0,0,0,1],![0,0,5,0,0],![0,0,5,0,1],![0,0,0,0,0],![0,0,0,0,0],![1,0,0,0,0],![0,0,0,0,0],![1,5,0,0,0],![0,0,5,5,0],![0,0,0,0,0],![0,0,0,10,0],![0,0,0,0,0],![0,5,0,5,0]]
def kd334 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka334 : Fin 1 → Fin 4 → ℤ := ![![0,0,1,0]]
def ku334 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,0],![0,0,1]]]
def out334 : List (List U) := output (30 : U) children334
theorem cover334 (w : X → ℝ) (hw : w ∈ space vertices basis334) (hv : good w) : Located chart out334 w := by
  apply W160IntegerNode.internal vertices rows basis334 (30 : U) fs334 ix334 cb334 children334 1 (![0,0,1,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd334 du334 (by decide +kernel) kd334 ka334 ku334 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover151

def basis335 : Fin 4 → U := ![15,24,26,35]
def fs335 : Fin 7 → H := ![16,23,5,19,7,21,15]
def ix335 : Fin 7 → Fin 3 := ![0,0,0,0,1,0,2]
def cb335 : Fin 3 → Fin 3 → U := ![basis148,basis150,basis153]
def children335 : Fin 3 → List (List U) := ![out148,out150,out153]
def dd335 : H → ℕ := ![1,10,5,10,10,1,10,1,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du335 : H → Fin 7 → ℕ := ![![0,0,0,0,0,0,0],![2,0,0,0,0,1,1],![1,0,0,0,0,0,2],![0,0,0,0,0,1,1],![0,0,0,0,0,1,1],![0,0,1,0,0,0,0],![2,0,0,0,0,1,1],![0,0,0,0,1,0,0],![0,0,0,0,0,1,1],![1,0,0,0,0,0,2],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,5,0,1],![0,0,0,0,5,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,1],![1,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,5,0,0,0,1],![0,0,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0]]
def kd335 : Fin 3 → Fin 4 → ℕ := ![![1,1,2,1],![1,2,1,1],![1,4,4,1]]
def ka335 : Fin 3 → Fin 4 → ℤ := ![![1,0,3,0],![1,3,0,3],![1,3,3,0]]
def ku335 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![-2,1,0],![0,0,1]],![![0,0,0],![-2,1,0],![1,0,0],![-4,1,1]],![![0,0,0],![1,1,-1],![1,-1,1],![0,1,0]]]
def out335 : List (List U) := output (15 : U) children335
theorem cover335 (w : X → ℝ) (hw : w ∈ space vertices basis335) (hv : good w) : Located chart out335 w := by
  apply W160IntegerNode.internal vertices rows basis335 (15 : U) fs335 ix335 cb335 children335 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd335 du335 (by decide +kernel) kd335 ka335 ku335 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover148
  · exact cover150
  · exact cover153

def basis336 : Fin 4 → U := ![16,17,25,35]
def fs336 : Fin 7 → H := ![16,23,5,19,7,21,20]
def ix336 : Fin 7 → Fin 3 := ![0,0,0,1,0,2,0]
def cb336 : Fin 3 → Fin 3 → U := ![basis145,basis149,basis152]
def children336 : Fin 3 → List (List U) := ![out145,out149,out152]
def dd336 : H → ℕ := ![1,10,5,10,10,1,10,1,10,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du336 : H → Fin 7 → ℕ := ![![0,0,0,0,0,0,0],![2,0,0,0,0,1,1],![1,0,0,0,0,0,2],![0,0,0,0,0,1,1],![0,0,0,0,0,1,1],![0,0,1,0,0,0,0],![2,0,0,0,0,1,1],![0,0,0,0,1,0,0],![0,0,0,0,0,1,1],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,5,0,0],![0,0,0,0,5,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,5,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,0,0,1],![0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,1,0,0,0,0,0]]
def kd336 : Fin 3 → Fin 4 → ℕ := ![![1,3,1,1],![3,1,1,1],![1,1,8,1]]
def ka336 : Fin 3 → Fin 4 → ℤ := ![![0,2,0,0],![2,0,1,1],![0,0,2,0]]
def ku336 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![9,-8,0],![0,1,0],![0,0,1]],![![9,-8,0],![1,0,0],![3,-3,0],![3,-4,1]],![![1,0,0],![0,1,0],![9,-3,0],![0,0,1]]]
def out336 : List (List U) := output (30 : U) children336
theorem cover336 (w : X → ℝ) (hw : w ∈ space vertices basis336) (hv : good w) : Located chart out336 w := by
  apply W160IntegerNode.internal vertices rows basis336 (30 : U) fs336 ix336 cb336 children336 2 (![-9,3,8,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd336 du336 (by decide +kernel) kd336 ka336 ku336 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover145
  · exact cover149
  · exact cover152

def basis337 : Fin 4 → U := ![28,30,35,37]
def out337 : List (List U) := [List.ofFn basis337]
theorem cover337 (w : X → ℝ) (hw : w ∈ space vertices basis337) (hv : good w) : Located chart out337 w :=
  terminal vertices rows basis337 (![10,3,13,5] : Fin 4 → H) (by decide +kernel) w hw hv

def basis338 : Fin 4 → U := ![9,13,22,38]
def out338 : List (List U) := [List.ofFn basis338]
theorem cover338 (w : X → ℝ) (hw : w ∈ space vertices basis338) (hv : good w) : Located chart out338 w :=
  terminal vertices rows basis338 (![13,10,18,0] : Fin 4 → H) (by decide +kernel) w hw hv

def basis339 : Fin 4 → U := ![5,27,37,39]
def out339 : List (List U) := [List.ofFn basis339]
theorem cover339 (w : X → ℝ) (hw : w ∈ space vertices basis339) (hv : good w) : Located chart out339 w :=
  terminal vertices rows basis339 (![10,21,16,0] : Fin 4 → H) (by decide +kernel) w hw hv

def basis340 : Fin 4 → U := ![2,3,10,40]
def fs340 : Fin 5 → H := ![0,15,14,1,13]
def ix340 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb340 : Fin 2 → Fin 3 → U := ![basis155,basis157]
def children340 : Fin 2 → List (List U) := ![out155,out157]
def dd340 : H → ℕ := ![1,1,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du340 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,0,0,1,0],![5,0,0,5,1],![5,0,0,5,1],![5,1,0,10,1],![10,0,1,5,1],![5,0,0,5,1],![5,0,0,5,1],![20,0,0,20,2],![5,0,0,5,1],![15,0,0,15,2],![5,0,1,0,1],![0,1,0,5,1],![0,0,0,0,1],![0,0,1,0,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![5,0,1,0,0],![0,1,0,5,0],![0,0,0,0,0],![0,0,0,0,0]]
def kd340 : Fin 2 → Fin 4 → ℕ := ![![1,1,3,3],![1,4,1,1]]
def ka340 : Fin 2 → Fin 4 → ℤ := ![![1,0,4,4],![1,4,0,0]]
def ku340 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![-4,3,0],![-4,0,3]],![![0,0,0],![-3,3,0],![1,0,0],![0,0,1]]]
def out340 : List (List U) := output (2 : U) children340
theorem cover340 (w : X → ℝ) (hw : w ∈ space vertices basis340) (hv : good w) : Located chart out340 w := by
  apply W160IntegerNode.internal vertices rows basis340 (2 : U) fs340 ix340 cb340 children340 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd340 du340 (by decide +kernel) kd340 ka340 ku340 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover155
  · exact cover157

def basis341 : Fin 4 → U := ![1,43,44,45]
def out341 : List (List U) := [List.ofFn basis341]
theorem cover341 (w : X → ℝ) (hw : w ∈ space vertices basis341) (hv : good w) : Located chart out341 w :=
  terminal vertices rows basis341 (![10,14,19,22] : Fin 4 → H) (by decide +kernel) w hw hv

def basis342 : Fin 4 → U := ![0,5,37,39]
def fs342 : Fin 6 → H := ![0,11,22,16,1,12]
def ix342 : Fin 6 → Fin 2 := ![0,0,0,0,0,1]
def cb342 : Fin 2 → Fin 3 → U := ![basis154,basis160]
def children342 : Fin 2 → List (List U) := ![out154,out160]
def dd342 : H → ℕ := ![1,1,5,1,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du342 : H → Fin 6 → ℕ := ![![1,0,0,0,0,0],![0,0,0,0,1,0],![5,0,1,0,5,0],![1,0,0,0,0,0],![5,0,0,0,0,1],![20,0,0,0,5,1],![5,0,0,1,0,0],![5,0,0,0,0,1],![10,0,0,0,0,1],![1,0,0,0,1,0],![0,1,0,0,0,1],![0,1,0,0,0,0],![0,0,0,0,0,1],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,1,0,0],![0,0,0,0,0,0],![10,0,0,0,10,0],![0,0,0,0,0,0],![5,0,1,0,0,0],![0,0,0,0,0,0],![0,0,1,0,0,0],![10,0,0,0,5,0]]
def kd342 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,4],![3,1,1,1]]
def ka342 : Fin 2 → Fin 4 → ℤ := ![![0,1,0,3],![3,1,0,0]]
def ku342 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,0,0],![0,1,0],![-3,1,3]],![![1,-4,3],![0,0,0],![1,0,0],![0,1,0]]]
def out342 : List (List U) := output (5 : U) children342
theorem cover342 (w : X → ℝ) (hw : w ∈ space vertices basis342) (hv : good w) : Located chart out342 w := by
  apply W160IntegerNode.internal vertices rows basis342 (5 : U) fs342 ix342 cb342 children342 1 (![0,1,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd342 du342 (by decide +kernel) kd342 ka342 ku342 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover154
  · exact cover160

def basis343 : Fin 4 → U := ![6,7,9,47]
def out343 : List (List U) := [List.ofFn basis343]
theorem cover343 (w : X → ℝ) (hw : w ∈ space vertices basis343) (hv : good w) : Located chart out343 w :=
  terminal vertices rows basis343 (![10,19,22,0] : Fin 4 → H) (by decide +kernel) w hw hv

def basis344 : Fin 4 → U := ![4,6,9,43]
def fs344 : Fin 5 → H := ![0,15,14,22,10]
def ix344 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def cb344 : Fin 1 → Fin 3 → U := ![basis162]
def children344 : Fin 1 → List (List U) := ![out162]
def dd344 : H → ℕ := ![1,1,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du344 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,0,0,0,0],![5,1,0,1,1],![10,0,1,1,1],![5,0,0,1,1],![5,0,0,0,1],![5,0,0,0,1],![5,0,0,1,1],![5,0,0,0,1],![20,0,0,1,2],![0,0,0,0,1],![5,0,1,0,1],![0,1,0,1,1],![15,0,0,1,2],![0,0,1,0,0],![0,1,0,0,0],![0,0,0,0,0],![5,0,1,1,0],![0,1,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,0]]
def kd344 : Fin 1 → Fin 4 → ℕ := ![![1,1,1,1]]
def ka344 : Fin 1 → Fin 4 → ℤ := ![![0,0,1,0]]
def ku344 : Fin 1 → Fin 4 → Fin 3 → ℤ := ![![![1,0,0],![0,1,0],![0,0,0],![0,0,1]]]
def out344 : List (List U) := output (9 : U) children344
theorem cover344 (w : X → ℝ) (hw : w ∈ space vertices basis344) (hv : good w) : Located chart out344 w := by
  apply W160IntegerNode.internal vertices rows basis344 (9 : U) fs344 ix344 cb344 children344 1 (![0,0,1,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd344 du344 (by decide +kernel) kd344 ka344 ku344 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover162

def basis345 : Fin 4 → U := ![4,6,14,43]
def fs345 : Fin 5 → H := ![0,15,14,1,10]
def ix345 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb345 : Fin 2 → Fin 3 → U := ![basis161,basis163]
def children345 : Fin 2 → List (List U) := ![out161,out163]
def dd345 : H → ℕ := ![1,1,5,5,5,5,5,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du345 : H → Fin 5 → ℕ := ![![1,0,0,0,0],![0,0,0,1,0],![5,1,0,10,1],![10,0,1,5,1],![5,0,0,5,1],![5,0,0,5,1],![5,0,0,5,1],![5,0,0,5,1],![5,0,0,5,1],![20,0,0,20,2],![0,0,0,0,1],![5,0,1,0,1],![0,1,0,5,1],![15,0,0,15,2],![0,0,1,0,0],![0,1,0,0,0],![0,0,0,0,0],![5,0,1,0,0],![0,1,0,5,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,0,0]]
def kd345 : Fin 2 → Fin 4 → ℕ := ![![1,1,3,3],![1,4,1,1]]
def ka345 : Fin 2 → Fin 4 → ℤ := ![![1,0,4,4],![1,4,0,0]]
def ku345 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![-4,3,0],![-4,0,3]],![![0,0,0],![-3,3,0],![1,0,0],![0,0,1]]]
def out345 : List (List U) := output (4 : U) children345
theorem cover345 (w : X → ℝ) (hw : w ∈ space vertices basis345) (hv : good w) : Located chart out345 w := by
  apply W160IntegerNode.internal vertices rows basis345 (4 : U) fs345 ix345 cb345 children345 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd345 du345 (by decide +kernel) kd345 ka345 ku345 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover161
  · exact cover163

def basis346 : Fin 4 → U := ![1,40,43,44]
def fs346 : Fin 7 → H := ![19,20,21,14,17,10,4]
def ix346 : Fin 7 → Fin 3 := ![0,0,0,0,0,1,2]
def cb346 : Fin 3 → Fin 3 → U := ![basis167,basis168,basis169]
def children346 : Fin 3 → List (List U) := ![out167,out168,out169]
def dd346 : H → ℕ := ![10,1,10,5,1,10,5,10,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du346 : H → Fin 7 → ℕ := ![![1,0,0,1,0,0,0],![0,0,0,0,0,0,0],![1,0,0,1,0,0,0],![1,0,0,0,1,0,5],![0,0,0,0,0,0,1],![1,0,0,1,0,2,0],![1,0,0,0,0,0,5],![1,0,0,1,0,0,0],![1,0,0,1,0,2,0],![1,0,0,1,2,0,0],![0,0,0,0,0,1,0],![1,0,0,1,0,0,5],![0,0,0,0,0,0,0],![1,0,0,0,1,0,0],![0,0,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,0,0],![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,1,0,0,0,0]]
def kd346 : Fin 3 → Fin 4 → ℕ := ![![1,1,1,3],![1,2,1,1],![1,3,3,3]]
def ka346 : Fin 3 → Fin 4 → ℤ := ![![1,0,0,2],![1,2,0,0],![1,1,1,1]]
def ku346 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![-4,1,4]],![![0,0,0],![-1,-3,4],![1,0,0],![0,1,0]],![![0,0,0],![4,0,-2],![-2,6,-2],![-2,2,2]]]
def out346 : List (List U) := output (1 : U) children346
theorem cover346 (w : X → ℝ) (hw : w ∈ space vertices basis346) (hv : good w) : Located chart out346 w := by
  apply W160IntegerNode.internal vertices rows basis346 (1 : U) fs346 ix346 cb346 children346 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd346 du346 (by decide +kernel) kd346 ka346 ku346 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover167
  · exact cover168
  · exact cover169

def basis347 : Fin 4 → U := ![2,4,5,40]
def fs347 : Fin 8 → H := ![0,17,20,22,13,10,6,12]
def ix347 : Fin 8 → Fin 4 := ![0,0,0,1,0,2,0,3]
def cb347 : Fin 4 → Fin 3 → U := ![basis158,basis159,basis170,basis172]
def children347 : Fin 4 → List (List U) := ![out158,out159,out170,out172]
def dd347 : H → ℕ := ![1,1,5,5,5,5,1,5,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du347 : H → Fin 8 → ℕ := ![![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![5,0,0,0,0,0,0,1],![5,0,0,0,1,0,0,0],![5,0,0,0,0,0,0,1],![5,0,0,0,0,1,0,0],![0,0,0,0,0,0,1,0],![5,0,0,0,0,0,0,1],![5,0,0,0,0,1,0,0],![5,0,0,0,1,0,0,0],![0,0,0,0,0,1,0,0],![5,0,0,0,0,0,10,0],![0,0,0,0,0,0,0,1],![0,0,0,0,1,0,0,0],![5,0,0,0,0,0,5,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0]]
def kd347 : Fin 4 → Fin 4 → ℕ := ![![2,1,1,1],![1,1,1,1],![2,2,1,1],![2,2,1,1]]
def ka347 : Fin 4 → Fin 4 → ℤ := ![![1,0,1,1],![0,0,1,0],![2,1,1,1],![1,1,1,0]]
def ku347 : Fin 4 → Fin 4 → Fin 3 → ℤ := ![![![2,-1,0],![1,0,0],![0,0,0],![0,-1,1]],![![1,0,0],![0,1,0],![0,0,0],![0,0,1]],![![-1,3,-2],![0,3,-2],![0,0,0],![-1,1,0]],![![2,1,-2],![1,2,-2],![0,0,0],![1,0,0]]]
def out347 : List (List U) := output (5 : U) children347
theorem cover347 (w : X → ℝ) (hw : w ∈ space vertices basis347) (hv : good w) : Located chart out347 w := by
  apply W160IntegerNode.internal vertices rows basis347 (5 : U) fs347 ix347 cb347 children347 1 (![0,0,1,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd347 du347 (by decide +kernel) kd347 ka347 ku347 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover158
  · exact cover159
  · exact cover170
  · exact cover172

def basis348 : Fin 4 → U := ![1,40,43,45]
def fs348 : Fin 7 → H := ![22,20,21,14,13,10,6]
def ix348 : Fin 7 → Fin 3 := ![0,0,0,0,0,1,2]
def cb348 : Fin 3 → Fin 3 → U := ![basis172,basis173,basis174]
def children348 : Fin 3 → List (List U) := ![out172,out173,out174]
def dd348 : H → ℕ := ![10,1,10,5,5,10,1,10,10,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def du348 : H → Fin 7 → ℕ := ![![1,0,0,1,0,0,0],![0,0,0,0,0,0,0],![1,0,0,1,0,0,0],![1,0,0,0,1,0,5],![1,0,0,0,0,0,5],![1,0,0,1,0,2,0],![0,0,0,0,0,0,1],![1,0,0,1,0,0,0],![1,0,0,1,0,2,0],![1,0,0,1,2,0,0],![0,0,0,0,0,1,0],![0,0,0,1,0,0,5],![0,0,0,0,0,0,0],![0,0,0,0,1,0,0],![0,0,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,1,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![1,0,0,0,0,0,0],![0,0,1,0,0,0,0]]
def kd348 : Fin 3 → Fin 4 → ℕ := ![![1,1,1,3],![1,2,1,1],![1,3,3,3]]
def ka348 : Fin 3 → Fin 4 → ℤ := ![![1,0,0,2],![1,2,0,0],![1,1,1,1]]
def ku348 : Fin 3 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![-4,1,4]],![![0,0,0],![-1,-3,4],![1,0,0],![0,1,0]],![![0,0,0],![4,0,-2],![-2,6,-2],![-2,2,2]]]
def out348 : List (List U) := output (1 : U) children348
theorem cover348 (w : X → ℝ) (hw : w ∈ space vertices basis348) (hv : good w) : Located chart out348 w := by
  apply W160IntegerNode.internal vertices rows basis348 (1 : U) fs348 ix348 cb348 children348 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd348 du348 (by decide +kernel) kd348 ka348 ku348 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover172
  · exact cover173
  · exact cover174

def basis349 : Fin 4 → U := ![1,40,46,54]
def fs349 : Fin 5 → H := ![17,18,21,14,6]
def ix349 : Fin 5 → Fin 2 := ![0,0,0,0,1]
def cb349 : Fin 2 → Fin 3 → U := ![basis175,basis179]
def children349 : Fin 2 → List (List U) := ![out175,out179]
def dd349 : H → ℕ := ![10,1,10,5,5,10,1,10,10,10,1,1,1,1,1,1,1,1,1,1,2,1,1,1]
def du349 : H → Fin 5 → ℕ := ![![1,1,0,1,0],![0,0,0,0,0],![1,3,0,1,0],![1,0,0,0,5],![1,0,0,0,5],![1,3,0,3,10],![0,0,0,0,1],![1,1,0,1,0],![1,1,0,3,10],![1,1,0,1,0],![0,0,0,1,5],![0,0,0,1,5],![0,0,0,0,0],![0,0,0,0,0],![0,0,0,1,0],![0,0,0,0,0],![0,0,0,0,0],![1,0,0,0,0],![0,1,0,0,0],![0,0,0,0,0],![1,3,0,3,0],![0,0,1,0,0],![1,1,0,0,0],![0,1,1,0,0]]
def kd349 : Fin 2 → Fin 4 → ℕ := ![![1,1,1,1],![1,3,3,1]]
def ka349 : Fin 2 → Fin 4 → ℤ := ![![1,0,0,0],![1,1,1,0]]
def ku349 : Fin 2 → Fin 4 → Fin 3 → ℤ := ![![![0,0,0],![1,0,0],![0,1,0],![0,0,1]],![![0,0,0],![4,-2,0],![0,-2,4],![1,0,0]]]
def out349 : List (List U) := output (1 : U) children349
theorem cover349 (w : X → ℝ) (hw : w ∈ space vertices basis349) (hv : good w) : Located chart out349 w := by
  apply W160IntegerNode.internal vertices rows basis349 (1 : U) fs349 ix349 cb349 children349 1 (![1,0,0,0] : Fin 4 → ℤ) (by decide +kernel) (vertices_ok _) (by decide +kernel)
    dd349 du349 (by decide +kernel) kd349 ka349 ku349 (by decide +kernel) (by decide +kernel) _ w hw hv
  intro j
  fin_cases j
  · exact cover175
  · exact cover179

def basis350 : Fin 4 → U := ![18,19,23,61]
def out350 : List (List U) := [List.ofFn basis350]
theorem cover350 (w : X → ℝ) (hw : w ∈ space vertices basis350) (hv : good w) : Located chart out350 w :=
  terminal vertices rows basis350 (![21,22,13,0] : Fin 4 → H) (by decide +kernel) w hw hv

def basis351 : Fin 4 → U := ![20,24,25,63]
def out351 : List (List U) := [List.ofFn basis351]
theorem cover351 (w : X → ℝ) (hw : w ∈ space vertices basis351) (hv : good w) : Located chart out351 w :=
  terminal vertices rows basis351 (![10,18,22,0] : Fin 4 → H) (by decide +kernel) w hw hv

end W160ConcreteFan
