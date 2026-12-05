import Init

/-! A finite split on the fifteen geometric progression hits. -/
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

namespace Green17Orientation15

def blocks : List (Bool × List (Fin 15)) := [
  (false,[0,1,2]),
  (true,[0,1,2]),
  (false,[0,1,3]),
  (true,[0,1,3]),
  (false,[1,4,6,8]),
  (true,[0,4,5,8]),
  (true,[1,7,8,12]),
  (false,[0,2,8,10]),
  (true,[0,4,6,9]),
  (false,[0,1,7]),
  (true,[1,3,4,10]),
  (true,[0,8,12,13]),
  (false,[1,2,5,12]),
  (false,[0,3,6,10]),
  (false,[1,3,9,12]),
  (true,[0,2,3,12]),
  (false,[0,1,9]),
  (true,[1,4,10,12]),
  (false,[0,4,11,12,13]),
  (false,[1,2,4,10]),
  (true,[1,2,6,11,13]),
  (false,[1,3,6,8]),
  (false,[0,4,6,7,9]),
  (true,[0,1,5]),
  (false,[0,2,3,9,12]),
  (true,[1,3,8,9,11]),
  (true,[0,6,8,9]),
  (true,[0,2,4,10]),
  (false,[0,1,14]),
  (true,[1,2,4,5,6]),
  (true,[1,2,3,7,13]),
  (false,[1,2,4,9]),
  (false,[2,3,5,6,12]),
  (false,[0,2,4,8,14]),
  (true,[1,6,8,9,13]),
  (false,[0,6,7,10,11]),
  (false,[1,3,4,5,13]),
  (false,[0,3,5,8,12]),
  (true,[0,1,6]),
  (true,[0,3,4,7,12]),
  (false,[0,4,8,10,13]),
  (false,[1,6,7,10,12]),
  (true,[1,2,5,10,12]),
  (false,[0,2,7,9,10]),
  (true,[0,5,8,11]),
  (false,[0,1,12]),
  (false,[1,2,3,9]),
  (true,[0,2,5,6,9]),
  (false,[0,3,6,12,14]),
  (false,[1,4,5,9,12]),
  (false,[1,2,6,7,8]),
  (true,[1,5,9,10,11,14]),
  (false,[0,2,4,9,12]),
  (true,[0,2,3,4,7]),
  (true,[2,3,4,7,9,12,14]),
  (false,[1,3,6,11]),
  (false,[0,2,4,8,11]),
  (true,[1,3,4,7,8]),
  (true,[1,2,3,6,10]),
  (true,[0,1,12]),
  (false,[1,3,4,5,8]),
  (true,[0,3,6,10,12]),
  (true,[1,5,6,8,12]),
  (true,[1,2,3,4,9]),
  (false,[1,3,8,9,10]),
  (false,[0,3,5,7,13]),
  (true,[0,3,8,9,10]),
  (false,[0,1,4]),
  (false,[0,3,4,5,8]),
  (false,[0,3,6,11,12]),
  (true,[1,4,6,7,9]),
  (false,[0,4,6,7,11]),
  (false,[1,4,5,8,12]),
  (false,[1,2,7,8,12]),
  (false,[0,5,8,9,10,13]),
  (true,[0,2,3,5,8]),
  (true,[1,2,6,12,13]),
  (true,[1,2,3,10,11]),
  (false,[1,2,8,10,12]),
  (true,[1,2,3,4,5]),
  (true,[0,3,4,7,10]),
  (false,[0,2,4,5,8]),
  (false,[0,3,4,12,13,14]),
  (false,[1,2,5,7,9]),
  (false,[0,4,8,10,12]),
  (true,[0,2,3,5,6,11]),
  (true,[0,2,4,8,11]),
  (false,[0,5,7,9,10,13]),
  (false,[0,3,6,9,12]),
  (false,[1,3,4,8,9]),
  (false,[0,3,4,9,11,12]),
  (false,[1,4,8,9,11,12]),
  (false,[1,2,4,8,13]),
  (false,[1,4,5,6,12]),
  (false,[0,4,9,10,12,13]),
  (false,[0,2,4,8,9]),
  (false,[0,3,5,9,11,12]),
  (true,[1,3,6,8,9]),
  (true,[0,6,8,12]),
  (true,[1,2,3,4,13]),
  (true,[0,5,6,7,9,13]),
  (true,[1,8,10,12]),
  (true,[1,4,5,6,9,10]),
  (false,[1,2,5,6,10]),
  (false,[0,2,4,6,11]),
  (false,[1,5,7,9,11,12]),
  (true,[1,2,6,10,11,14]),
  (false,[0,3,4,10,12,13]),
  (true,[0,3,4,5,6,14]),
  (true,[1,8,9,10,11,14]),
  (false,[1,2,3,4,7]),
  (false,[0,4,6,7,8]),
  (false,[0,3,4,8,11,12]),
  (false,[0,4,7,9,11,12]),
  (false,[0,2,3,7,10,13]),
  (false,[0,4,8,11,13]),
  (false,[1,2,7,8,9,14]),
  (true,[0,4,9,10]),
  (true,[0,2,3,4,11]),
  (false,[0,3,5,9,12,13]),
  (true,[0,2,4,5])]

def Holds (P : Fin 15 → Prop) (q : Bool × List (Fin 15)) : Prop :=
  ∀ i∈q.2, if q.1 then ¬P i else P i

private theorem leaf0 (P : Fin 15 → Prop) (a0 : P 0) (a1 : P 1) (a2 : P 2) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,1,2]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,1,2] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a2

private theorem leaf1 (P : Fin 15 → Prop) (a0 : ¬P 0) (a1 : ¬P 1) (a2 : ¬P 2) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,1,2]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,1,2] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a2

private theorem leaf2 (P : Fin 15 → Prop) (a0 : P 0) (a1 : P 1) (a3 : P 3) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,1,3]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,1,3] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a3

private theorem leaf3 (P : Fin 15 → Prop) (a0 : ¬P 0) (a1 : ¬P 1) (a3 : ¬P 3) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,1,3]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,1,3] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a3

private theorem leaf4 (P : Fin 15 → Prop) (a1 : P 1) (a4 : P 4) (a6 : P 6) (a8 : P 8) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,4,6,8]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,4,6,8] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a1
  · exact a4
  · exact a6
  · exact a8

private theorem leaf5 (P : Fin 15 → Prop) (a0 : ¬P 0) (a4 : ¬P 4) (a5 : ¬P 5) (a8 : ¬P 8) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,4,5,8]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,4,5,8] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a0
  · exact a4
  · exact a5
  · exact a8

private theorem leaf6 (P : Fin 15 → Prop) (a1 : ¬P 1) (a7 : ¬P 7) (a8 : ¬P 8) (a12 : ¬P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,7,8,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,7,8,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a1
  · exact a7
  · exact a8
  · exact a12

private theorem leaf7 (P : Fin 15 → Prop) (a0 : P 0) (a2 : P 2) (a8 : P 8) (a10 : P 10) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,2,8,10]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,8,10] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a8
  · exact a10

private theorem leaf8 (P : Fin 15 → Prop) (a0 : ¬P 0) (a4 : ¬P 4) (a6 : ¬P 6) (a9 : ¬P 9) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,4,6,9]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,4,6,9] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a0
  · exact a4
  · exact a6
  · exact a9

private theorem leaf9 (P : Fin 15 → Prop) (a0 : P 0) (a1 : P 1) (a7 : P 7) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,1,7]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,1,7] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a7

private theorem leaf10 (P : Fin 15 → Prop) (a1 : ¬P 1) (a3 : ¬P 3) (a4 : ¬P 4) (a10 : ¬P 10) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,3,4,10]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,3,4,10] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a1
  · exact a3
  · exact a4
  · exact a10

private theorem leaf11 (P : Fin 15 → Prop) (a0 : ¬P 0) (a8 : ¬P 8) (a12 : ¬P 12) (a13 : ¬P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,8,12,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,8,12,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a0
  · exact a8
  · exact a12
  · exact a13

private theorem leaf12 (P : Fin 15 → Prop) (a1 : P 1) (a2 : P 2) (a5 : P 5) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,2,5,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,5,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a5
  · exact a12

private theorem leaf13 (P : Fin 15 → Prop) (a0 : P 0) (a3 : P 3) (a6 : P 6) (a10 : P 10) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,3,6,10]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,3,6,10] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a0
  · exact a3
  · exact a6
  · exact a10

private theorem leaf14 (P : Fin 15 → Prop) (a1 : P 1) (a3 : P 3) (a9 : P 9) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,3,9,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,3,9,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a1
  · exact a3
  · exact a9
  · exact a12

private theorem leaf15 (P : Fin 15 → Prop) (a0 : ¬P 0) (a2 : ¬P 2) (a3 : ¬P 3) (a12 : ¬P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,2,3,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,3,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a3
  · exact a12

private theorem leaf16 (P : Fin 15 → Prop) (a0 : P 0) (a1 : P 1) (a9 : P 9) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,1,9]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,1,9] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a9

private theorem leaf17 (P : Fin 15 → Prop) (a1 : ¬P 1) (a4 : ¬P 4) (a10 : ¬P 10) (a12 : ¬P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,4,10,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,4,10,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a1
  · exact a4
  · exact a10
  · exact a12

private theorem leaf18 (P : Fin 15 → Prop) (a0 : P 0) (a4 : P 4) (a11 : P 11) (a12 : P 12) (a13 : P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,4,11,12,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,4,11,12,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a4
  · exact a11
  · exact a12
  · exact a13

private theorem leaf19 (P : Fin 15 → Prop) (a1 : P 1) (a2 : P 2) (a4 : P 4) (a10 : P 10) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,2,4,10]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,4,10] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a4
  · exact a10

private theorem leaf20 (P : Fin 15 → Prop) (a1 : ¬P 1) (a2 : ¬P 2) (a6 : ¬P 6) (a11 : ¬P 11) (a13 : ¬P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,2,6,11,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,6,11,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a6
  · exact a11
  · exact a13

private theorem leaf21 (P : Fin 15 → Prop) (a1 : P 1) (a3 : P 3) (a6 : P 6) (a8 : P 8) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,3,6,8]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,3,6,8] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a1
  · exact a3
  · exact a6
  · exact a8

private theorem leaf22 (P : Fin 15 → Prop) (a0 : P 0) (a4 : P 4) (a6 : P 6) (a7 : P 7) (a9 : P 9) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,4,6,7,9]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,4,6,7,9] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a4
  · exact a6
  · exact a7
  · exact a9

private theorem leaf23 (P : Fin 15 → Prop) (a0 : ¬P 0) (a1 : ¬P 1) (a5 : ¬P 5) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,1,5]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,1,5] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a5

private theorem leaf24 (P : Fin 15 → Prop) (a0 : P 0) (a2 : P 2) (a3 : P 3) (a9 : P 9) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,2,3,9,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,3,9,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a3
  · exact a9
  · exact a12

private theorem leaf25 (P : Fin 15 → Prop) (a1 : ¬P 1) (a3 : ¬P 3) (a8 : ¬P 8) (a9 : ¬P 9) (a11 : ¬P 11) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,3,8,9,11]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,3,8,9,11] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a3
  · exact a8
  · exact a9
  · exact a11

private theorem leaf26 (P : Fin 15 → Prop) (a0 : ¬P 0) (a6 : ¬P 6) (a8 : ¬P 8) (a9 : ¬P 9) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,6,8,9]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,6,8,9] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a0
  · exact a6
  · exact a8
  · exact a9

private theorem leaf27 (P : Fin 15 → Prop) (a0 : ¬P 0) (a2 : ¬P 2) (a4 : ¬P 4) (a10 : ¬P 10) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,2,4,10]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,4,10] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a4
  · exact a10

private theorem leaf28 (P : Fin 15 → Prop) (a0 : P 0) (a1 : P 1) (a14 : P 14) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,1,14]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,1,14] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a14

private theorem leaf29 (P : Fin 15 → Prop) (a1 : ¬P 1) (a2 : ¬P 2) (a4 : ¬P 4) (a5 : ¬P 5) (a6 : ¬P 6) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,2,4,5,6]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,4,5,6] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a4
  · exact a5
  · exact a6

private theorem leaf30 (P : Fin 15 → Prop) (a1 : ¬P 1) (a2 : ¬P 2) (a3 : ¬P 3) (a7 : ¬P 7) (a13 : ¬P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,2,3,7,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,3,7,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a3
  · exact a7
  · exact a13

private theorem leaf31 (P : Fin 15 → Prop) (a1 : P 1) (a2 : P 2) (a4 : P 4) (a9 : P 9) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,2,4,9]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,4,9] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a4
  · exact a9

private theorem leaf32 (P : Fin 15 → Prop) (a2 : P 2) (a3 : P 3) (a5 : P 5) (a6 : P 6) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[2,3,5,6,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([2,3,5,6,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a2
  · exact a3
  · exact a5
  · exact a6
  · exact a12

private theorem leaf33 (P : Fin 15 → Prop) (a0 : P 0) (a2 : P 2) (a4 : P 4) (a8 : P 8) (a14 : P 14) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,2,4,8,14]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,4,8,14] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a4
  · exact a8
  · exact a14

private theorem leaf34 (P : Fin 15 → Prop) (a1 : ¬P 1) (a6 : ¬P 6) (a8 : ¬P 8) (a9 : ¬P 9) (a13 : ¬P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,6,8,9,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,6,8,9,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a6
  · exact a8
  · exact a9
  · exact a13

private theorem leaf35 (P : Fin 15 → Prop) (a0 : P 0) (a6 : P 6) (a7 : P 7) (a10 : P 10) (a11 : P 11) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,6,7,10,11]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,6,7,10,11] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a6
  · exact a7
  · exact a10
  · exact a11

private theorem leaf36 (P : Fin 15 → Prop) (a1 : P 1) (a3 : P 3) (a4 : P 4) (a5 : P 5) (a13 : P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,3,4,5,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,3,4,5,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a3
  · exact a4
  · exact a5
  · exact a13

private theorem leaf37 (P : Fin 15 → Prop) (a0 : P 0) (a3 : P 3) (a5 : P 5) (a8 : P 8) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,3,5,8,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,3,5,8,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a3
  · exact a5
  · exact a8
  · exact a12

private theorem leaf38 (P : Fin 15 → Prop) (a0 : ¬P 0) (a1 : ¬P 1) (a6 : ¬P 6) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,1,6]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,1,6] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a6

private theorem leaf39 (P : Fin 15 → Prop) (a0 : ¬P 0) (a3 : ¬P 3) (a4 : ¬P 4) (a7 : ¬P 7) (a12 : ¬P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,3,4,7,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,3,4,7,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a3
  · exact a4
  · exact a7
  · exact a12

private theorem leaf40 (P : Fin 15 → Prop) (a0 : P 0) (a4 : P 4) (a8 : P 8) (a10 : P 10) (a13 : P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,4,8,10,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,4,8,10,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a4
  · exact a8
  · exact a10
  · exact a13

private theorem leaf41 (P : Fin 15 → Prop) (a1 : P 1) (a6 : P 6) (a7 : P 7) (a10 : P 10) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,6,7,10,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,6,7,10,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a6
  · exact a7
  · exact a10
  · exact a12

private theorem leaf42 (P : Fin 15 → Prop) (a1 : ¬P 1) (a2 : ¬P 2) (a5 : ¬P 5) (a10 : ¬P 10) (a12 : ¬P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,2,5,10,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,5,10,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a5
  · exact a10
  · exact a12

private theorem leaf43 (P : Fin 15 → Prop) (a0 : P 0) (a2 : P 2) (a7 : P 7) (a9 : P 9) (a10 : P 10) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,2,7,9,10]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,7,9,10] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a7
  · exact a9
  · exact a10

private theorem leaf44 (P : Fin 15 → Prop) (a0 : ¬P 0) (a5 : ¬P 5) (a8 : ¬P 8) (a11 : ¬P 11) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,5,8,11]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,5,8,11] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a0
  · exact a5
  · exact a8
  · exact a11

private theorem leaf45 (P : Fin 15 → Prop) (a0 : P 0) (a1 : P 1) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,1,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,1,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a12

private theorem leaf46 (P : Fin 15 → Prop) (a1 : P 1) (a2 : P 2) (a3 : P 3) (a9 : P 9) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,2,3,9]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,3,9] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a3
  · exact a9

private theorem leaf47 (P : Fin 15 → Prop) (a0 : ¬P 0) (a2 : ¬P 2) (a5 : ¬P 5) (a6 : ¬P 6) (a9 : ¬P 9) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,2,5,6,9]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,5,6,9] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a5
  · exact a6
  · exact a9

private theorem leaf48 (P : Fin 15 → Prop) (a0 : P 0) (a3 : P 3) (a6 : P 6) (a12 : P 12) (a14 : P 14) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,3,6,12,14]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,3,6,12,14] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a3
  · exact a6
  · exact a12
  · exact a14

private theorem leaf49 (P : Fin 15 → Prop) (a1 : P 1) (a4 : P 4) (a5 : P 5) (a9 : P 9) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,4,5,9,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,4,5,9,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a4
  · exact a5
  · exact a9
  · exact a12

private theorem leaf50 (P : Fin 15 → Prop) (a1 : P 1) (a2 : P 2) (a6 : P 6) (a7 : P 7) (a8 : P 8) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,2,6,7,8]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,6,7,8] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a6
  · exact a7
  · exact a8

private theorem leaf51 (P : Fin 15 → Prop) (a1 : ¬P 1) (a5 : ¬P 5) (a9 : ¬P 9) (a10 : ¬P 10) (a11 : ¬P 11) (a14 : ¬P 14) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,5,9,10,11,14]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,5,9,10,11,14] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a5
  · exact a9
  · exact a10
  · exact a11
  · exact a14

private theorem leaf52 (P : Fin 15 → Prop) (a0 : P 0) (a2 : P 2) (a4 : P 4) (a9 : P 9) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,2,4,9,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,4,9,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a4
  · exact a9
  · exact a12

private theorem leaf53 (P : Fin 15 → Prop) (a0 : ¬P 0) (a2 : ¬P 2) (a3 : ¬P 3) (a4 : ¬P 4) (a7 : ¬P 7) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,2,3,4,7]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,3,4,7] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a3
  · exact a4
  · exact a7

private theorem leaf54 (P : Fin 15 → Prop) (a2 : ¬P 2) (a3 : ¬P 3) (a4 : ¬P 4) (a7 : ¬P 7) (a9 : ¬P 9) (a12 : ¬P 12) (a14 : ¬P 14) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[2,3,4,7,9,12,14]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([2,3,4,7,9,12,14] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a2
  · exact a3
  · exact a4
  · exact a7
  · exact a9
  · exact a12
  · exact a14

private theorem leaf55 (P : Fin 15 → Prop) (a1 : P 1) (a3 : P 3) (a6 : P 6) (a11 : P 11) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,3,6,11]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,3,6,11] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a1
  · exact a3
  · exact a6
  · exact a11

private theorem leaf56 (P : Fin 15 → Prop) (a0 : P 0) (a2 : P 2) (a4 : P 4) (a8 : P 8) (a11 : P 11) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,2,4,8,11]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,4,8,11] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a4
  · exact a8
  · exact a11

private theorem leaf57 (P : Fin 15 → Prop) (a1 : ¬P 1) (a3 : ¬P 3) (a4 : ¬P 4) (a7 : ¬P 7) (a8 : ¬P 8) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,3,4,7,8]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,3,4,7,8] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a3
  · exact a4
  · exact a7
  · exact a8

private theorem leaf58 (P : Fin 15 → Prop) (a1 : ¬P 1) (a2 : ¬P 2) (a3 : ¬P 3) (a6 : ¬P 6) (a10 : ¬P 10) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,2,3,6,10]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,3,6,10] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a3
  · exact a6
  · exact a10

private theorem leaf59 (P : Fin 15 → Prop) (a0 : ¬P 0) (a1 : ¬P 1) (a12 : ¬P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,1,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,1,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a12

private theorem leaf60 (P : Fin 15 → Prop) (a1 : P 1) (a3 : P 3) (a4 : P 4) (a5 : P 5) (a8 : P 8) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,3,4,5,8]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,3,4,5,8] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a3
  · exact a4
  · exact a5
  · exact a8

private theorem leaf61 (P : Fin 15 → Prop) (a0 : ¬P 0) (a3 : ¬P 3) (a6 : ¬P 6) (a10 : ¬P 10) (a12 : ¬P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,3,6,10,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,3,6,10,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a3
  · exact a6
  · exact a10
  · exact a12

private theorem leaf62 (P : Fin 15 → Prop) (a1 : ¬P 1) (a5 : ¬P 5) (a6 : ¬P 6) (a8 : ¬P 8) (a12 : ¬P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,5,6,8,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,5,6,8,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a5
  · exact a6
  · exact a8
  · exact a12

private theorem leaf63 (P : Fin 15 → Prop) (a1 : ¬P 1) (a2 : ¬P 2) (a3 : ¬P 3) (a4 : ¬P 4) (a9 : ¬P 9) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,2,3,4,9]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,3,4,9] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a9

private theorem leaf64 (P : Fin 15 → Prop) (a1 : P 1) (a3 : P 3) (a8 : P 8) (a9 : P 9) (a10 : P 10) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,3,8,9,10]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,3,8,9,10] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a3
  · exact a8
  · exact a9
  · exact a10

private theorem leaf65 (P : Fin 15 → Prop) (a0 : P 0) (a3 : P 3) (a5 : P 5) (a7 : P 7) (a13 : P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,3,5,7,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,3,5,7,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a3
  · exact a5
  · exact a7
  · exact a13

private theorem leaf66 (P : Fin 15 → Prop) (a0 : ¬P 0) (a3 : ¬P 3) (a8 : ¬P 8) (a9 : ¬P 9) (a10 : ¬P 10) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,3,8,9,10]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,3,8,9,10] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a3
  · exact a8
  · exact a9
  · exact a10

private theorem leaf67 (P : Fin 15 → Prop) (a0 : P 0) (a1 : P 1) (a4 : P 4) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,1,4]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,1,4] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a4

private theorem leaf68 (P : Fin 15 → Prop) (a0 : P 0) (a3 : P 3) (a4 : P 4) (a5 : P 5) (a8 : P 8) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,3,4,5,8]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,3,4,5,8] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a3
  · exact a4
  · exact a5
  · exact a8

private theorem leaf69 (P : Fin 15 → Prop) (a0 : P 0) (a3 : P 3) (a6 : P 6) (a11 : P 11) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,3,6,11,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,3,6,11,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a3
  · exact a6
  · exact a11
  · exact a12

private theorem leaf70 (P : Fin 15 → Prop) (a1 : ¬P 1) (a4 : ¬P 4) (a6 : ¬P 6) (a7 : ¬P 7) (a9 : ¬P 9) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,4,6,7,9]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,4,6,7,9] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a4
  · exact a6
  · exact a7
  · exact a9

private theorem leaf71 (P : Fin 15 → Prop) (a0 : P 0) (a4 : P 4) (a6 : P 6) (a7 : P 7) (a11 : P 11) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,4,6,7,11]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,4,6,7,11] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a4
  · exact a6
  · exact a7
  · exact a11

private theorem leaf72 (P : Fin 15 → Prop) (a1 : P 1) (a4 : P 4) (a5 : P 5) (a8 : P 8) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,4,5,8,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,4,5,8,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a4
  · exact a5
  · exact a8
  · exact a12

private theorem leaf73 (P : Fin 15 → Prop) (a1 : P 1) (a2 : P 2) (a7 : P 7) (a8 : P 8) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,2,7,8,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,7,8,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a7
  · exact a8
  · exact a12

private theorem leaf74 (P : Fin 15 → Prop) (a0 : P 0) (a5 : P 5) (a8 : P 8) (a9 : P 9) (a10 : P 10) (a13 : P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,5,8,9,10,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,5,8,9,10,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a5
  · exact a8
  · exact a9
  · exact a10
  · exact a13

private theorem leaf75 (P : Fin 15 → Prop) (a0 : ¬P 0) (a2 : ¬P 2) (a3 : ¬P 3) (a5 : ¬P 5) (a8 : ¬P 8) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,2,3,5,8]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,3,5,8] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a3
  · exact a5
  · exact a8

private theorem leaf76 (P : Fin 15 → Prop) (a1 : ¬P 1) (a2 : ¬P 2) (a6 : ¬P 6) (a12 : ¬P 12) (a13 : ¬P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,2,6,12,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,6,12,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a6
  · exact a12
  · exact a13

private theorem leaf77 (P : Fin 15 → Prop) (a1 : ¬P 1) (a2 : ¬P 2) (a3 : ¬P 3) (a10 : ¬P 10) (a11 : ¬P 11) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,2,3,10,11]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,3,10,11] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a3
  · exact a10
  · exact a11

private theorem leaf78 (P : Fin 15 → Prop) (a1 : P 1) (a2 : P 2) (a8 : P 8) (a10 : P 10) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,2,8,10,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,8,10,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a8
  · exact a10
  · exact a12

private theorem leaf79 (P : Fin 15 → Prop) (a1 : ¬P 1) (a2 : ¬P 2) (a3 : ¬P 3) (a4 : ¬P 4) (a5 : ¬P 5) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,2,3,4,5]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,3,4,5] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a5

private theorem leaf80 (P : Fin 15 → Prop) (a0 : ¬P 0) (a3 : ¬P 3) (a4 : ¬P 4) (a7 : ¬P 7) (a10 : ¬P 10) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,3,4,7,10]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,3,4,7,10] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a3
  · exact a4
  · exact a7
  · exact a10

private theorem leaf81 (P : Fin 15 → Prop) (a0 : P 0) (a2 : P 2) (a4 : P 4) (a5 : P 5) (a8 : P 8) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,2,4,5,8]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,4,5,8] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a4
  · exact a5
  · exact a8

private theorem leaf82 (P : Fin 15 → Prop) (a0 : P 0) (a3 : P 3) (a4 : P 4) (a12 : P 12) (a13 : P 13) (a14 : P 14) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,3,4,12,13,14]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,3,4,12,13,14] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a3
  · exact a4
  · exact a12
  · exact a13
  · exact a14

private theorem leaf83 (P : Fin 15 → Prop) (a1 : P 1) (a2 : P 2) (a5 : P 5) (a7 : P 7) (a9 : P 9) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,2,5,7,9]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,5,7,9] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a5
  · exact a7
  · exact a9

private theorem leaf84 (P : Fin 15 → Prop) (a0 : P 0) (a4 : P 4) (a8 : P 8) (a10 : P 10) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,4,8,10,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,4,8,10,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a4
  · exact a8
  · exact a10
  · exact a12

private theorem leaf85 (P : Fin 15 → Prop) (a0 : ¬P 0) (a2 : ¬P 2) (a3 : ¬P 3) (a5 : ¬P 5) (a6 : ¬P 6) (a11 : ¬P 11) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,2,3,5,6,11]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,3,5,6,11] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a3
  · exact a5
  · exact a6
  · exact a11

private theorem leaf86 (P : Fin 15 → Prop) (a0 : ¬P 0) (a2 : ¬P 2) (a4 : ¬P 4) (a8 : ¬P 8) (a11 : ¬P 11) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,2,4,8,11]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,4,8,11] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a4
  · exact a8
  · exact a11

private theorem leaf87 (P : Fin 15 → Prop) (a0 : P 0) (a5 : P 5) (a7 : P 7) (a9 : P 9) (a10 : P 10) (a13 : P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,5,7,9,10,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,5,7,9,10,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a5
  · exact a7
  · exact a9
  · exact a10
  · exact a13

private theorem leaf88 (P : Fin 15 → Prop) (a0 : P 0) (a3 : P 3) (a6 : P 6) (a9 : P 9) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,3,6,9,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,3,6,9,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a3
  · exact a6
  · exact a9
  · exact a12

private theorem leaf89 (P : Fin 15 → Prop) (a1 : P 1) (a3 : P 3) (a4 : P 4) (a8 : P 8) (a9 : P 9) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,3,4,8,9]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,3,4,8,9] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a3
  · exact a4
  · exact a8
  · exact a9

private theorem leaf90 (P : Fin 15 → Prop) (a0 : P 0) (a3 : P 3) (a4 : P 4) (a9 : P 9) (a11 : P 11) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,3,4,9,11,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,3,4,9,11,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a3
  · exact a4
  · exact a9
  · exact a11
  · exact a12

private theorem leaf91 (P : Fin 15 → Prop) (a1 : P 1) (a4 : P 4) (a8 : P 8) (a9 : P 9) (a11 : P 11) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,4,8,9,11,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,4,8,9,11,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a4
  · exact a8
  · exact a9
  · exact a11
  · exact a12

private theorem leaf92 (P : Fin 15 → Prop) (a1 : P 1) (a2 : P 2) (a4 : P 4) (a8 : P 8) (a13 : P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,2,4,8,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,4,8,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a4
  · exact a8
  · exact a13

private theorem leaf93 (P : Fin 15 → Prop) (a1 : P 1) (a4 : P 4) (a5 : P 5) (a6 : P 6) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,4,5,6,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,4,5,6,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a4
  · exact a5
  · exact a6
  · exact a12

private theorem leaf94 (P : Fin 15 → Prop) (a0 : P 0) (a4 : P 4) (a9 : P 9) (a10 : P 10) (a12 : P 12) (a13 : P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,4,9,10,12,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,4,9,10,12,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a4
  · exact a9
  · exact a10
  · exact a12
  · exact a13

private theorem leaf95 (P : Fin 15 → Prop) (a0 : P 0) (a2 : P 2) (a4 : P 4) (a8 : P 8) (a9 : P 9) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,2,4,8,9]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,4,8,9] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a4
  · exact a8
  · exact a9

private theorem leaf96 (P : Fin 15 → Prop) (a0 : P 0) (a3 : P 3) (a5 : P 5) (a9 : P 9) (a11 : P 11) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,3,5,9,11,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,3,5,9,11,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a3
  · exact a5
  · exact a9
  · exact a11
  · exact a12

private theorem leaf97 (P : Fin 15 → Prop) (a1 : ¬P 1) (a3 : ¬P 3) (a6 : ¬P 6) (a8 : ¬P 8) (a9 : ¬P 9) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,3,6,8,9]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,3,6,8,9] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a3
  · exact a6
  · exact a8
  · exact a9

private theorem leaf98 (P : Fin 15 → Prop) (a0 : ¬P 0) (a6 : ¬P 6) (a8 : ¬P 8) (a12 : ¬P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,6,8,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,6,8,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a0
  · exact a6
  · exact a8
  · exact a12

private theorem leaf99 (P : Fin 15 → Prop) (a1 : ¬P 1) (a2 : ¬P 2) (a3 : ¬P 3) (a4 : ¬P 4) (a13 : ¬P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,2,3,4,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,3,4,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a13

private theorem leaf100 (P : Fin 15 → Prop) (a0 : ¬P 0) (a5 : ¬P 5) (a6 : ¬P 6) (a7 : ¬P 7) (a9 : ¬P 9) (a13 : ¬P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,5,6,7,9,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,5,6,7,9,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a5
  · exact a6
  · exact a7
  · exact a9
  · exact a13

private theorem leaf101 (P : Fin 15 → Prop) (a1 : ¬P 1) (a8 : ¬P 8) (a10 : ¬P 10) (a12 : ¬P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,8,10,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,8,10,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a1
  · exact a8
  · exact a10
  · exact a12

private theorem leaf102 (P : Fin 15 → Prop) (a1 : ¬P 1) (a4 : ¬P 4) (a5 : ¬P 5) (a6 : ¬P 6) (a9 : ¬P 9) (a10 : ¬P 10) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,4,5,6,9,10]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,4,5,6,9,10] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a4
  · exact a5
  · exact a6
  · exact a9
  · exact a10

private theorem leaf103 (P : Fin 15 → Prop) (a1 : P 1) (a2 : P 2) (a5 : P 5) (a6 : P 6) (a10 : P 10) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,2,5,6,10]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,5,6,10] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a5
  · exact a6
  · exact a10

private theorem leaf104 (P : Fin 15 → Prop) (a0 : P 0) (a2 : P 2) (a4 : P 4) (a6 : P 6) (a11 : P 11) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,2,4,6,11]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,4,6,11] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a4
  · exact a6
  · exact a11

private theorem leaf105 (P : Fin 15 → Prop) (a1 : P 1) (a5 : P 5) (a7 : P 7) (a9 : P 9) (a11 : P 11) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,5,7,9,11,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,5,7,9,11,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a5
  · exact a7
  · exact a9
  · exact a11
  · exact a12

private theorem leaf106 (P : Fin 15 → Prop) (a1 : ¬P 1) (a2 : ¬P 2) (a6 : ¬P 6) (a10 : ¬P 10) (a11 : ¬P 11) (a14 : ¬P 14) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,2,6,10,11,14]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,6,10,11,14] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a6
  · exact a10
  · exact a11
  · exact a14

private theorem leaf107 (P : Fin 15 → Prop) (a0 : P 0) (a3 : P 3) (a4 : P 4) (a10 : P 10) (a12 : P 12) (a13 : P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,3,4,10,12,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,3,4,10,12,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a3
  · exact a4
  · exact a10
  · exact a12
  · exact a13

private theorem leaf108 (P : Fin 15 → Prop) (a0 : ¬P 0) (a3 : ¬P 3) (a4 : ¬P 4) (a5 : ¬P 5) (a6 : ¬P 6) (a14 : ¬P 14) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,3,4,5,6,14]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,3,4,5,6,14] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a3
  · exact a4
  · exact a5
  · exact a6
  · exact a14

private theorem leaf109 (P : Fin 15 → Prop) (a1 : ¬P 1) (a8 : ¬P 8) (a9 : ¬P 9) (a10 : ¬P 10) (a11 : ¬P 11) (a14 : ¬P 14) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[1,8,9,10,11,14]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,8,9,10,11,14] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a8
  · exact a9
  · exact a10
  · exact a11
  · exact a14

private theorem leaf110 (P : Fin 15 → Prop) (a1 : P 1) (a2 : P 2) (a3 : P 3) (a4 : P 4) (a7 : P 7) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,2,3,4,7]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,3,4,7] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a7

private theorem leaf111 (P : Fin 15 → Prop) (a0 : P 0) (a4 : P 4) (a6 : P 6) (a7 : P 7) (a8 : P 8) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,4,6,7,8]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,4,6,7,8] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a4
  · exact a6
  · exact a7
  · exact a8

private theorem leaf112 (P : Fin 15 → Prop) (a0 : P 0) (a3 : P 3) (a4 : P 4) (a8 : P 8) (a11 : P 11) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,3,4,8,11,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,3,4,8,11,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a3
  · exact a4
  · exact a8
  · exact a11
  · exact a12

private theorem leaf113 (P : Fin 15 → Prop) (a0 : P 0) (a4 : P 4) (a7 : P 7) (a9 : P 9) (a11 : P 11) (a12 : P 12) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,4,7,9,11,12]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,4,7,9,11,12] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a4
  · exact a7
  · exact a9
  · exact a11
  · exact a12

private theorem leaf114 (P : Fin 15 → Prop) (a0 : P 0) (a2 : P 2) (a3 : P 3) (a7 : P 7) (a10 : P 10) (a13 : P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,2,3,7,10,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,3,7,10,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a3
  · exact a7
  · exact a10
  · exact a13

private theorem leaf115 (P : Fin 15 → Prop) (a0 : P 0) (a4 : P 4) (a8 : P 8) (a11 : P 11) (a13 : P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,4,8,11,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,4,8,11,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a4
  · exact a8
  · exact a11
  · exact a13

private theorem leaf116 (P : Fin 15 → Prop) (a1 : P 1) (a2 : P 2) (a7 : P 7) (a8 : P 8) (a9 : P 9) (a14 : P 14) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[1,2,7,8,9,14]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([1,2,7,8,9,14] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a1
  · exact a2
  · exact a7
  · exact a8
  · exact a9
  · exact a14

private theorem leaf117 (P : Fin 15 → Prop) (a0 : ¬P 0) (a4 : ¬P 4) (a9 : ¬P 9) (a10 : ¬P 10) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,4,9,10]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,4,9,10] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a0
  · exact a4
  · exact a9
  · exact a10

private theorem leaf118 (P : Fin 15 → Prop) (a0 : ¬P 0) (a2 : ¬P 2) (a3 : ¬P 3) (a4 : ¬P 4) (a11 : ¬P 11) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,2,3,4,11]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,3,4,11] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a3
  · exact a4
  · exact a11

private theorem leaf119 (P : Fin 15 → Prop) (a0 : P 0) (a3 : P 3) (a5 : P 5) (a9 : P 9) (a12 : P 12) (a13 : P 13) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(false,[0,3,5,9,12,13]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,3,5,9,12,13] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a0
  · exact a3
  · exact a5
  · exact a9
  · exact a12
  · exact a13

private theorem leaf120 (P : Fin 15 → Prop) (a0 : ¬P 0) (a2 : ¬P 2) (a4 : ¬P 4) (a5 : ¬P 5) :
    ∃ q∈blocks, Holds P q := by
  refine ⟨(true,[0,2,4,5]),by decide +kernel,?_⟩
  intro i hi
  change i ∈ ([0,2,4,5] : List (Fin 15)) at hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a0
  · exact a2
  · exact a4
  · exact a5

theorem covering (P : Fin 15 → Prop) : ∃ q∈blocks, Holds P q := by
  classical
  by_cases v0 : P 0
  · by_cases v1 : P 1
    · by_cases v4 : P 4
      · exact leaf67 P v0 v1 v4
      · by_cases v3 : P 3
        · exact leaf2 P v0 v1 v3
        · by_cases v2 : P 2
          · exact leaf0 P v0 v1 v2
          · by_cases v7 : P 7
            · exact leaf9 P v0 v1 v7
            · by_cases v9 : P 9
              · exact leaf16 P v0 v1 v9
              · by_cases v12 : P 12
                · exact leaf45 P v0 v1 v12
                · by_cases v14 : P 14
                  · exact leaf28 P v0 v1 v14
                  · exact leaf54 P v2 v3 v4 v7 v9 v12 v14
    · by_cases v4 : P 4
      · by_cases v8 : P 8
        · by_cases v2 : P 2
          · by_cases v11 : P 11
            · exact leaf56 P v0 v2 v4 v8 v11
            · by_cases v10 : P 10
              · exact leaf7 P v0 v2 v8 v10
              · by_cases v9 : P 9
                · exact leaf95 P v0 v2 v4 v8 v9
                · by_cases v5 : P 5
                  · exact leaf81 P v0 v2 v4 v5 v8
                  · by_cases v14 : P 14
                    · exact leaf33 P v0 v2 v4 v8 v14
                    · exact leaf51 P v1 v5 v9 v10 v11 v14
          · by_cases v3 : P 3
            · by_cases v12 : P 12
              · by_cases v11 : P 11
                · exact leaf112 P v0 v3 v4 v8 v11 v12
                · by_cases v10 : P 10
                  · exact leaf84 P v0 v4 v8 v10 v12
                  · by_cases v5 : P 5
                    · exact leaf37 P v0 v3 v5 v8 v12
                    · by_cases v6 : P 6
                      · by_cases v9 : P 9
                        · exact leaf88 P v0 v3 v6 v9 v12
                        · by_cases v14 : P 14
                          · exact leaf48 P v0 v3 v6 v12 v14
                          · exact leaf51 P v1 v5 v9 v10 v11 v14
                      · by_cases v14 : P 14
                        · by_cases v13 : P 13
                          · exact leaf82 P v0 v3 v4 v12 v13 v14
                          · exact leaf20 P v1 v2 v6 v11 v13
                        · exact leaf106 P v1 v2 v6 v10 v11 v14
              · by_cases v6 : P 6
                · by_cases v7 : P 7
                  · exact leaf111 P v0 v4 v6 v7 v8
                  · by_cases v10 : P 10
                    · exact leaf13 P v0 v3 v6 v10
                    · by_cases v5 : P 5
                      · exact leaf68 P v0 v3 v4 v5 v8
                      · exact leaf42 P v1 v2 v5 v10 v12
                · by_cases v13 : P 13
                  · by_cases v5 : P 5
                    · exact leaf68 P v0 v3 v4 v5 v8
                    · by_cases v10 : P 10
                      · exact leaf40 P v0 v4 v8 v10 v13
                      · exact leaf42 P v1 v2 v5 v10 v12
                  · exact leaf76 P v1 v2 v6 v12 v13
            · by_cases v10 : P 10
              · by_cases v13 : P 13
                · exact leaf40 P v0 v4 v8 v10 v13
                · by_cases v7 : P 7
                  · by_cases v6 : P 6
                    · exact leaf111 P v0 v4 v6 v7 v8
                    · by_cases v12 : P 12
                      · exact leaf84 P v0 v4 v8 v10 v12
                      · exact leaf76 P v1 v2 v6 v12 v13
                  · exact leaf30 P v1 v2 v3 v7 v13
              · by_cases v6 : P 6
                · by_cases v7 : P 7
                  · exact leaf111 P v0 v4 v6 v7 v8
                  · by_cases v11 : P 11
                    · by_cases v13 : P 13
                      · exact leaf115 P v0 v4 v8 v11 v13
                      · exact leaf30 P v1 v2 v3 v7 v13
                    · exact leaf77 P v1 v2 v3 v10 v11
                · exact leaf58 P v1 v2 v3 v6 v10
        · by_cases v12 : P 12
          · by_cases v3 : P 3
            · by_cases v9 : P 9
              · by_cases v6 : P 6
                · exact leaf88 P v0 v3 v6 v9 v12
                · by_cases v13 : P 13
                  · by_cases v11 : P 11
                    · exact leaf18 P v0 v4 v11 v12 v13
                    · by_cases v10 : P 10
                      · exact leaf94 P v0 v4 v9 v10 v12 v13
                      · by_cases v2 : P 2
                        · exact leaf24 P v0 v2 v3 v9 v12
                        · by_cases v14 : P 14
                          · exact leaf82 P v0 v3 v4 v12 v13 v14
                          · exact leaf106 P v1 v2 v6 v10 v11 v14
                  · by_cases v2 : P 2
                    · exact leaf24 P v0 v2 v3 v9 v12
                    · by_cases v11 : P 11
                      · exact leaf90 P v0 v3 v4 v9 v11 v12
                      · exact leaf20 P v1 v2 v6 v11 v13
              · by_cases v6 : P 6
                · by_cases v11 : P 11
                  · exact leaf69 P v0 v3 v6 v11 v12
                  · by_cases v10 : P 10
                    · exact leaf13 P v0 v3 v6 v10
                    · by_cases v14 : P 14
                      · exact leaf48 P v0 v3 v6 v12 v14
                      · exact leaf109 P v1 v8 v9 v10 v11 v14
                · by_cases v13 : P 13
                  · by_cases v10 : P 10
                    · exact leaf107 P v0 v3 v4 v10 v12 v13
                    · by_cases v11 : P 11
                      · exact leaf18 P v0 v4 v11 v12 v13
                      · by_cases v14 : P 14
                        · exact leaf82 P v0 v3 v4 v12 v13 v14
                        · exact leaf109 P v1 v8 v9 v10 v11 v14
                  · exact leaf34 P v1 v6 v8 v9 v13
            · by_cases v9 : P 9
              · by_cases v2 : P 2
                · exact leaf52 P v0 v2 v4 v9 v12
                · by_cases v11 : P 11
                  · by_cases v7 : P 7
                    · exact leaf113 P v0 v4 v7 v9 v11 v12
                    · by_cases v13 : P 13
                      · exact leaf18 P v0 v4 v11 v12 v13
                      · exact leaf30 P v1 v2 v3 v7 v13
                  · by_cases v10 : P 10
                    · by_cases v13 : P 13
                      · exact leaf94 P v0 v4 v9 v10 v12 v13
                      · by_cases v6 : P 6
                        · by_cases v7 : P 7
                          · exact leaf22 P v0 v4 v6 v7 v9
                          · exact leaf30 P v1 v2 v3 v7 v13
                        · exact leaf20 P v1 v2 v6 v11 v13
                    · exact leaf77 P v1 v2 v3 v10 v11
              · by_cases v11 : P 11
                · by_cases v6 : P 6
                  · by_cases v7 : P 7
                    · exact leaf71 P v0 v4 v6 v7 v11
                    · by_cases v2 : P 2
                      · exact leaf104 P v0 v2 v4 v6 v11
                      · by_cases v13 : P 13
                        · exact leaf18 P v0 v4 v11 v12 v13
                        · exact leaf30 P v1 v2 v3 v7 v13
                  · exact leaf97 P v1 v3 v6 v8 v9
                · exact leaf25 P v1 v3 v8 v9 v11
          · by_cases v6 : P 6
            · by_cases v7 : P 7
              · by_cases v10 : P 10
                · by_cases v11 : P 11
                  · exact leaf35 P v0 v6 v7 v10 v11
                  · by_cases v9 : P 9
                    · exact leaf22 P v0 v4 v6 v7 v9
                    · by_cases v3 : P 3
                      · exact leaf13 P v0 v3 v6 v10
                      · exact leaf25 P v1 v3 v8 v9 v11
                · exact leaf101 P v1 v8 v10 v12
              · exact leaf6 P v1 v7 v8 v12
            · by_cases v10 : P 10
              · by_cases v7 : P 7
                · by_cases v9 : P 9
                  · by_cases v2 : P 2
                    · exact leaf43 P v0 v2 v7 v9 v10
                    · by_cases v13 : P 13
                      · by_cases v5 : P 5
                        · exact leaf87 P v0 v5 v7 v9 v10 v13
                        · exact leaf62 P v1 v5 v6 v8 v12
                      · exact leaf76 P v1 v2 v6 v12 v13
                  · by_cases v13 : P 13
                    · by_cases v3 : P 3
                      · by_cases v5 : P 5
                        · exact leaf65 P v0 v3 v5 v7 v13
                        · exact leaf62 P v1 v5 v6 v8 v12
                      · exact leaf97 P v1 v3 v6 v8 v9
                    · exact leaf34 P v1 v6 v8 v9 v13
                · exact leaf6 P v1 v7 v8 v12
              · exact leaf101 P v1 v8 v10 v12
      · by_cases v3 : P 3
        · by_cases v12 : P 12
          · by_cases v6 : P 6
            · by_cases v9 : P 9
              · exact leaf88 P v0 v3 v6 v9 v12
              · by_cases v10 : P 10
                · exact leaf13 P v0 v3 v6 v10
                · by_cases v5 : P 5
                  · by_cases v8 : P 8
                    · exact leaf37 P v0 v3 v5 v8 v12
                    · by_cases v11 : P 11
                      · exact leaf69 P v0 v3 v6 v11 v12
                      · by_cases v14 : P 14
                        · exact leaf48 P v0 v3 v6 v12 v14
                        · exact leaf109 P v1 v8 v9 v10 v11 v14
                  · by_cases v11 : P 11
                    · exact leaf69 P v0 v3 v6 v11 v12
                    · by_cases v14 : P 14
                      · exact leaf48 P v0 v3 v6 v12 v14
                      · exact leaf51 P v1 v5 v9 v10 v11 v14
            · by_cases v9 : P 9
              · by_cases v2 : P 2
                · exact leaf24 P v0 v2 v3 v9 v12
                · by_cases v5 : P 5
                  · by_cases v13 : P 13
                    · exact leaf119 P v0 v3 v5 v9 v12 v13
                    · by_cases v11 : P 11
                      · exact leaf96 P v0 v3 v5 v9 v11 v12
                      · exact leaf20 P v1 v2 v6 v11 v13
                  · exact leaf29 P v1 v2 v4 v5 v6
              · by_cases v5 : P 5
                · by_cases v8 : P 8
                  · exact leaf37 P v0 v3 v5 v8 v12
                  · by_cases v13 : P 13
                    · by_cases v7 : P 7
                      · exact leaf65 P v0 v3 v5 v7 v13
                      · exact leaf70 P v1 v4 v6 v7 v9
                    · exact leaf34 P v1 v6 v8 v9 v13
                · by_cases v10 : P 10
                  · by_cases v2 : P 2
                    · by_cases v7 : P 7
                      · by_cases v8 : P 8
                        · exact leaf7 P v0 v2 v8 v10
                        · by_cases v13 : P 13
                          · exact leaf114 P v0 v2 v3 v7 v10 v13
                          · exact leaf34 P v1 v6 v8 v9 v13
                      · exact leaf70 P v1 v4 v6 v7 v9
                    · exact leaf29 P v1 v2 v4 v5 v6
                  · exact leaf102 P v1 v4 v5 v6 v9 v10
          · by_cases v10 : P 10
            · by_cases v6 : P 6
              · exact leaf13 P v0 v3 v6 v10
              · by_cases v2 : P 2
                · by_cases v7 : P 7
                  · by_cases v13 : P 13
                    · exact leaf114 P v0 v2 v3 v7 v10 v13
                    · by_cases v8 : P 8
                      · exact leaf7 P v0 v2 v8 v10
                      · by_cases v9 : P 9
                        · exact leaf43 P v0 v2 v7 v9 v10
                        · exact leaf34 P v1 v6 v8 v9 v13
                  · by_cases v8 : P 8
                    · exact leaf7 P v0 v2 v8 v10
                    · exact leaf6 P v1 v7 v8 v12
                · by_cases v13 : P 13
                  · by_cases v5 : P 5
                    · by_cases v7 : P 7
                      · exact leaf65 P v0 v3 v5 v7 v13
                      · by_cases v8 : P 8
                        · by_cases v9 : P 9
                          · exact leaf74 P v0 v5 v8 v9 v10 v13
                          · exact leaf70 P v1 v4 v6 v7 v9
                        · exact leaf6 P v1 v7 v8 v12
                    · exact leaf29 P v1 v2 v4 v5 v6
                  · exact leaf76 P v1 v2 v6 v12 v13
            · exact leaf17 P v1 v4 v10 v12
        · by_cases v2 : P 2
          · by_cases v10 : P 10
            · by_cases v8 : P 8
              · exact leaf7 P v0 v2 v8 v10
              · by_cases v7 : P 7
                · by_cases v9 : P 9
                  · exact leaf43 P v0 v2 v7 v9 v10
                  · by_cases v6 : P 6
                    · by_cases v11 : P 11
                      · exact leaf35 P v0 v6 v7 v10 v11
                      · exact leaf25 P v1 v3 v8 v9 v11
                    · exact leaf97 P v1 v3 v6 v8 v9
                · exact leaf57 P v1 v3 v4 v7 v8
            · exact leaf10 P v1 v3 v4 v10
          · by_cases v10 : P 10
            · by_cases v13 : P 13
              · by_cases v9 : P 9
                · by_cases v5 : P 5
                  · by_cases v7 : P 7
                    · exact leaf87 P v0 v5 v7 v9 v10 v13
                    · by_cases v8 : P 8
                      · exact leaf74 P v0 v5 v8 v9 v10 v13
                      · exact leaf57 P v1 v3 v4 v7 v8
                  · exact leaf79 P v1 v2 v3 v4 v5
                · exact leaf63 P v1 v2 v3 v4 v9
              · exact leaf99 P v1 v2 v3 v4 v13
            · exact leaf10 P v1 v3 v4 v10
  · by_cases v1 : P 1
    · by_cases v4 : P 4
      · by_cases v8 : P 8
        · by_cases v2 : P 2
          · by_cases v3 : P 3
            · by_cases v9 : P 9
              · exact leaf31 P v1 v2 v4 v9
              · by_cases v6 : P 6
                · exact leaf4 P v1 v4 v6 v8
                · by_cases v5 : P 5
                  · exact leaf60 P v1 v3 v4 v5 v8
                  · by_cases v7 : P 7
                    · exact leaf110 P v1 v2 v3 v4 v7
                    · by_cases v13 : P 13
                      · exact leaf92 P v1 v2 v4 v8 v13
                      · exact leaf100 P v0 v5 v6 v7 v9 v13
            · by_cases v12 : P 12
              · by_cases v5 : P 5
                · exact leaf12 P v1 v2 v5 v12
                · by_cases v10 : P 10
                  · exact leaf19 P v1 v2 v4 v10
                  · by_cases v7 : P 7
                    · exact leaf73 P v1 v2 v7 v8 v12
                    · by_cases v9 : P 9
                      · exact leaf31 P v1 v2 v4 v9
                      · by_cases v6 : P 6
                        · exact leaf4 P v1 v4 v6 v8
                        · by_cases v13 : P 13
                          · exact leaf92 P v1 v2 v4 v8 v13
                          · exact leaf100 P v0 v5 v6 v7 v9 v13
              · by_cases v6 : P 6
                · exact leaf4 P v1 v4 v6 v8
                · by_cases v10 : P 10
                  · exact leaf19 P v1 v2 v4 v10
                  · exact leaf61 P v0 v3 v6 v10 v12
          · by_cases v3 : P 3
            · by_cases v6 : P 6
              · exact leaf4 P v1 v4 v6 v8
              · by_cases v9 : P 9
                · exact leaf89 P v1 v3 v4 v8 v9
                · by_cases v5 : P 5
                  · exact leaf60 P v1 v3 v4 v5 v8
                  · exact leaf47 P v0 v2 v5 v6 v9
            · by_cases v12 : P 12
              · by_cases v5 : P 5
                · exact leaf72 P v1 v4 v5 v8 v12
                · by_cases v6 : P 6
                  · exact leaf4 P v1 v4 v6 v8
                  · by_cases v9 : P 9
                    · by_cases v11 : P 11
                      · exact leaf91 P v1 v4 v8 v9 v11 v12
                      · exact leaf85 P v0 v2 v3 v5 v6 v11
                    · exact leaf47 P v0 v2 v5 v6 v9
              · exact leaf15 P v0 v2 v3 v12
        · by_cases v2 : P 2
          · by_cases v9 : P 9
            · exact leaf31 P v1 v2 v4 v9
            · by_cases v6 : P 6
              · by_cases v5 : P 5
                · by_cases v12 : P 12
                  · exact leaf12 P v1 v2 v5 v12
                  · by_cases v10 : P 10
                    · exact leaf19 P v1 v2 v4 v10
                    · by_cases v3 : P 3
                      · by_cases v13 : P 13
                        · exact leaf36 P v1 v3 v4 v5 v13
                        · exact leaf11 P v0 v8 v12 v13
                      · exact leaf66 P v0 v3 v8 v9 v10
                · by_cases v10 : P 10
                  · exact leaf19 P v1 v2 v4 v10
                  · by_cases v3 : P 3
                    · by_cases v11 : P 11
                      · exact leaf55 P v1 v3 v6 v11
                      · exact leaf44 P v0 v5 v8 v11
                    · exact leaf66 P v0 v3 v8 v9 v10
              · exact leaf26 P v0 v6 v8 v9
          · by_cases v12 : P 12
            · by_cases v5 : P 5
              · by_cases v9 : P 9
                · exact leaf49 P v1 v4 v5 v9 v12
                · by_cases v6 : P 6
                  · exact leaf93 P v1 v4 v5 v6 v12
                  · exact leaf26 P v0 v6 v8 v9
              · by_cases v3 : P 3
                · by_cases v9 : P 9
                  · exact leaf14 P v1 v3 v9 v12
                  · by_cases v6 : P 6
                    · by_cases v11 : P 11
                      · exact leaf55 P v1 v3 v6 v11
                      · exact leaf44 P v0 v5 v8 v11
                    · exact leaf26 P v0 v6 v8 v9
                · exact leaf75 P v0 v2 v3 v5 v8
            · by_cases v3 : P 3
              · by_cases v6 : P 6
                · by_cases v11 : P 11
                  · exact leaf55 P v1 v3 v6 v11
                  · by_cases v5 : P 5
                    · by_cases v13 : P 13
                      · exact leaf36 P v1 v3 v4 v5 v13
                      · exact leaf11 P v0 v8 v12 v13
                    · exact leaf44 P v0 v5 v8 v11
                · exact leaf98 P v0 v6 v8 v12
              · exact leaf15 P v0 v2 v3 v12
      · by_cases v2 : P 2
        · by_cases v8 : P 8
          · by_cases v3 : P 3
            · by_cases v9 : P 9
              · exact leaf46 P v1 v2 v3 v9
              · by_cases v6 : P 6
                · exact leaf21 P v1 v3 v6 v8
                · exact leaf8 P v0 v4 v6 v9
            · by_cases v7 : P 7
              · by_cases v12 : P 12
                · exact leaf73 P v1 v2 v7 v8 v12
                · by_cases v6 : P 6
                  · exact leaf50 P v1 v2 v6 v7 v8
                  · by_cases v9 : P 9
                    · by_cases v5 : P 5
                      · exact leaf83 P v1 v2 v5 v7 v9
                      · by_cases v14 : P 14
                        · exact leaf116 P v1 v2 v7 v8 v9 v14
                        · exact leaf108 P v0 v3 v4 v5 v6 v14
                    · exact leaf8 P v0 v4 v6 v9
              · by_cases v10 : P 10
                · by_cases v12 : P 12
                  · exact leaf78 P v1 v2 v8 v10 v12
                  · exact leaf39 P v0 v3 v4 v7 v12
                · exact leaf80 P v0 v3 v4 v7 v10
          · by_cases v5 : P 5
            · by_cases v9 : P 9
              · by_cases v12 : P 12
                · exact leaf12 P v1 v2 v5 v12
                · by_cases v3 : P 3
                  · exact leaf46 P v1 v2 v3 v9
                  · by_cases v7 : P 7
                    · exact leaf83 P v1 v2 v5 v7 v9
                    · exact leaf39 P v0 v3 v4 v7 v12
              · by_cases v6 : P 6
                · by_cases v10 : P 10
                  · exact leaf103 P v1 v2 v5 v6 v10
                  · exact leaf117 P v0 v4 v9 v10
                · exact leaf8 P v0 v4 v6 v9
            · exact leaf5 P v0 v4 v5 v8
        · by_cases v3 : P 3
          · by_cases v8 : P 8
            · by_cases v6 : P 6
              · exact leaf21 P v1 v3 v6 v8
              · by_cases v9 : P 9
                · by_cases v10 : P 10
                  · exact leaf64 P v1 v3 v8 v9 v10
                  · exact leaf27 P v0 v2 v4 v10
                · exact leaf8 P v0 v4 v6 v9
            · by_cases v5 : P 5
              · by_cases v6 : P 6
                · by_cases v11 : P 11
                  · exact leaf55 P v1 v3 v6 v11
                  · exact leaf86 P v0 v2 v4 v8 v11
                · by_cases v9 : P 9
                  · by_cases v12 : P 12
                    · exact leaf14 P v1 v3 v9 v12
                    · exact leaf98 P v0 v6 v8 v12
                  · exact leaf8 P v0 v4 v6 v9
              · exact leaf5 P v0 v4 v5 v8
          · by_cases v5 : P 5
            · by_cases v10 : P 10
              · by_cases v12 : P 12
                · by_cases v7 : P 7
                  · by_cases v11 : P 11
                    · by_cases v6 : P 6
                      · exact leaf41 P v1 v6 v7 v10 v12
                      · by_cases v9 : P 9
                        · exact leaf105 P v1 v5 v7 v9 v11 v12
                        · exact leaf8 P v0 v4 v6 v9
                    · exact leaf118 P v0 v2 v3 v4 v11
                  · exact leaf53 P v0 v2 v3 v4 v7
                · exact leaf15 P v0 v2 v3 v12
              · exact leaf27 P v0 v2 v4 v10
            · exact leaf120 P v0 v2 v4 v5
    · by_cases v2 : P 2
      · by_cases v12 : P 12
        · by_cases v6 : P 6
          · by_cases v3 : P 3
            · by_cases v5 : P 5
              · exact leaf32 P v2 v3 v5 v6 v12
              · exact leaf23 P v0 v1 v5
            · exact leaf3 P v0 v1 v3
          · exact leaf38 P v0 v1 v6
        · exact leaf59 P v0 v1 v12
      · exact leaf1 P v0 v1 v2

#print axioms covering
end Green17Orientation15
