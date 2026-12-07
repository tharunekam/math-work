import PathMemo

/-! Literal checks of the first eight maximum-path orders. -/
namespace W402.LongestPath.SmallWire

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def read3 : Read := fun position _ =>
  match position with
  | 0 => some (.pivot 0 (fun i => if i = 0 then [[2,1]] else []), 0)
  | 1 => some (.pivot 0 (fun i => if i = 0 then [[2,1]] else []), 0)
  | 2 => some (.pivot 1 (fun i => if i = 1 then [[0,2]] else []), 0)
  | _ => none

private def machine3 := program 3 2 (fun i => ([] : List Nat).contains i) read3
theorem checked3 : (machine3.visit 128 (pathDiagram 3) ⟨0,0,.empty⟩).isSome = true := by
  decide +kernel

private def read4 : Read := fun position _ =>
  match position with
  | 0 => some (.pivot 0 (fun i => if i = 0 then [[3,2,1]] else []), 0)
  | 1 => some (.pivot 3 (fun i => if i = 3 then [[0,1,2]] else []), 0)
  | _ => none

private def machine4 := program 4 2 (fun i => ([] : List Nat).contains i) read4
theorem checked4 : (machine4.visit 128 (pathDiagram 4) ⟨0,0,.empty⟩).isSome = true := by
  decide +kernel

private def read5 : Read := fun position _ =>
  match position with
  | 0 => some (.pivot 0 (fun i => if i = 0 then [[4,3,2,1]] else []), 0)
  | 1 => some (.pivot 0 (fun i => if i = 0 then [[4,3,2,1]] else []), 0)
  | 2 => some (.pivot 1 (fun i => if i = 1 then [[4,3,2,0]] else []), 0)
  | 3 => some (.pivot 0 (fun i => if i = 0 then [[4,3,2,1]] else []), 0)
  | 4 => some (.pivot 1 (fun i => if i = 1 then [[0,4,3,2]] else []), 0)
  | _ => none

private def machine5 := program 5 3 (fun i => ([] : List Nat).contains i) read5
theorem checked5 : (machine5.visit 128 (pathDiagram 5) ⟨0,0,.empty⟩).isSome = true := by
  decide +kernel

private def read6 : Read := fun position _ =>
  match position with
  | 0 => some (.pivot 0 (fun i => if i = 0 then [[5,4,3,2,1]] else []), 0)
  | 1 => some (.pivot 0 (fun i => if i = 0 then [[5,4,3,2,1]] else []), 0)
  | 2 => some (.pivot 1 (fun i => if i = 1 then [[5,4,3,2,0]] else []), 0)
  | 3 => some (.pivot 3 (fun i => if i = 3 then [[2,0,1,5,4]] else []), 0)
  | 4 => some (.pivot 4 (fun i => if i = 4 then [[5,1,0,2,3]] else []), 0)
  | 5 => some (.pivot 1 (fun i => if i = 1 then [[0,5,4,3,2]] else []), 0)
  | 6 => some (.reference 3 (fun i => ([1,0,2,3,4,5] : List Nat)[i]?.getD 0), 0)
  | 7 => some (.pivot 0 (fun i => if i = 0 then [[5,4,3,2,1]] else []), 0)
  | 8 => some (.pivot 5 (fun i => if i = 5 then [[0,1,2,3,4]] else []), 0)
  | 9 => some (.reference 1 (fun i => ([5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 10 => some (.reference 1 (fun i => ([0,5,4,3,2,1] : List Nat)[i]?.getD 0), 0)
  | 11 => some (.pivot 0 (fun i => if i = 0 then [[5,4,3,2,1]] else []), 0)
  | 12 => some (.pivot 1 (fun i => if i = 1 then [[0,5,4,3,2]] else []), 0)
  | 13 => some (.reference 1 (fun i => ([1,2,3,4,5,0] : List Nat)[i]?.getD 0), 0)
  | 14 => some (.reference 7 (fun i => ([5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 15 => some (.reference 5 (fun i => ([0,1,2,3,4,5] : List Nat)[i]?.getD 0), 0)
  | 16 => some (.reference 7 (fun i => ([0,1,2,3,4,5] : List Nat)[i]?.getD 0), 0)
  | _ => none

private def machine6 := program 6 5 (fun i => ([1,3,5,7] : List Nat).contains i) read6
theorem checked6 : (machine6.visit 128 (pathDiagram 6) ⟨0,0,.empty⟩).isSome = true := by
  decide +kernel

private def read7 : Read := fun position _ =>
  match position with
  | 0 => some (.pivot 0 (fun i => if i = 0 then [[6,5,4,3,2,1]] else []), 0)
  | 1 => some (.pivot 0 (fun i => if i = 0 then [[6,5,4,3,2,1]] else []), 0)
  | 2 => some (.pivot 1 (fun i => if i = 1 then [[6,5,4,3,2,0]] else []), 0)
  | 3 => some (.pivot 6 (fun i => if i = 6 then [[0,1,2,3,4,5]] else []), 0)
  | 4 => some (.pivot 3 (fun i => if i = 3 then [[2,0,1,5,6,4]] else []), 0)
  | 5 => some (.pivot 6 (fun i => if i = 6 then [[0,1,2,3,4,5]] else []), 0)
  | 6 => some (.pivot 3 (fun i => if i = 3 then [[2,0,1,6,5,4]] else []), 0)
  | 7 => some (.pivot 5 (fun i => if i = 5 then [[6,1,0,2,3,4]] else []), 0)
  | 8 => some (.reference 4 (fun i => ([0,2,1,6,5,3,4] : List Nat)[i]?.getD 0), 0)
  | 9 => some (.pivot 1 (fun i => if i = 1 then [[6,5,4,3,2,0]] else []), 0)
  | 10 => some (.reference 3 (fun i => ([1,0,2,3,4,5,6] : List Nat)[i]?.getD 0), 0)
  | 11 => some (.pivot 1 (fun i => if i = 1 then [[0,6,5,4,3,2]] else []), 0)
  | 12 => some (.reference 6 (fun i => ([1,0,2,3,4,5,6] : List Nat)[i]?.getD 0), 0)
  | 13 => some (.pivot 0 (fun i => if i = 0 then [[6,5,4,3,2,1]] else []), 0)
  | 14 => some (.pivot 3 (fun i => if i = 3 then [[6,5,4,0,1,2]] else []), 0)
  | 15 => some (.pivot 6 (fun i => if i = 6 then [[0,1,2,3,4,5]] else []), 0)
  | 16 => some (.pivot 5 (fun i => if i = 5 then [[2,3,4,0,1,6]] else []), 0)
  | 17 => some (.reference 16 (fun i => ([3,2,1,0,4,5,6] : List Nat)[i]?.getD 0), 0)
  | 18 => some (.pivot 2 (fun i => if i = 2 then [[6,5,3,4,0,1]] else []), 0)
  | 19 => some (.pivot 6 (fun i => if i = 6 then [[0,1,2,3,4,5]] else []), 0)
  | 20 => some (.reference 16 (fun i => ([2,3,4,0,1,6,5] : List Nat)[i]?.getD 0), 0)
  | 21 => some (.pivot 1 (fun i => if i = 1 then [[6,5,0,4,3,2]] else []), 0)
  | 22 => some (.reference 18 (fun i => ([1,2,3,4,0,5,6] : List Nat)[i]?.getD 0), 0)
  | 23 => some (.pivot 6 (fun i => if i = 6 then [[0,1,2,3,4,5]] else []), 0)
  | 24 => some (.reference 1 (fun i => ([0,6,5,4,3,2,1] : List Nat)[i]?.getD 0), 0)
  | 25 => some (.reference 13 (fun i => ([6,5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 26 => some (.reference 11 (fun i => ([4,6,5,0,1,2,3] : List Nat)[i]?.getD 0), 0)
  | 27 => some (.pivot 0 (fun i => if i = 0 then [[6,5,4,3,2,1]] else []), 0)
  | 28 => some (.pivot 1 (fun i => if i = 1 then [[0,6,5,4,3,2]] else []), 0)
  | 29 => some (.reference 1 (fun i => ([1,2,3,4,5,6,0] : List Nat)[i]?.getD 0), 0)
  | 30 => some (.reference 23 (fun i => ([6,5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 31 => some (.reference 11 (fun i => ([0,1,2,3,4,5,6] : List Nat)[i]?.getD 0), 0)
  | 32 => some (.reference 23 (fun i => ([0,1,2,3,4,5,6] : List Nat)[i]?.getD 0), 0)
  | _ => none

private def machine7 := program 7 6 (fun i => ([1,3,4,6,11,13,16,18,23] : List Nat).contains i) read7
theorem checked7 : (machine7.visit 128 (pathDiagram 7) ⟨0,0,.empty⟩).isSome = true := by
  decide +kernel

private def read8 : Read := fun position _ =>
  match position with
  | 0 => some (.pivot 0 (fun i => if i = 0 then [[7,6,5,4,3,2,1]] else []), 0)
  | 1 => some (.pivot 0 (fun i => if i = 0 then [[7,6,5,4,3,2,1]] else []), 0)
  | 2 => some (.pivot 1 (fun i => if i = 1 then [[7,6,5,4,3,2,0]] else []), 0)
  | 3 => some (.pivot 4 (fun i => if i = 4 then [[7,6,5,1,0,2,3]] else []), 0)
  | 4 => some (.pivot 7 (fun i => if i = 7 then [[0,1,2,3,4,5,6]] else []), 0)
  | 5 => some (.pivot 6 (fun i => if i = 6 then [[4,5,1,0,2,3,7]] else []), 0)
  | 6 => some (.pivot 7 (fun i => if i = 7 then [[0,1,2,3,4,5,6]] else []), 0)
  | 7 => some (.pivot 7 (fun i => if i = 7 then [[0,1,2,3,4,5,6]] else []), 0)
  | 8 => some (.reference 3 (fun i => ([0,1,2,3,7,6,5,4] : List Nat)[i]?.getD 0), 0)
  | 9 => some (.pivot 1 (fun i => if i = 1 then [[7,6,5,4,3,2,0]] else []), 0)
  | 10 => some (.reference 3 (fun i => ([1,0,2,3,4,5,6,7] : List Nat)[i]?.getD 0), 0)
  | 11 => some (.pivot 1 (fun i => if i = 1 then [[7,6,5,4,3,2,0]] else []), 0)
  | 12 => some (.reference 7 (fun i => ([1,0,2,3,4,5,6,7] : List Nat)[i]?.getD 0), 0)
  | 13 => some (.pivot 0 (fun i => if i = 0 then [[7,6,5,4,3,2,1]] else []), 0)
  | 14 => some (.pivot 3 (fun i => if i = 3 then [[7,6,5,4,0,1,2]] else []), 0)
  | 15 => some (.pivot 7 (fun i => if i = 7 then [[0,1,2,3,4,5,6]] else []), 0)
  | 16 => some (.pivot 2 (fun i => if i = 2 then [[0,1,7,6,5,4,3]] else []), 0)
  | 17 => some (.pivot 6 (fun i => if i = 6 then [[0,1,7,2,3,4,5]] else []), 0)
  | 18 => some (.reference 16 (fun i => ([3,2,1,0,4,5,6,7] : List Nat)[i]?.getD 0), 0)
  | 19 => some (.reference 1 (fun i => ([7,6,5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 20 => some (.pivot 2 (fun i => if i = 2 then [[7,6,5,3,4,0,1]] else []), 0)
  | 21 => some (.pivot 7 (fun i => if i = 7 then [[0,1,2,3,4,5,6]] else []), 0)
  | 22 => some (.reference 17 (fun i => ([2,3,4,0,1,7,6,5] : List Nat)[i]?.getD 0), 0)
  | 23 => some (.reference 1 (fun i => ([7,6,5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 24 => some (.pivot 1 (fun i => if i = 1 then [[7,6,5,0,4,3,2]] else []), 0)
  | 25 => some (.reference 20 (fun i => ([1,2,3,4,0,5,6,7] : List Nat)[i]?.getD 0), 0)
  | 26 => some (.pivot 0 (fun i => if i = 0 then [[7,6,5,4,3,2,1]] else []), 0)
  | 27 => some (.pivot 4 (fun i => if i = 4 then [[7,6,5,0,1,2,3]] else []), 0)
  | 28 => some (.pivot 7 (fun i => if i = 7 then [[0,1,2,3,4,5,6]] else []), 0)
  | 29 => some (.reference 13 (fun i => ([0,1,7,6,5,4,3,2] : List Nat)[i]?.getD 0), 0)
  | 30 => some (.pivot 6 (fun i => if i = 6 then [[3,4,5,0,1,2,7]] else []), 0)
  | 31 => some (.reference 1 (fun i => ([6,7,2,1,0,5,4,3] : List Nat)[i]?.getD 0), 0)
  | 32 => some (.reference 13 (fun i => ([7,6,5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 33 => some (.reference 1 (fun i => ([4,3,2,1,0,5,6,7] : List Nat)[i]?.getD 0), 0)
  | 34 => some (.pivot 3 (fun i => if i = 3 then [[7,6,4,5,0,1,2]] else []), 0)
  | 35 => some (.pivot 7 (fun i => if i = 7 then [[0,1,2,3,4,5,6]] else []), 0)
  | 36 => some (.reference 13 (fun i => ([0,1,7,6,5,4,3,2] : List Nat)[i]?.getD 0), 0)
  | 37 => some (.reference 13 (fun i => ([7,6,4,3,2,1,0,5] : List Nat)[i]?.getD 0), 0)
  | 38 => some (.reference 1 (fun i => ([3,2,1,0,5,4,6,7] : List Nat)[i]?.getD 0), 0)
  | 39 => some (.reference 9 (fun i => ([0,1,2,3,4,5,6,7] : List Nat)[i]?.getD 0), 0)
  | 40 => some (.reference 24 (fun i => ([0,1,2,3,4,5,6,7] : List Nat)[i]?.getD 0), 0)
  | 41 => some (.pivot 1 (fun i => if i = 1 then [[7,6,0,5,4,3,2]] else []), 0)
  | 42 => some (.reference 34 (fun i => ([1,2,3,4,5,0,6,7] : List Nat)[i]?.getD 0), 0)
  | 43 => some (.reference 1 (fun i => ([1,2,3,4,5,0,6,7] : List Nat)[i]?.getD 0), 0)
  | 44 => some (.pivot 7 (fun i => if i = 7 then [[0,1,2,3,4,5,6]] else []), 0)
  | 45 => some (.reference 26 (fun i => ([7,6,5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 46 => some (.reference 13 (fun i => ([7,6,5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | _ => none

private def machine8 := program 8 6 (fun i => ([1,3,7,9,13,16,17,20,24,26,34] : List Nat).contains i) read8
theorem checked8 : (machine8.visit 128 (pathDiagram 8) ⟨0,0,.empty⟩).isSome = true := by
  decide +kernel

private def read9 : Read := fun position _ =>
  match position with
  | 0 => some (.pivot 0 (fun i => if i = 0 then [[8,7,6,5,4,3,2,1]] else []), 0)
  | 1 => some (.pivot 0 (fun i => if i = 0 then [[8,7,6,5,4,3,2,1]] else []), 0)
  | 2 => some (.pivot 1 (fun i => if i = 1 then [[8,7,6,5,4,3,2,0]] else []), 0)
  | 3 => some (.pivot 8 (fun i => if i = 8 then [[0,1,2,3,4,5,6,7]] else []), 0)
  | 4 => some (.pivot 7 (fun i => if i = 7 then [[0,1,2,3,4,5,6,8]] else []), 0)
  | 5 => some (.pivot 4 (fun i => if i = 4 then [[8,7,6,5,1,0,2,3]] else []), 0)
  | 6 => some (.pivot 5 (fun i => if i = 5 then [[8,7,6,1,0,2,3,4]] else []), 0)
  | 7 => some (.pivot 8 (fun i => if i = 8 then [[0,1,2,3,4,5,6,7]] else []), 0)
  | 8 => some (.pivot 4 (fun i => if i = 4 then [[0,1,2,3,8,7,6,5]] else []), 0)
  | 9 => some (.pivot 4 (fun i => if i = 4 then [[8,7,6,1,0,2,3,5]] else []), 0)
  | 10 => some (.pivot 8 (fun i => if i = 8 then [[0,1,2,3,4,5,6,7]] else []), 0)
  | 11 => some (.pivot 7 (fun i => if i = 7 then [[0,1,2,3,4,5,6,8]] else []), 0)
  | 12 => some (.pivot 1 (fun i => if i = 1 then [[8,7,6,5,4,3,2,0]] else []), 0)
  | 13 => some (.reference 3 (fun i => ([1,0,2,3,4,5,6,7,8] : List Nat)[i]?.getD 0), 0)
  | 14 => some (.pivot 1 (fun i => if i = 1 then [[8,7,6,5,4,3,2,0]] else []), 0)
  | 15 => some (.reference 6 (fun i => ([1,0,2,3,4,5,6,7,8] : List Nat)[i]?.getD 0), 0)
  | 16 => some (.pivot 0 (fun i => if i = 0 then [[8,7,6,5,4,3,2,1]] else []), 0)
  | 17 => some (.pivot 8 (fun i => if i = 8 then [[0,1,2,3,4,5,6,7]] else []), 0)
  | 18 => some (.pivot 2 (fun i => if i = 2 then [[3,8,7,6,5,4,0,1]] else []), 0)
  | 19 => some (.pivot 5 (fun i => if i = 5 then [[4,0,1,2,3,8,7,6]] else []), 0)
  | 20 => some (.reference 1 (fun i => ([8,7,6,5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 21 => some (.pivot 1 (fun i => if i = 1 then [[8,7,6,5,0,4,3,2]] else []), 0)
  | 22 => some (.reference 17 (fun i => ([1,2,3,4,0,5,6,7,8] : List Nat)[i]?.getD 0), 0)
  | 23 => some (.pivot 1 (fun i => if i = 1 then [[0,8,7,6,5,4,3,2]] else []), 0)
  | 24 => some (.reference 18 (fun i => ([1,2,3,4,0,8,7,6,5] : List Nat)[i]?.getD 0), 0)
  | 25 => some (.pivot 8 (fun i => if i = 8 then [[0,1,2,3,4,5,6,7]] else []), 0)
  | 26 => some (.reference 16 (fun i => ([0,8,7,6,5,4,3,2,1] : List Nat)[i]?.getD 0), 0)
  | 27 => some (.pivot 0 (fun i => if i = 0 then [[8,7,6,5,4,3,2,1]] else []), 0)
  | 28 => some (.pivot 1 (fun i => if i = 1 then [[4,3,2,8,7,6,5,0]] else []), 0)
  | 29 => some (.reference 1 (fun i => ([0,1,2,3,4,5,6,7,8] : List Nat)[i]?.getD 0), 0)
  | 30 => some (.reference 16 (fun i => ([8,7,6,5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 31 => some (.reference 1 (fun i => ([8,7,6,5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 32 => some (.pivot 0 (fun i => if i = 0 then [[8,7,6,5,4,3,2,1]] else []), 0)
  | 33 => some (.pivot 5 (fun i => if i = 5 then [[8,7,6,0,1,2,3,4]] else []), 0)
  | 34 => some (.pivot 8 (fun i => if i = 8 then [[0,1,2,3,4,5,6,7]] else []), 0)
  | 35 => some (.reference 25 (fun i => ([0,1,2,8,7,6,5,4,3] : List Nat)[i]?.getD 0), 0)
  | 36 => some (.reference 25 (fun i => ([8,7,6,5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 37 => some (.reference 1 (fun i => ([5,4,3,2,1,0,6,7,8] : List Nat)[i]?.getD 0), 0)
  | 38 => some (.reference 14 (fun i => ([0,1,2,3,4,5,6,7,8] : List Nat)[i]?.getD 0), 0)
  | 39 => some (.reference 25 (fun i => ([0,1,2,3,4,5,6,7,8] : List Nat)[i]?.getD 0), 0)
  | 40 => some (.pivot 0 (fun i => if i = 0 then [[8,7,6,5,4,3,2,1]] else []), 0)
  | 41 => some (.pivot 1 (fun i => if i = 1 then [[0,8,7,6,5,4,3,2]] else []), 0)
  | 42 => some (.reference 16 (fun i => ([1,2,3,4,5,6,7,8,0] : List Nat)[i]?.getD 0), 0)
  | 43 => some (.reference 18 (fun i => ([0,8,7,6,1,2,3,4,5] : List Nat)[i]?.getD 0), 0)
  | 44 => some (.reference 23 (fun i => ([0,1,2,3,4,5,6,7,8] : List Nat)[i]?.getD 0), 0)
  | 45 => some (.reference 25 (fun i => ([0,1,2,3,4,5,6,7,8] : List Nat)[i]?.getD 0), 0)
  | _ => none

private def machine9 := program 9 6 (fun i => ([1,3,6,14,16,17,18,23,25] : List Nat).contains i) read9
theorem checked9 : (machine9.visit 128 (pathDiagram 9) ⟨0,0,.empty⟩).isSome = true := by
  decide +kernel

private def read10 : Read := fun position _ =>
  match position with
  | 0 => some (.pivot 0 (fun i => if i = 0 then [[9,8,7,6,5,4,3,2,1]] else []), 0)
  | 1 => some (.pivot 0 (fun i => if i = 0 then [[9,8,7,6,5,4,3,2,1]] else []), 0)
  | 2 => some (.pivot 1 (fun i => if i = 1 then [[9,8,7,6,5,4,3,2,0]] else []), 0)
  | 3 => some (.pivot 4 (fun i => if i = 4 then [[9,8,7,6,5,1,0,2,3]] else []), 0)
  | 4 => some (.pivot 9 (fun i => if i = 9 then [[0,1,2,3,4,5,6,7,8]] else []), 0)
  | 5 => some (.pivot 8 (fun i => if i = 8 then [[0,1,2,3,4,5,6,7,9]] else []), 0)
  | 6 => some (.pivot 3 (fun i => if i = 3 then [[9,8,7,6,4,5,1,0,2]] else []), 0)
  | 7 => some (.pivot 9 (fun i => if i = 9 then [[0,1,2,3,4,5,6,7,8]] else []), 0)
  | 8 => some (.pivot 7 (fun i => if i = 7 then [[0,1,2,3,4,6,5,9,8]] else []), 0)
  | 9 => some (.pivot 8 (fun i => if i = 8 then [[0,1,2,3,4,5,6,7,9]] else []), 0)
  | 10 => some (.pivot 3 (fun i => if i = 3 then [[2,0,1,5,6,7,8,9,4]] else []), 0)
  | 11 => some (.pivot 6 (fun i => if i = 6 then [[5,1,0,2,3,4,9,8,7]] else []), 0)
  | 12 => some (.pivot 9 (fun i => if i = 9 then [[0,1,2,3,4,5,6,7,8]] else []), 0)
  | 13 => some (.pivot 3 (fun i => if i = 3 then [[2,0,1,6,7,8,9,5,4]] else []), 0)
  | 14 => some (.pivot 7 (fun i => if i = 7 then [[6,1,0,2,3,4,5,9,8]] else []), 0)
  | 15 => some (.pivot 8 (fun i => if i = 8 then [[0,1,2,3,4,5,6,7,9]] else []), 0)
  | 16 => some (.pivot 9 (fun i => if i = 9 then [[0,1,2,3,4,5,6,7,8]] else []), 0)
  | 17 => some (.pivot 6 (fun i => if i = 6 then [[7,8,9,1,0,2,3,4,5]] else []), 0)
  | 18 => some (.pivot 5 (fun i => if i = 5 then [[4,3,2,0,1,9,8,7,6]] else []), 0)
  | 19 => some (.reference 13 (fun i => ([0,1,2,3,4,5,9,8,7,6] : List Nat)[i]?.getD 0), 0)
  | 20 => some (.pivot 1 (fun i => if i = 1 then [[9,8,7,6,5,4,3,2,0]] else []), 0)
  | 21 => some (.reference 3 (fun i => ([1,0,2,3,4,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 22 => some (.pivot 1 (fun i => if i = 1 then [[9,8,7,6,5,4,3,2,0]] else []), 0)
  | 23 => some (.reference 12 (fun i => ([1,0,2,3,4,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 24 => some (.pivot 4 (fun i => if i = 4 then [[3,2,0,1,9,8,7,6,5]] else []), 0)
  | 25 => some (.pivot 3 (fun i => if i = 3 then [[2,0,1,9,8,7,6,5,4]] else []), 0)
  | 26 => some (.pivot 5 (fun i => if i = 5 then [[9,8,7,6,0,1,2,3,4]] else []), 0)
  | 27 => some (.pivot 1 (fun i => if i = 1 then [[0,9,8,7,6,5,4,3,2]] else []), 0)
  | 28 => some (.reference 17 (fun i => ([1,0,2,3,4,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 29 => some (.reference 24 (fun i => ([1,0,2,3,4,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 30 => some (.pivot 0 (fun i => if i = 0 then [[9,8,7,6,5,4,3,2,1]] else []), 0)
  | 31 => some (.pivot 9 (fun i => if i = 9 then [[0,1,2,3,4,5,6,7,8]] else []), 0)
  | 32 => some (.pivot 1 (fun i => if i = 1 then [[0,4,5,6,7,8,9,3,2]] else []), 0)
  | 33 => some (.pivot 2 (fun i => if i = 2 then [[3,9,8,7,6,5,4,0,1]] else []), 0)
  | 34 => some (.pivot 6 (fun i => if i = 6 then [[5,4,0,1,2,3,9,8,7]] else []), 0)
  | 35 => some (.pivot 6 (fun i => if i = 6 then [[0,1,2,3,4,5,9,8,7]] else []), 0)
  | 36 => some (.pivot 3 (fun i => if i = 3 then [[9,8,7,6,5,4,0,1,2]] else []), 0)
  | 37 => some (.reference 1 (fun i => ([9,8,7,6,5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 38 => some (.pivot 1 (fun i => if i = 1 then [[9,8,7,6,5,0,4,3,2]] else []), 0)
  | 39 => some (.reference 31 (fun i => ([1,2,3,4,0,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 40 => some (.pivot 3 (fun i => if i = 3 then [[9,8,7,6,5,4,0,1,2]] else []), 0)
  | 41 => some (.reference 31 (fun i => ([3,2,1,0,4,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 42 => some (.pivot 1 (fun i => if i = 1 then [[0,4,5,6,7,8,9,3,2]] else []), 0)
  | 43 => some (.pivot 2 (fun i => if i = 2 then [[7,6,5,4,3,9,8,0,1]] else []), 0)
  | 44 => some (.pivot 1 (fun i => if i = 1 then [[0,9,8,7,6,5,4,3,2]] else []), 0)
  | 45 => some (.reference 32 (fun i => ([1,2,3,4,0,9,8,7,6,5] : List Nat)[i]?.getD 0), 0)
  | 46 => some (.reference 42 (fun i => ([1,2,3,4,0,9,8,7,6,5] : List Nat)[i]?.getD 0), 0)
  | 47 => some (.pivot 0 (fun i => if i = 0 then [[9,8,7,6,5,4,3,2,1]] else []), 0)
  | 48 => some (.pivot 9 (fun i => if i = 9 then [[0,1,2,3,4,5,6,7,8]] else []), 0)
  | 49 => some (.pivot 6 (fun i => if i = 6 then [[2,3,4,5,0,1,9,8,7]] else []), 0)
  | 50 => some (.pivot 2 (fun i => if i = 2 then [[0,1,9,8,7,6,5,4,3]] else []), 0)
  | 51 => some (.pivot 4 (fun i => if i = 4 then [[9,8,7,6,5,0,1,2,3]] else []), 0)
  | 52 => some (.reference 30 (fun i => ([2,3,4,5,6,7,8,9,1,0] : List Nat)[i]?.getD 0), 0)
  | 53 => some (.pivot 9 (fun i => if i = 9 then [[0,1,2,3,4,5,6,7,8]] else []), 0)
  | 54 => some (.pivot 4 (fun i => if i = 4 then [[0,1,2,3,9,8,7,6,5]] else []), 0)
  | 55 => some (.reference 1 (fun i => ([4,5,6,7,8,9,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 56 => some (.reference 1 (fun i => ([9,4,3,2,1,0,5,6,7,8] : List Nat)[i]?.getD 0), 0)
  | 57 => some (.pivot 1 (fun i => if i = 1 then [[0,5,6,7,8,9,4,3,2]] else []), 0)
  | 58 => some (.reference 1 (fun i => ([1,2,3,4,9,8,7,6,5,0] : List Nat)[i]?.getD 0), 0)
  | 59 => some (.reference 33 (fun i => ([0,5,6,7,1,2,3,4,9,8] : List Nat)[i]?.getD 0), 0)
  | 60 => some (.reference 49 (fun i => ([0,1,2,3,4,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 61 => some (.reference 1 (fun i => ([9,8,7,6,5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 62 => some (.reference 20 (fun i => ([0,1,2,3,4,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 63 => some (.reference 38 (fun i => ([0,1,2,3,4,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 64 => some (.pivot 1 (fun i => if i = 1 then [[9,8,7,6,0,5,4,3,2]] else []), 0)
  | 65 => some (.reference 48 (fun i => ([1,2,3,4,5,0,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 66 => some (.reference 1 (fun i => ([1,2,3,4,5,0,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 67 => some (.reference 1 (fun i => ([5,0,6,7,8,9,1,2,3,4] : List Nat)[i]?.getD 0), 0)
  | 68 => some (.pivot 4 (fun i => if i = 4 then [[9,8,7,6,5,0,1,2,3]] else []), 0)
  | 69 => some (.reference 48 (fun i => ([4,3,2,1,0,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 70 => some (.reference 30 (fun i => ([0,1,2,3,4,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 71 => some (.reference 42 (fun i => ([5,6,7,8,0,1,2,3,4,9] : List Nat)[i]?.getD 0), 0)
  | 72 => some (.pivot 1 (fun i => if i = 1 then [[0,9,8,7,6,5,4,3,2]] else []), 0)
  | 73 => some (.reference 57 (fun i => ([1,2,3,4,5,0,9,8,7,6] : List Nat)[i]?.getD 0), 0)
  | 74 => some (.reference 1 (fun i => ([1,2,3,4,5,6,7,8,9,0] : List Nat)[i]?.getD 0), 0)
  | 75 => some (.reference 30 (fun i => ([1,2,3,4,5,6,7,8,9,0] : List Nat)[i]?.getD 0), 0)
  | 76 => some (.reference 42 (fun i => ([0,9,8,7,1,2,3,4,5,6] : List Nat)[i]?.getD 0), 0)
  | 77 => some (.reference 1 (fun i => ([0,1,9,8,7,6,5,4,3,2] : List Nat)[i]?.getD 0), 0)
  | 78 => some (.pivot 0 (fun i => if i = 0 then [[9,8,7,6,5,4,3,2,1]] else []), 0)
  | 79 => some (.pivot 5 (fun i => if i = 5 then [[9,8,7,6,0,1,2,3,4]] else []), 0)
  | 80 => some (.pivot 9 (fun i => if i = 9 then [[0,1,2,3,4,5,6,7,8]] else []), 0)
  | 81 => some (.reference 50 (fun i => ([0,1,9,8,7,6,5,4,3,2] : List Nat)[i]?.getD 0), 0)
  | 82 => some (.reference 50 (fun i => ([5,4,9,8,7,6,0,1,2,3] : List Nat)[i]?.getD 0), 0)
  | 83 => some (.reference 1 (fun i => ([9,8,7,6,5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 84 => some (.reference 1 (fun i => ([5,4,3,2,1,0,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 85 => some (.reference 30 (fun i => ([9,8,7,6,5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 86 => some (.reference 22 (fun i => ([0,1,2,3,4,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 87 => some (.reference 64 (fun i => ([0,1,2,3,4,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 88 => some (.reference 30 (fun i => ([0,9,8,7,6,5,4,3,2,1] : List Nat)[i]?.getD 0), 0)
  | 89 => some (.pivot 0 (fun i => if i = 0 then [[9,8,7,6,5,4,3,2,1]] else []), 0)
  | 90 => some (.pivot 9 (fun i => if i = 9 then [[0,1,2,3,4,5,6,7,8]] else []), 0)
  | 91 => some (.reference 53 (fun i => ([0,1,2,3,9,8,7,6,5,4] : List Nat)[i]?.getD 0), 0)
  | 92 => some (.reference 47 (fun i => ([9,8,7,6,5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 93 => some (.reference 1 (fun i => ([9,8,7,6,5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 94 => some (.reference 40 (fun i => ([0,1,2,3,4,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 95 => some (.reference 68 (fun i => ([0,1,2,3,4,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 96 => some (.reference 1 (fun i => ([0,9,8,7,6,5,4,3,2,1] : List Nat)[i]?.getD 0), 0)
  | 97 => some (.pivot 0 (fun i => if i = 0 then [[9,8,7,6,5,4,3,2,1]] else []), 0)
  | 98 => some (.pivot 1 (fun i => if i = 1 then [[0,9,8,7,6,5,4,3,2]] else []), 0)
  | 99 => some (.reference 1 (fun i => ([1,2,3,4,5,6,7,8,9,0] : List Nat)[i]?.getD 0), 0)
  | 100 => some (.reference 30 (fun i => ([1,2,3,4,5,6,7,8,9,0] : List Nat)[i]?.getD 0), 0)
  | 101 => some (.reference 57 (fun i => ([0,9,8,7,6,1,2,3,4,5] : List Nat)[i]?.getD 0), 0)
  | 102 => some (.reference 32 (fun i => ([0,9,8,7,1,2,3,4,5,6] : List Nat)[i]?.getD 0), 0)
  | 103 => some (.reference 89 (fun i => ([9,8,7,6,5,4,3,2,1,0] : List Nat)[i]?.getD 0), 0)
  | 104 => some (.reference 27 (fun i => ([0,1,2,3,4,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 105 => some (.reference 44 (fun i => ([0,1,2,3,4,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 106 => some (.reference 72 (fun i => ([0,1,2,3,4,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 107 => some (.reference 78 (fun i => ([0,1,2,3,4,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | 108 => some (.reference 89 (fun i => ([0,1,2,3,4,5,6,7,8,9] : List Nat)[i]?.getD 0), 0)
  | _ => none

private def machine10 := program 10 7 (fun i => ([1,3,12,13,17,20,22,24,27,30,31,32,33,38,40,42,44,47,48,49,50,53,57,64,68,72,78,89] : List Nat).contains i) read10
theorem checked10 : (machine10.visit 128 (pathDiagram 10) ⟨0,0,.empty⟩).isSome = true := by
  decide +kernel

end W402.LongestPath.SmallWire

#print axioms W402.LongestPath.SmallWire.checked3
#print axioms W402.LongestPath.SmallWire.checked4
#print axioms W402.LongestPath.SmallWire.checked5
#print axioms W402.LongestPath.SmallWire.checked6
#print axioms W402.LongestPath.SmallWire.checked7
#print axioms W402.LongestPath.SmallWire.checked8
#print axioms W402.LongestPath.SmallWire.checked9
#print axioms W402.LongestPath.SmallWire.checked10
