import DirectedBlocks
import TrieFastSweep
namespace W40DirectedFast
open W40PackedBoard W40DirectedWorlds W40TrieFastSweep
abbrev unroll := @W40DirectedWorlds.visit

def choose (directions : Nat) (head : Nat) (b : Board) (l : Lit) (bits : Unit → Nat) : Board :=
  if directions.testBit head then putOnce b l (bits ()) else b

private theorem choose_good {v : Nat → Bool} {r : Nat} (directions head : Nat) (b : Board) (l : Lit)
    (bits : Unit → Nat) (ok : Good v r b) (legal : (bits ()).testBit r = true → v l.1 = l.2) :
    Good v r (choose directions head b l bits) := by
  unfold choose
  split
  · rw [putOnce_eq]; exact put_good ok legal
  · exact ok

private theorem force {v : Nat → Bool} {r u : Nat} (snapshot : Board) (ok : Good v r snapshot)
    (l : Lit) (rest : List Lit) (model : modelsClause v (l::rest))
    (bit : (intersectFalse snapshot u rest).testBit r = true) : v l.1 = l.2 := by
  obtain ⟨x,mem,truth⟩ := model
  rcases List.mem_cons.mp mem with eq | inside
  · simpa [←eq] using truth
  · exact False.elim (all_false ok _ bit x inside truth)

def propagate (snapshot : Board) (mask directions : Nat) (c : List Lit) : Board :=
  let send := choose directions
  let f := fun l => col snapshot (neg l)
  match c with
  | [x] => send 0 snapshot x (fun _ => mask)
  | [x,y] =>
    send 1 (send 0 snapshot x (fun _ => f y &&& mask)) y (fun _ => f x &&& mask)
  | [x,y,z] =>
    let a := send 0 snapshot x (fun _ => f y &&& (f z &&& mask))
    let b := send 1 a y (fun _ => f x &&& (f z &&& mask))
    send 2 b z (fun _ => f x &&& (f y &&& mask))
  | [x,y,z,w] =>
    let a := send 0 snapshot x (fun _ => f y &&& (f z &&& (f w &&& mask)))
    let b := send 1 a y (fun _ => f x &&& (f z &&& (f w &&& mask)))
    let c := send 2 b z (fun _ => f x &&& (f y &&& (f w &&& mask)))
    send 3 c w (fun _ => f x &&& (f y &&& (f z &&& mask)))
  | other => W40DirectedWorlds.visit snapshot mask [] other directions snapshot

theorem propagate_good {v : Nat → Bool} {r : Nat} (s : Board) (mask directions : Nat) (c : List Lit)
    (ok : Good v r s) (model : modelsClause v c) : Good v r (propagate s mask directions c) := by
  rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | ⟨t,rest⟩⟩⟩⟩⟩
  · exact W40DirectedWorlds.visit_good ok [] _ _ _ ok model
  · simp only [propagate]
    apply choose_good
    · exact ok
    · exact force (u := mask) s ok x [] (by simpa [modelsClause,List.mem_cons,or_left_comm,or_comm,or_assoc] using model)
  · simp only [propagate]
    apply choose_good
    · apply choose_good
      · exact ok
      · exact force (u := mask) s ok x [y] (by simpa [modelsClause,List.mem_cons,or_left_comm,or_comm,or_assoc] using model)
    · exact force (u := mask) s ok y [x] (by simpa [modelsClause,List.mem_cons,or_left_comm,or_comm,or_assoc] using model)
  · simp only [propagate]
    apply choose_good
    · apply choose_good
      · apply choose_good
        · exact ok
        · exact force (u := mask) s ok x [y,z] (by simpa [modelsClause,List.mem_cons,or_left_comm,or_comm,or_assoc] using model)
      · exact force (u := mask) s ok y [x,z] (by simpa [modelsClause,List.mem_cons,or_left_comm,or_comm,or_assoc] using model)
    · exact force (u := mask) s ok z [x,y] (by simpa [modelsClause,List.mem_cons,or_left_comm,or_comm,or_assoc] using model)
  · simp only [propagate]
    apply choose_good
    · apply choose_good
      · apply choose_good
        · apply choose_good
          · exact ok
          · exact force (u := mask) s ok x [y,z,w] (by simpa [modelsClause,List.mem_cons,or_left_comm,or_comm,or_assoc] using model)
        · exact force (u := mask) s ok y [x,z,w] (by simpa [modelsClause,List.mem_cons,or_left_comm,or_comm,or_assoc] using model)
      · exact force (u := mask) s ok z [x,y,w] (by simpa [modelsClause,List.mem_cons,or_left_comm,or_comm,or_assoc] using model)
    · exact force (u := mask) s ok w [x,y,z] (by simpa [modelsClause,List.mem_cons,or_left_comm,or_comm,or_assoc] using model)
  · exact W40DirectedWorlds.visit_good ok [] _ _ _ ok model

def applyFast (mask : Nat) (b : Board) (rows : List (Nat × Nat)) :=
  rows.foldl (fun s row => propagate s mask row.2 (W40Joint.read row.1)) b

theorem fast_good {v : Nat → Bool} {r : Nat} (modeled : ∀ j,modelsClause v (W40Joint.read j))
    (mask : Nat) (before : Board) (rows : List (Nat × Nat)) (ok : Good v r before) :
    Good v r (applyFast mask before rows) := by
  induction rows generalizing before with
  | nil => exact ok
  | cons x xs ih => exact ih _ (propagate_good before mask x.2 _ ok (modeled x.1))
end W40DirectedFast
#print axioms W40DirectedFast.fast_good
