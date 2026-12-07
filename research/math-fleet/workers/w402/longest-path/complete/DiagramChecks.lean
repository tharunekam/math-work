import PathPhysical

/-! Finite checks connecting the emitted graph maps and paths to their
mathematical realizations. Function arguments allow different packed encodings. -/
namespace W402.LongestPath

structure Diagram where
  size : Nat
  edge : Nat → Nat → Bool
  marked : Nat → Bool

abbrev Diagram.Real {V : Type*} (d : Diagram) (R : V → V → Prop) (degree : V → Nat) :=
  Named V R degree d.size (fun i j => d.edge i.val j.val = true)
    (fun i => d.marked i.val = true)

def Diagram.checkEmbedding (small large : Diagram) (image : Nat → Nat) : Bool :=
  (List.range small.size).all fun i =>
    decide (image i < large.size ∧ (small.marked i = true → large.marked (image i) = true)) &&
    (List.range small.size).all fun j =>
      decide ((image i = image j → i = j) ∧
        (small.edge i j = true → large.edge (image i) (image j) = true))

theorem Diagram.real_of_embedding {V : Type*} {R : V → V → Prop} {deg : V → Nat}
    {small large : Diagram} (image : Nat → Nat)
    (checked : small.checkEmbedding large image = true) (real : large.Real R deg) :
    Nonempty (small.Real R deg) := by
  unfold Diagram.checkEmbedding at checked
  have outer (i : Fin small.size) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp checked i.val (List.mem_range.mpr i.isLt))
  have info (i : Fin small.size) := of_decide_eq_true (outer i).1
  have pair (i j : Fin small.size) := of_decide_eq_true
    (List.all_eq_true.mp (outer i).2 j.val (List.mem_range.mpr j.isLt))
  let map : Fin small.size ↪ Fin large.size :=
    ⟨fun i => ⟨image i.val, (info i).1⟩,
      fun i j same => Fin.ext ((pair i j).1 (congrArg Fin.val same))⟩
  exact ⟨real.pull map (fun i j h => (pair i j).2 h) (fun i h => (info i).2 h)⟩

def Diagram.checkPath (d : Diagram) (order : Nat) (path : List Nat) : Bool :=
  decide (path.length = order ∧ path.Nodup) &&
    ((path.all fun i => decide (i < d.size)) &&
      decide (path.IsChain fun i j => d.edge i j = true))

def Diagram.label {V : Type*} {R : V → V → Prop} {deg : V → Nat}
    (d : Diagram) (real : d.Real R deg) (fallback : V) (i : Nat) : V :=
  if h : i < d.size then real.name ⟨i, h⟩ else fallback

theorem Diagram.longest_of_checkPath {V : Type*} {R : V → V → Prop} {deg : V → Nat}
    {d : Diagram} (real : d.Real R deg) (fallback : V) {order : Nat} {path : List Nat}
    (checked : d.checkPath order path = true)
    (cap : ∀ ys : List V, ys.Nodup → ys.IsChain R → ys.length ≤ order) :
    Longest R (path.map (d.label real fallback)) := by
  unfold Diagram.checkPath at checked
  have main := Bool.and_eq_true_iff.mp checked
  have sizeAndSimple := of_decide_eq_true main.1
  have records := Bool.and_eq_true_iff.mp main.2
  have linked := of_decide_eq_true records.2
  have inside (i : Nat) (h : i ∈ path) : i < d.size :=
    of_decide_eq_true (List.all_eq_true.mp records.1 i h)
  have injective (i : Nat) (hi : i ∈ path) (j : Nat) (hj : j ∈ path)
      (same : d.label real fallback i = d.label real fallback j) : i = j := by
    have eq : real.name ⟨i, inside i hi⟩ = real.name ⟨j, inside j hj⟩ := by
      simpa only [Diagram.label, dif_pos (inside i hi), dif_pos (inside j hj)] using same
    exact congrArg Fin.val (real.name.injective eq)
  refine ⟨List.Nodup.map_on injective sizeAndSimple.2, (List.isChain_map _).mpr ?_, ?_⟩
  · apply linked.imp_of_mem_imp
    intro i j hi hj edge
    simpa only [Diagram.label, dif_pos (inside i hi), dif_pos (inside j hj)] using
      (real.holds ⟨i, inside i hi⟩ ⟨j, inside j hj⟩ edge)
  · intro ys unique chain
    rw [List.length_map, sizeAndSimple.1]
    exact cap ys unique chain

theorem Diagram.no_unnamed_endpoint_neighbor {V : Type*} {R : V → V → Prop} {deg : V → Nat}
    {d : Diagram} (real : d.Real R deg) (fallback : V) {order u : Nat}
    {prefixList : List Nat} {w : V} (checked : d.checkPath order (prefixList ++ [u]) = true)
    (cap : ∀ ys : List V, ys.Nodup → ys.IsChain R → ys.length ≤ order)
    (edge : R (d.label real fallback u) w) :
    ∃ i ∈ prefixList ++ [u], d.label real fallback i = w := by
  have longest := Diagram.longest_of_checkPath real fallback checked cap
  have atEnd : Longest R (prefixList.map (d.label real fallback) ++ [d.label real fallback u]) := by
    simpa only [List.map_append, List.map_cons, List.map_nil] using longest
  have inPath := atEnd.endpoint_neighbor edge
  apply List.mem_map.mp
  simpa only [List.map_append, List.map_cons, List.map_nil] using inPath

end W402.LongestPath

#print axioms W402.LongestPath.Diagram.real_of_embedding
#print axioms W402.LongestPath.Diagram.longest_of_checkPath
#print axioms W402.LongestPath.Diagram.no_unnamed_endpoint_neighbor
