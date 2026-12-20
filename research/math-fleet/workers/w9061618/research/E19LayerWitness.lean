import E19RepresentativeTable
import E19AutomaticExtension

namespace E19LayerWitness
open E19MaskKey E19Transpose E19Unordered E19Select E19AutomaticExtension

def support (rows : List Nat) := rows.foldl (· ||| ·) 0
def width (rows : List Nat) :=
  let occupied := support rows
  (List.range 12).foldl (fun previous i => if occupied.testBit i then i+1 else previous) 0
def minimum (rows : List Nat) := rows.foldl (fun n m => max n (points m).length) 3
def loss (rows : List Nat) := (rows.map fun m =>
  let n := (points m).length; n * (n-1) / 2 - 1).sum

def candidates (rows : List Nat) :=
  extensions (E19RepresentativeTable.table rows (width rows)) (width rows) (minimum rows) (loss rows)

/-- A generator may choose any permutation of the old and new rows. Sorting
the incidence columns for that permutation supplies the point renaming. -/
structure Edge where
  mask : Nat
  order : List Nat
  deriving Repr

private def insertKey (k : Nat) : List Nat → List Nat
  | [] => [k]
  | h :: t => if k ≤ h then k :: h :: t else h :: insertKey k t

private def sortedKeys : List Nat → List Nat
  | [] => []
  | h :: t => insertKey h (sortedKeys t)

private theorem insert_perm (k : Nat) (xs : List Nat) : (insertKey k xs).Perm (k :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons h t ih =>
    by_cases le : k ≤ h
    · simp only [insertKey,if_pos le]; exact List.Perm.refl _
    · simp only [insertKey,if_neg le]
      exact (ih.cons h).trans (List.Perm.swap _ _ _)

private theorem sorted_perm (xs : List Nat) : (sortedKeys xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons h t ih => exact (insert_perm h (sortedKeys t)).trans (ih.cons h)

def reconstruct (rows : List Nat) :=
  let w := width rows
  let columns := sortedKeys ((List.range w).map fun v => key v rows)
  transpose rows.length columns

def valid (parent : List Nat) (layer : List (List Nat)) (edge : Edge) : Bool :=
  let child := edge.mask :: parent
  let w := width edge.order
  (child.isPerm edge.order) && decide (w ≤ 12) &&
    child.all (fun m => decide (m < 2^w)) && layer.contains (reconstruct edge.order)

def checked (parent : List Nat) (layer : List (List Nat)) (edges : List Edge) : Bool :=
  (candidates parent).all (fun m => edges.any (fun edge => edge.mask == m)) &&
  edges.all (valid parent layer)

private theorem wider {x y : List Nat} {w : Nat} (small : w ≤ 12)
    (eq : Equivalent w x y) : Equivalent 12 x y := by
  obtain ⟨f,g,gf,fg,fix,forward,backward⟩ := eq
  exact ⟨f,g,gf,fg,fun x h => fix x (Nat.le_trans small h),forward,backward⟩

theorem edge_sound {parent : List Nat} {layer : List (List Nat)} {e : Edge}
    (check : valid parent layer e = true) :
    reconstruct e.order ∈ layer ∧ Equivalent 12 (e.mask :: parent) (reconstruct e.order) := by
  simp only [valid,Bool.and_eq_true,List.isPerm_iff,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at check
  obtain ⟨⟨⟨perm,small⟩,bounds⟩,mem⟩ := check
  refine ⟨mem,wider small ?_⟩
  exact normalize (width e.order) _ e.order _ perm bounds (sorted_perm _).symm

/-- One certificate covers every numerical extension of this parent,
including masks that different row orders or point choices identify. -/
theorem covers {parent : List Nat} {layer : List (List Nat)} {es : List Edge}
    (pass : checked parent layer es = true) {m : Nat} (candidate : m ∈ candidates parent) :
    ∃ rows ∈ layer, Equivalent 12 (m :: parent) rows := by
  simp only [checked,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at pass
  obtain ⟨e,member,eq⟩ := pass.1 m candidate
  obtain ⟨inside,iso⟩ := edge_sound (pass.2 e member)
  exact ⟨_,inside,eq ▸ iso⟩

end E19LayerWitness
#print axioms E19LayerWitness.edge_sound
#print axioms E19LayerWitness.covers
