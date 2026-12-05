prelude
import RamseyTwinTree

namespace Erdos77AdaptiveTwins

def cherry (take color : Bool) : Tree := if take then .node color .leaf .leaf else .leaf

/-- Duplicate an arbitrary subset of the current vertices, with
independently chosen colors on their respective twin edges. -/
def refine : (t : Tree) → (Vertex t→Bool) → (Vertex t→Bool) → Tree
  | .leaf,p,d => cherry (p ()) (d ())
  | .node c a b,p,d => .node c (refine a (fun x => p (.inl x)) (fun x => d (.inl x)))
                         (refine b (fun y => p (.inr y)) (fun y => d (.inr y)))

def ancestor : (t : Tree) → (p d : Vertex t→Bool) → Vertex (refine t p d) → Vertex t
  | .leaf,_,_,_ => ()
  | .node _ a _,p,d,.inl x => .inl (ancestor a (fun v => p (.inl v)) (fun v => d (.inl v)) x)
  | .node _ _ b,p,d,.inr y => .inr (ancestor b (fun v => p (.inr v)) (fun v => d (.inr v)) y)

private def first : (take color : Bool) → Vertex (cherry take color)
  | false,_ => ()
  | true,_ => .inl ()

def oldCopy : (t : Tree) → (p d : Vertex t→Bool) → Vertex t → Vertex (refine t p d)
  | .leaf,p,d,_ => first (p ()) (d ())
  | .node _ a _,p,d,.inl x => .inl (oldCopy a (fun v => p (.inl v)) (fun v => d (.inl v)) x)
  | .node _ _ b,p,d,.inr y => .inr (oldCopy b (fun v => p (.inr v)) (fun v => d (.inr v)) y)

theorem ancestor_oldCopy (t : Tree) (p d : Vertex t→Bool) :
    ∀x,ancestor t p d (oldCopy t p d x)=x := by
  induction t with
  | leaf => intro x;cases x;rfl
  | node c a b ih jh =>
    intro x
    cases x with
    | inl x => exact congrArg Sum.inl (ih _ _ x)
    | inr y => exact congrArg Sum.inr (jh _ _ y)

theorem refine_order (t : Tree) (p d : Vertex t→Bool) :
    leaves (refine t p d)=leaves t+count t p := by
  induction t with
  | leaf => cases h:p () <;> simp [refine,cherry,leaves,count,h]
  | node c a b ih jh =>
    simp only [refine,leaves,count,ih,jh]
    omega

/-- Every edge with distinct old endpoints retains its exact color. -/
theorem refine_preserves_edges (t : Tree) (p d : Vertex t→Bool) :
    ∀x y,ancestor t p d x≠ancestor t p d y →
      edge (refine t p d) x y=edge t (ancestor t p d x) (ancestor t p d y) := by
  induction t with
  | leaf => intro x y ne;exact (ne rfl).elim
  | node c a b ih jh =>
    intro x y diff
    cases x with
    | inl x =>
      cases y with
      | inl y => exact ih _ _ x y (fun h => diff (congrArg Sum.inl h))
      | inr _ => rfl
    | inr x =>
      cases y with
      | inl _ => rfl
      | inr y => exact jh _ _ x y (fun h => diff (congrArg Sum.inr h))

private theorem cherry_pair (p c : Bool) : ∀x y : Vertex (cherry p c),x≠y →
    p=true ∧ edge (cherry p c) x y=c := by
  cases p with
  | false => intro x y ne;cases x;cases y;exact (ne rfl).elim
  | true =>
    intro x y ne
    constructor
    · rfl
    · cases x with
      | inl x =>
        cases y with
        | inl y => cases x;cases y;exact (ne rfl).elim
        | inr _ => rfl
      | inr x =>
        cases y with
        | inl _ => rfl
        | inr y => cases x;cases y;exact (ne rfl).elim

/-- A pair with the same ancestor consists of the two copies of
an enabled vertex, joined by the color chosen at that vertex. -/
theorem refine_twin_edges (t : Tree) (p d : Vertex t→Bool) :
    ∀x y,x≠y → ancestor t p d x=ancestor t p d y →
      p (ancestor t p d x)=true ∧ edge (refine t p d) x y=d (ancestor t p d x) := by
  induction t with
  | leaf => intro x y ne _;exact cherry_pair (p ()) (d ()) x y ne
  | node c a b ih jh =>
    intro x y ne old
    cases x with
    | inl x =>
      cases y with
      | inl y => exact ih _ _ x y (fun h => ne (congrArg Sum.inl h)) (Sum.inl.inj old)
      | inr _ => cases old
    | inr x =>
      cases y with
      | inl _ => cases old
      | inr y => exact jh _ _ x y (fun h => ne (congrArg Sum.inr h)) (Sum.inr.inj old)

end Erdos77AdaptiveTwins

#print axioms Erdos77AdaptiveTwins.ancestor_oldCopy
#print axioms Erdos77AdaptiveTwins.refine_order
#print axioms Erdos77AdaptiveTwins.refine_preserves_edges
#print axioms Erdos77AdaptiveTwins.refine_twin_edges
