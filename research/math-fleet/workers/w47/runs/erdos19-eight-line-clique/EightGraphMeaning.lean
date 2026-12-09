import AllEightGraphs

namespace Erdos19.EightGraph

abbrev Vertex := Fin 8
abbrev Graph := Nat → Bool

inductive Shape where
  | six | matching | triangle | four | wheel

def tier : Shape → Vertex → Fin 5
  | .matching,i => ⟨([0,0,1,1,2,2,3,4][i.val]!).mod 5, Nat.mod_lt _ (by decide)⟩
  | .triangle,i => ⟨([0,0,0,1,1,2,3,4][i.val]!).mod 5, Nat.mod_lt _ (by decide)⟩
  | .four,i => ⟨([0,0,0,0,1,2,3,4][i.val]!).mod 5, Nat.mod_lt _ (by decide)⟩
  | _,_ => 0

def diagonal (i j : Vertex) : Bool :=
  [(0,2),(0,3),(1,3),(1,4),(2,4)].contains (min i.val j.val,max i.val j.val)

/-- The bit at a pair is specified only when the canonical shape needs it.
True is physical disjointness. The wheel uses geometric rim order. -/
def needed (s : Shape) (i j : Vertex) : Option Bool :=
  if i=j then none else match s with
  | .six => if i.val<6 ∧ j.val<6 then some false else none
  | .wheel => some (diagonal i j)
  | t => if tier t i=tier t j then some true else none

def shape : Outcome → Shape
  | .cover .. => .six
  | .matching .. => .matching
  | .triangleEdge .. => .triangle
  | .four .. => .four
  | .cycle .. => .wheel

def ordering (w : Outcome) : List Nat :=
  let other := (List.range 8).filter fun n => !w.vertices.contains n
  match w with
  | .cover a b => other++[a,b]
  | .cycle a b c d e => [a,c,e,b,d]++other
  | _ => w.vertices++other

def vertex (n : Nat) : Vertex := ⟨n%8,Nat.mod_lt _ (by decide)⟩
def atRow (o : List Nat) (i : Vertex) : Vertex := vertex (o[i.val]!)
def inverseRow (o : List Nat) (j : Vertex) : Vertex := vertex (o.idxOf j.val)

private def every (f : Vertex → Bool) := (List.finRange 8).all f

private theorem each {f : Vertex → Bool} (h : every f=true) (i : Vertex) : f i=true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

def inverseCheck (o : List Nat) := every fun i =>
  decide (inverseRow o (atRow o i)=i ∧ atRow o (inverseRow o i)=i)

def mapped (o : List Nat) (i j : Vertex) := edge (atRow o i).val (atRow o j).val

def semanticCheck (w : Outcome) : Bool :=
  inverseCheck (ordering w) && every (fun i => every fun j =>
    match needed (shape w) i j with
    | none => true
    | some b => w.required.contains (mapped (ordering w) i j,b))

def permutationCheck (o : List Nat) : Bool :=
  inverseCheck o && every (fun i => every fun j =>
    if i=j then true else decide (originalEdge o (edge i.val j.val)=mapped o i j))

/-- Both inverse identities are retained to transport colorings and lines. -/
structure Order where
  f : Vertex → Vertex
  inv : Vertex → Vertex
  left : ∀ i, inv (f i)=i
  right : ∀ i, f (inv i)=i

def orderOf (o : List Nat) (pass : inverseCheck o=true) : Order where
  f := atRow o
  inv := inverseRow o
  left i := (of_decide_eq_true (each pass i)).1
  right i := (of_decide_eq_true (each pass i)).2

def Order.thenOrder (b a : Order) : Order where
  f i := b.f (a.f i)
  inv i := a.inv (b.inv i)
  left i := by rw [b.left,a.left]
  right i := by rw [a.right,b.right]

def Realizes (g : Graph) (o : Order) (s : Shape) : Prop :=
  ∀ i j : Vertex,∀ b : Bool,needed s i j=some b → g (edge (o.f i).val (o.f j).val)=b

theorem real_of_checked {g : Graph} {w : Outcome}
    (verified : semanticCheck w=true) (known : Holds g w.required) :
    ∃ o : Order,Realizes g o (shape w) := by
  obtain ⟨inv,covered⟩:=Bool.and_eq_true_iff.mp verified
  refine ⟨orderOf (ordering w) inv,?_⟩
  intro i j b h
  have entry:=each (each covered i) j
  simp only [h] at entry
  exact known _ (List.contains_iff_mem.mp entry)

theorem real_of_renumbered {g : Graph} {o : List Nat} (verified : permutationCheck o=true)
    {s : Shape} {a : Order} (real : Realizes (relabel g o) a s) :
    ∃ result : Order,Realizes g result s := by
  obtain ⟨inv,numbered⟩:=Bool.and_eq_true_iff.mp verified
  refine ⟨(orderOf o inv).thenOrder a,?_⟩
  intro i j b h
  have ij : i≠j := by rintro rfl; simp [needed] at h
  have diff : a.f i≠a.f j := by
    intro same
    exact ij ((a.left i).symm.trans ((congrArg a.inv same).trans (a.left j)))
  have value:=each (each numbered (a.f i)) (a.f j)
  simp only [if_neg diff,decide_eq_true_eq] at value
  have source:=real i j b h
  unfold relabel at source
  rw [value] at source
  exact source

end Erdos19.EightGraph
