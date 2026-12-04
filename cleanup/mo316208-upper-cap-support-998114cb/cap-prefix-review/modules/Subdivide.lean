import Std

namespace MO316208Lift

universe u v
variable {α : Type u} {β : Type v}

/-- The ordered edges of the nonempty walk with first vertex a and subsequent vertices xs. -/
def walkEdges (a : α) : List α → List (α × α)
  | [] => []
  | b :: xs => (a,b) :: walkEdges b xs

/-- The tail of a walk after relabeling every vertex and inserting a word at every edge. -/
def subdivideTail (f : α → β) (word : α × α → List β) (a : α) : List α → List β
  | [] => []
  | b :: xs => word (a,b) ++ f b :: subdivideTail f word b xs

def stretchEdge (f : α → β) (word : α × α → List β) (e : α × α) : List (β × β) :=
  walkEdges (f e.1) (word e ++ [f e.2])

theorem walkEdges_append (a b : α) (left right : List α) :
    walkEdges a (left ++ b :: right) =
      walkEdges a (left ++ [b]) ++ walkEdges b right := by
  induction left generalizing a with
  | nil => rfl
  | cons c left ih => simp [walkEdges, ih]

/-- An exact ordered-edge identity, independent of the number or location of the inserted words. -/
theorem edges_subdivide (f : α → β) (word : α × α → List β) (a : α) (xs : List α) :
    walkEdges (f a) (subdivideTail f word a xs) = (walkEdges a xs).flatMap (stretchEdge f word) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    simp only [subdivideTail, walkEdges, List.flatMap_cons, stretchEdge]
    rw [walkEdges_append, ih]

/-- The lifted word contains the relabeled old vertices and all inserted letters, with multiplicities. -/
theorem tail_subdivide_perm (f : α → β) (word : α × α → List β) (a : α) (xs : List α) :
    (subdivideTail f word a xs).Perm (xs.map f ++ (walkEdges a xs).flatMap word) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    simp only [subdivideTail, walkEdges, List.map_cons, List.flatMap_cons]
    exact (List.Perm.append_left _ ((ih b).cons (f b))).trans
      (List.perm_append_comm_assoc (word (a,b)) (f b :: xs.map f) ((walkEdges b xs).flatMap word))

theorem vertices_subdivide (f : α → β) (word : α × α → List β) (a : α) (xs : List α) :
    (f a :: subdivideTail f word a xs).Perm
      ((a :: xs).map f ++ (walkEdges a xs).flatMap word) :=
  (tail_subdivide_perm f word a xs).cons (f a)

/-- Transfer vertex coverage and an entire edge certificate through a single list subdivision. -/
theorem subdivide_certificate (f : α → β) (word : α × α → List β) (a : α) (xs : List α)
    (edges : List (α × α)) (domain : List β) (outputs : List (β × β))
    (sourceEdges : (walkEdges a xs).Perm edges)
    (newVertices : ((a :: xs).map f ++ edges.flatMap word).Perm domain)
    (newEdges : (edges.flatMap (stretchEdge f word)).Perm outputs) :
    (f a :: subdivideTail f word a xs).Perm domain ∧
      (walkEdges (f a) (subdivideTail f word a xs)).Perm outputs := by
  constructor
  · exact (vertices_subdivide f word a xs).trans
      ((List.Perm.append_left _ (sourceEdges.flatMap_right word)).trans newVertices)
  · rw [edges_subdivide]
    exact (sourceEdges.flatMap_right _).trans newEdges

#print axioms edges_subdivide
#print axioms vertices_subdivide
#print axioms subdivide_certificate

end MO316208Lift
