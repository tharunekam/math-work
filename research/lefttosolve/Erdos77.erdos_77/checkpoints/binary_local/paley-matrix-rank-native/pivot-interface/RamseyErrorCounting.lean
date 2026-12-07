module
prelude
public import Init.Data.List.Sublist
public import RamseyGreedyIndependence

@[expose] public section

namespace Erdos77GreedyIndependence

/-- Count each marked off-diagonal unordered pair once in the given
ordering, at its first endpoint. -/
def edges {V : Type} (E : V → V → Bool) : List V → Nat
  | [] => 0
  | x::L => degree E L x + edges E L

private theorem degree_cons {V : Type} (E : V → V → Bool) (x y : V) (S : List V) :
    degree E (x::S) y=(if E y x then 1 else 0)+degree E S y := by
  cases h : E y x <;> simp [degree,List.filter,h,Nat.add_comm]

private theorem upgrade_degrees {V : Type} (E : V → V → Bool) (sym : ∀ x y,E x y=E y x)
    (x : V) (S T : List V) :
    total (degree E (x::S)) T=degree E T x+total (degree E S) T := by
  induction T with
  | nil => rfl
  | cons y T ih =>
    change degree E (x::S) y+total (degree E (x::S)) T =
      degree E (y::T) x + (degree E S y+total (degree E S) T)
    rw [degree_cons,degree_cons,ih,sym y x]
    omega

/-- The sum of closed degrees counts the vertices and twice every
marked unordered off-diagonal pair. -/
theorem mass_eq_order_add_edges {V : Type} (E : V → V → Bool) (sym : ∀ x y,E x y=E y x)
    (refl : ∀ x,E x x=true) (S : List V) : mass E S=S.length+2*edges E S := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    change degree E (x::S) x+total (degree E (x::S)) S = (S.length+1)+2*(degree E S x+edges E S)
    rw [degree_cons,refl,upgrade_degrees E sym]
    change 1+degree E S x+(degree E S x+mass E S)=_
    rw [ih]
    omega

theorem independence_edge_bound {V : Type} (E : V → V → Bool) (sym : ∀ x y,E x y=E y x)
    (refl : ∀ x,E x x=true) (S : List V) : ∃ P : List V, P⊆S ∧
      P.Pairwise (fun x y => E x y=false) ∧ S.length*S.length≤P.length*(S.length+2*edges E S) := by
  rw [← mass_eq_order_add_edges E sym refl]
  exact independence_mass E refl S

end Erdos77GreedyIndependence
#print axioms Erdos77GreedyIndependence.mass_eq_order_add_edges
#print axioms Erdos77GreedyIndependence.independence_edge_bound
