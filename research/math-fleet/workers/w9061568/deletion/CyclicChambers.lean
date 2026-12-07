prelude
import Init.Omega

/-! Each arrangement line carries an injectively numbered circular list of its
vertices. A triangle is specified by three consecutive boundary edges, and a
double vertex is incident with exactly its two stated lines. -/
namespace CyclicChambers

structure Arrangement (Point Line : Type) where
  incident : Line → Point → Prop
  count : Line → Nat
  vertex : (l : Line) → Fin (count l) → Point
  faithful : ∀ l i j, vertex l i = vertex l j → i = j
  vertex_on : ∀ l i, incident l (vertex l i)
  unique_intersection : ∀ {a b p q}, a ≠ b → incident a p → incident b p →
    incident a q → incident b q → p = q

variable {P L : Type} (A : Arrangement P L)

/-- Successor in the numbered cyclic list, including its closing edge. -/
def forward {n : Nat} (i j : Fin n) : Prop :=
  j.val = i.val+1 ∨ (i.val+1 = n ∧ j.val = 0)

def neighboring {n : Nat} (i j : Fin n) : Prop := forward i j ∨ forward j i

def adjacent (l : L) (p q : P) : Prop :=
  ∃ i j : Fin (A.count l), A.vertex l i = p ∧ A.vertex l j = q ∧ neighboring i j

/-- The two neighbors reached through the opposite germs at the middle point. -/
def oppositeAt (l : L) (p u v : P) : Prop :=
  ∃ i j k : Fin (A.count l), A.vertex l i = u ∧ A.vertex l j = p ∧
    A.vertex l k = v ∧ ((forward i j ∧ forward j k) ∨ (forward k j ∧ forward j i))

structure doubleAt (p : P) (a b : L) : Prop where
  different : a ≠ b
  on_first : A.incident a p
  on_second : A.incident b p
  only : ∀ d, A.incident d p → d=a ∨ d=b

/-- A triangular chamber supplies a base edge and two other boundary
edges meeting at its apex. This definition only requests those incidences. -/
def triangleOn (base : L) (p q u : P) : Prop :=
  adjacent A base p q ∧ ∃ a b, a ≠ base ∧ b ≠ base ∧
    adjacent A a p u ∧ adjacent A b q u

private theorem forward_no_return {n : Nat} (hn : 3 ≤ n) (i j : Fin n)
    (h : forward i j) (k : forward j i) : False := by
  have hi := i.isLt
  have hj := j.isLt
  unfold forward at h k
  omega

private theorem cycle_has_no_triangle {n : Nat} (hn : 4 ≤ n) (i j k : Fin n)
    (ab : neighboring i j) (bc : neighboring j k) (ac : neighboring i k) : False := by
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  unfold neighboring forward at ab bc ac
  omega

private theorem adjacent_on {l : L} {p q : P} (e : adjacent A l p q) :
    A.incident l p ∧ A.incident l q := by
  obtain ⟨i,j,hi,hj,_⟩ := e
  exact ⟨hi ▸ A.vertex_on l i, hj ▸ A.vertex_on l j⟩

private theorem opposite_ne {l : L} {p u v : P} (n : 3 ≤ A.count l)
    (ho : oppositeAt A l p u v) : u ≠ v := by
  obtain ⟨i,j,k,hi,_,hk,h⟩ := ho
  intro equality
  have same := A.faithful l i k (hi.trans (equality.trans hk.symm))
  subst k
  obtain ⟨a,b⟩ | ⟨a,b⟩ := h
  · exact forward_no_return n _ _ a b
  · exact forward_no_return n _ _ a b

private theorem no_adjacent_triangle {l : L} {p q r : P} (n : 4 ≤ A.count l)
    (ab : adjacent A l p q) (bc : adjacent A l q r) (ac : adjacent A l p r) : False := by
  obtain ⟨i,j,hi,hj,ab⟩ := ab
  obtain ⟨j',k,hj',hk,bc⟩ := bc
  obtain ⟨i',k',hi',hk',ac⟩ := ac
  have sj := A.faithful l j' j (hj'.trans hj.symm)
  have si := A.faithful l i' i (hi'.trans hi.symm)
  have sk := A.faithful l k' k (hk'.trans hk.symm)
  subst j'
  subst i'
  subst k'
  exact cycle_has_no_triangle n i j k ab bc ac

private theorem other_lines_distinct {p q : P} {e a b : L} (pq : p ≠ q)
    (hp : doubleAt A p e a) (hq : doubleAt A q e b) : a ≠ b := by
  intro h
  subst b
  exact pq (A.unique_intersection hp.different hp.on_first hp.on_second hq.on_first hq.on_second)

private theorem outer_edges {p q u : P} {e a b : L} (hp : doubleAt A p e a)
    (hq : doubleAt A q e b) (tri : triangleOn A e p q u) :
    adjacent A a p u ∧ adjacent A b q u := by
  obtain ⟨_,d,f,hd,hf,ed,ef⟩ := tri
  have da := (hp.only d (adjacent_on A ed).1).resolve_left hd
  have fb := (hq.only f (adjacent_on A ef).1).resolve_left hf
  subst d
  subst f
  exact ⟨ed,ef⟩

/-- Both sectors bordering a double–double edge cannot be triangles. The
opposite sectors at p use the two opposite germs of p's other line. -/
theorem double_edge_obstruction {p q u v : P} {e a b : L}
    (pq : p ≠ q) (hp : doubleAt A p e a) (hq : doubleAt A q e b)
    (many : 3 ≤ A.count a) (sides : oppositeAt A a p u v)
    (tu : triangleOn A e p q u) (tv : triangleOn A e p q v) : False := by
  obtain ⟨au,bu⟩ := outer_edges A hp hq tu
  obtain ⟨av,bv⟩ := outer_edges A hp hq tv
  have uv := A.unique_intersection (other_lines_distinct A pq hp hq)
    (adjacent_on A au).2 (adjacent_on A bu).2 (adjacent_on A av).2 (adjacent_on A bv).2
  exact opposite_ne A many sides uv

/-- Triangles on opposite sides of an all-double quadrangle would close a
three-edge cycle on the intervening side line, which has at least four
distinct arrangement vertices. The analogous fifth-vertex assumption is
therefore sufficient as well. -/
theorem opposite_quadrangle_obstruction {p₀ p₁ p₂ p₃ u v : P} {e₀ e₁ e₂ e₃ : L}
    (different : p₀ ≠ p₁)
    (h₀ : doubleAt A p₀ e₀ e₃) (h₁ : doubleAt A p₁ e₀ e₁)
    (h₂ : doubleAt A p₂ e₂ e₁) (h₃ : doubleAt A p₃ e₂ e₃)
    (side : adjacent A e₁ p₁ p₂) (many : 4 ≤ A.count e₁)
    (first : triangleOn A e₀ p₀ p₁ u) (opposite : triangleOn A e₂ p₂ p₃ v) : False := by
  obtain ⟨a₃,a₁⟩ := outer_edges A h₀ h₁ first
  obtain ⟨b₁,b₃⟩ := outer_edges A h₂ h₃ opposite
  have uv := A.unique_intersection (other_lines_distinct A different h₀ h₁)
    (adjacent_on A a₃).2 (adjacent_on A a₁).2 (adjacent_on A b₃).2 (adjacent_on A b₁).2
  subst v
  exact no_adjacent_triangle A many side b₁ a₁

end CyclicChambers
