module
prelude
public import Init.Data.List.Perm
public section

namespace W50.PencilEndpointCharge

/-- Charge an endpoint to its centre or to one of the two pencils' extreme lists. -/
theorem endpoint_cover {P V : Type} (A : P → Prop) (dist : P → P → V)
    (T top : V → Prop) (E : P → P → P → Prop) (a b : P) (d : V)
    (cover : ∀ x, A x → T (dist a x) ∨ T (dist b x))
    (first : ∀ x y, A x → A y → x ≠ a → T (dist a x) →
      ¬ T (dist y x) → top (dist y x) → E a b x)
    (second : ∀ x y, A x → A y → x ≠ b → T (dist b x) →
      ¬ T (dist y x) → top (dist y x) → E b a x)
    (hdT : ¬ T d) (hd : top d) {x y : P} (hx : A x) (hy : A y) (hxy : dist y x = d) :
    ((x = a ∨ x = b) ∨ E a b x) ∨ E b a x := by
  cases Classical.em (x = a) with
  | inl hxa => exact Or.inl (Or.inl (Or.inl hxa))
  | inr hxa =>
    cases Classical.em (x = b) with
    | inl hxb => exact Or.inl (Or.inl (Or.inr hxb))
    | inr hxb =>
      cases cover x hx with
      | inl h => exact Or.inl (Or.inr (first x y hx hy hxa h (by rw [hxy]; exact hdT) (by rw [hxy]; exact hd)))
      | inr h => exact Or.inr (second x y hx hy hxb h (hxy ▸ hdT) (hxy ▸ hd))

private noncomputable def pairs {P : Type} (xs ys : List P) : List (P × P) :=
  xs.flatMap (fun x => ys.map (Prod.mk x))

private theorem length_pairs {P : Type} (xs ys : List P) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    change (ys.map (Prod.mk x) ++ pairs xs ys).length = (xs.length + 1) * ys.length
    rw [List.length_append, List.length_map, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Count the actual nodup directed edge enumeration in the square of its allowed endpoints. -/
theorem directed_edges_le_square {P : Type} (edges : List (P × P)) (allowed : List P)
    (simple : edges.Nodup)
    (ends : ∀ e ∈ edges, e.1 ∈ allowed ∧ e.2 ∈ allowed) :
    edges.length ≤ allowed.length ^ 2 := by
  have sub : edges ⊆ pairs allowed allowed := by
    intro e he
    obtain ⟨h₁,h₂⟩ := ends e he
    exact List.mem_flatMap.mpr ⟨e.1,h₁,List.mem_map.mpr ⟨e.2,h₂,rfl⟩⟩
  have h := simple.length_le_of_subset sub
  rw [length_pairs] at h
  simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using h

end W50.PencilEndpointCharge

#print axioms W50.PencilEndpointCharge.endpoint_cover
#print axioms W50.PencilEndpointCharge.directed_edges_le_square
