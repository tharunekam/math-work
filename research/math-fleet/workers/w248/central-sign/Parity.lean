import CentralSign

open scoped MatrixGroups

namespace CayleyGrowth.Parity

open CayleyGrowth.CentralSign

/-- Reduction to level two, available for every even modulus. -/
def reduce {n : ℕ} (h : 2 ∣ n) : SL(2, ZMod n) →* SL(2, ZMod 2) :=
  Matrix.SpecialLinearGroup.map (ZMod.castHom h (ZMod 2))

lemma reduce_int_matrix {n : ℕ} (h : 2 ∣ n) (m : SL(2, ℤ)) :
    reduce h (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) m) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) m := by
  ext i j
  change ZMod.castHom h (ZMod 2) ((m i j : ℤ) : ZMod n) = (m i j : ℤ)
  exact map_intCast _ _

/-- The three even permutations of the three nonzero level-two column vectors. -/
def colour (g : SL(2, ZMod 2)) : ZMod 2 :=
  if g = 1 ∨ g = rotation 2 * translation 2 ∨ g = translation 2 * rotation 2 then 0 else 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma generators_toggle : ∀ g : SL(2, ZMod 2),
    colour (rotation 2 * g) = 1 + colour g ∧
    colour (translation 2 * g) = 1 + colour g := by decide

private lemma rot_inv_two : (rotation 2)⁻¹ = rotation 2 := by decide
private lemma trans_inv_two : (translation 2)⁻¹ = translation 2 := by decide

theorem reduced_letter {n : ℕ} (h : 2 ∣ n) {a : SL(2, ZMod n)}
    (ha : a ∈ OMA.S_mo_515077.generators n) :
    reduce h a = rotation 2 ∨ reduce h a = translation 2 := by
  have hs : reduce h (rotation n) = rotation 2 := reduce_int_matrix h ModularGroup.S
  have ht : reduce h (translation n) = translation 2 := reduce_int_matrix h ModularGroup.T
  change a ∈ ({rotation n, (rotation n)⁻¹, translation n, (translation n)⁻¹} :
    Set (SL(2, ZMod n))) at ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact Or.inl hs
  · exact Or.inl (by rw [map_inv, hs, rot_inv_two])
  · exact Or.inr ht
  · exact Or.inr (by rw [map_inv, ht, trans_inv_two])

theorem colour_product {n : ℕ} (h : 2 ∣ n) (w : List (SL(2, ZMod n)))
    (hw : ∀ x ∈ w, x ∈ OMA.S_mo_515077.generators n) :
    colour (reduce h w.prod) = (w.length : ZMod 2) := by
  induction w with
  | nil =>
    rw [List.prod_nil, map_one]
    change colour 1 = 0
    decide
  | cons a rest ih =>
    have hr := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    have ha := reduced_letter h (hw a (List.mem_cons_self ..))
    rw [List.prod_cons, map_mul, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
    rw [← hr]
    rcases ha with hs | ht
    · rw [hs]
      exact (generators_toggle _).1
    · rw [ht]
      exact (generators_toggle _).2

/-- Every spelling of a fixed element of the original even-level group has the
same parity; this restricts the lengths of all alternative central lifts. -/
theorem same_length_mod_two {n a b : ℕ} (hn : 2 ∣ n) {g : SL(2, ZMod n)}
    (ha : OMA.S_mo_515077.HasWordOfLength n g a)
    (hb : OMA.S_mo_515077.HasWordOfLength n g b) : a ≡ b [MOD 2] := by
  obtain ⟨u, rfl, hu, hgu⟩ := ha
  obtain ⟨v, rfl, hv, hgv⟩ := hb
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [← colour_product hn u hu, ← colour_product hn v hv, hgu, hgv]

end CayleyGrowth.Parity

#print axioms CayleyGrowth.Parity.same_length_mod_two
