import TenDeletionDeck
import PatternRestriction
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin

namespace Erdos132.TenDeletionTransport

open Erdos132.TenDeletionBudget Erdos132.Coverage Erdos132.PatternRestriction

abbrev Model (m : Colour) := packed 9 (NineLookup.modelCode m)

def freq (d : Colouring 9 4) (r : Colour) : Nat :=
  Fintype.card {p : Vertex × Vertex // p.1 ≠ p.2 ∧ label d p.1 p.2 = r} / 2

/-- Replace the removed vertex by the new vertex, keeping its index. -/
def replaced (m : Colour) (f : Vertex → Colour) (i a b : Vertex) : Colour :=
  if a = i then f b else if b = i then f a else label (Model m) a b

private theorem labels_comm (d : Colouring 9 4) (a b : Vertex) :
    label d a b = label d b a := by simp only [label, min_comm a b, max_comm a b]

theorem replaced_label (m : Colour) (f : Vertex → Colour) (i a b : Vertex) :
    label (replaced m f i) a b = replaced m f i a b := by
  by_cases le : a ≤ b
  · simp only [label, min_eq_left le, max_eq_right le]
  · have rev : b ≤ a := le_of_lt (lt_of_not_ge le)
    rw [label, min_eq_right rev, max_eq_left rev]
    by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp_all [replaced, labels_comm (Model m) b a]

abbrev Old (m i r) := {p : Vertex × Vertex // p.1 ≠ p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i ∧ label (Model m) p.1 p.2 = r}
abbrev Spoke (f : Vertex → Colour) (i : Vertex) (r : Colour) := {j : Vertex // j ≠ i ∧ f j = r}
abbrev All (d : Colouring 9 4) (r : Colour) := {p : Vertex × Vertex // p.1 ≠ p.2 ∧ label d p.1 p.2 = r}

/-- The oriented deletion edges split into internal edges and two orientations of the new spokes. -/
def splitEdges (m : Colour) (f : Vertex → Colour) (i : Vertex) (r : Colour) :
    All (replaced m f i) r ≃ Old m i r ⊕ (Spoke f i r ⊕ Spoke f i r) where
  toFun := fun ⟨⟨a,b⟩, ab, h⟩ => by
    rw [replaced_label] at h
    if ha : a = i then
      subst a
      exact Sum.inr (Sum.inl ⟨b, ab.symm, by simpa [replaced] using h⟩)
    else if hb : b = i then
      subst b
      exact Sum.inr (Sum.inr ⟨a, ha, by simpa [replaced, ha] using h⟩)
    else
      exact Sum.inl ⟨(a,b), ab,ha,hb,by simpa [replaced,ha,hb] using h⟩
  invFun
    | .inl ⟨⟨a,b⟩,ab,ha,hb,h⟩ =>
      ⟨(a,b), ab, by simpa only [replaced_label, replaced, if_neg ha, if_neg hb] using h⟩
    | .inr (.inl ⟨b,hb,h⟩) => ⟨(i,b), hb.symm, by simpa only [replaced_label,replaced,if_pos rfl] using h⟩
    | .inr (.inr ⟨a,ha,h⟩) => ⟨(a,i), ha, by simpa only [replaced_label,replaced,if_neg ha,if_pos rfl] using h⟩
  left_inv := by
    rintro ⟨⟨a,b⟩,ab,h⟩
    by_cases ha : a = i <;> by_cases hb : b = i <;> subst_vars <;> simp_all
  right_inv := by
    rintro (⟨⟨a,b⟩,ab,ha,hb,h⟩ | (⟨b,hb,h⟩ | ⟨a,ha,h⟩)) <;> simp_all

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem old_count : ∀ (m : Colour) (i : Vertex) (r : Colour),
    Fintype.card (Old m i r) = 2 * internalEdges m i r := by decide

private theorem spoke_count (f : Vertex → Colour) (i : Vertex) (r : Colour) :
    Fintype.card (Spoke f i r) = hist (vertices.erase i) f r := by
  classical
  let xs := (vertices.erase i).filter (fun j => f j == r)
  have nodup : xs.Nodup := ((List.nodup_finRange 9).erase i).filter _
  have eq : xs.toFinset = Finset.univ.filter (fun j : Vertex => j ≠ i ∧ f j = r) := by
    ext j
    simp [xs, vertices, List.mem_erase_of_ne, List.mem_erase_iff_of_nodup, List.nodup_finRange]
  change Fintype.card {j : Vertex // j ≠ i ∧ f j = r} = xs.length
  rw [Fintype.card_subtype, ← eq, List.toFinset_card_of_nodup nodup]

theorem deletion_frequency (m : Colour) (f : Vertex → Colour) (i : Vertex) :
    freq (replaced m f i) = actualDeck m f i := by
  funext r
  have h := Fintype.card_congr (splitEdges m f i r)
  rw [Fintype.card_sum, Fintype.card_sum, old_count, spoke_count] at h
  change Fintype.card (All (replaced m f i) r) / 2 = internalEdges m i r + hist (vertices.erase i) f r
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem model_allowed : ∀ m : Colour, allowed (squareTotal (freq (Model m))) = true := by decide

private theorem squares (v : Vector) : squareTotal v = ∑ r : Colour, (v r)^2 := by
  simp [squareTotal, Fin.sum_univ_succ, Nat.add_assoc]

theorem embedding_allowed (m : Colour) (d : Colouring 9 4) (e : Embedding (Model m) d) :
    allowed (squareTotal (freq d)) = true := by
  let v := Equiv.ofBijective e.site (Finite.injective_iff_bijective.mp e.site.injective)
  let u := Equiv.ofBijective e.colour (Finite.injective_iff_bijective.mp e.colour.injective)
  have exact_freq (r : Colour) : freq (Model m) r = freq d (u r) :=
    multiplicity_eq_of_relabelling v u e.edges r
  have total : squareTotal (freq (Model m)) = squareTotal (freq d) := by
    rw [squares, squares]
    simp_rw [exact_freq]
    exact u.sum_comp (fun r => (freq d r)^2)
  rw [← total]
  exact model_allowed m

end Erdos132.TenDeletionTransport

#print axioms Erdos132.TenDeletionTransport.splitEdges
#print axioms Erdos132.TenDeletionTransport.deletion_frequency
#print axioms Erdos132.TenDeletionTransport.embedding_allowed
