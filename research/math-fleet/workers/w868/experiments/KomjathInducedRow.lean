import W868Draft.KomjathTupleGraph

set_option autoImplicit false
set_option warningAsError true

namespace W868.KomjathClique

/-- Komjáth's canonical finite rows, with the label breaking ties between equal positions. -/
def canonicalRow (B t : ℕ) {n : ℕ} (i : Fin n) : FiniteRow t ℕ := by
  refine ⟨fun j => (weight B i.val + j.val)*n+i.val, ?_⟩
  intro j k h
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left h _) (lt_of_le_of_lt (Nat.zero_le _) i.isLt)) _

private theorem canonical_entry {B t n k : ℕ} (i : Fin n) (h : k ≤ t) :
    entry (canonicalRow B t i) k = (weight B i.val + k)*n+i.val := by
  change (weight B i.val + min k t)*n+i.val = _
  rw [Nat.min_eq_left h]

private theorem weights_lt {B n : ℕ} (base : 4 ≤ B) {u v : Fin n} (uv : u < v) :
    weight B u.val < weight B v.val := by
  apply Nat.pow_lt_pow_right (by omega : 1 < B)
  exact Nat.succ_lt_succ uv

theorem canonical_interlaces {B t n : ℕ} (base : 4 ≤ B) {u v : Fin n} (uv : u < v)
    (room : weight B v.val - weight B u.val < t+1) :
    Interlaces (t+1) (weight B v.val - weight B u.val) (entry (canonicalRow B t u))
      (entry (canonicalRow B t v)) := by
  let d := weight B v.val - weight B u.val
  have inc := weights_lt base uv
  have add : weight B u.val + d = weight B v.val := by dsimp [d]; omega
  change Interlaces (t+1) d _ _
  refine ⟨room, ?_, ?_⟩
  · intro k bound
    rw [canonical_entry u (by omega), canonical_entry v (by omega), ← Nat.add_assoc, add]
    exact Nat.add_lt_add_left uv _
  · intro k bound
    rw [canonical_entry v (by omega), canonical_entry u (by omega)]
    have align : weight B u.val + (d+k+1) = (weight B v.val+k)+1 := by omega
    rw [align, Nat.succ_mul]
    exact (Nat.add_lt_add_left v.isLt _).trans_le (Nat.le_add_right _ _)

/-- The explicit rows give an induced copy of arbitrary finite G. -/
theorem canonical_induced {B t n M : ℕ} (base : 4 ≤ B) (G : SimpleGraph (Fin n))
    (upper : ∀ i : Fin n, weight B i.val ≤ M) (long : 2*M ≤ t+1) :
    Function.Injective (canonicalRow B t : Fin n → FiniteRow t ℕ) ∧
      ∀ i j : Fin n, (tupleGraph G Fin.valEmbedding B t).Adj
          (canonicalRow B t i) (canonicalRow B t j) ↔ G.Adj i j := by
  have ordered {i j : Fin n} (lt : i < j) : entry (canonicalRow B t i) 0 < entry (canonicalRow B t j) 0 := by
    rw [canonical_entry i (Nat.zero_le _), canonical_entry j (Nat.zero_le _), Nat.add_zero, Nat.add_zero]
    have hi := weights_lt base lt
    have scale : (weight B i.val + 1)*n ≤ weight B j.val*n := Nat.mul_le_mul_right n hi
    rw [Nat.succ_mul] at scale
    exact (Nat.add_lt_add_left i.isLt _).trans_le (scale.trans (Nat.le_add_right _ _))
  have injective : Function.Injective (canonicalRow B t : Fin n → FiniteRow t ℕ) := by
    intro i j eq
    have same := congrArg (fun x : FiniteRow t ℕ => entry x 0) eq
    rcases lt_trichotomy i j with lt | equal | gt
    · exact ((ordered lt).ne same).elim
    · exact equal
    · exact ((ordered gt).ne same.symm).elim
  have increasing {i j : Fin n} (lt : i < j) :
      (tupleGraph G Fin.valEmbedding B t).Adj (canonicalRow B t i) (canonicalRow B t j) ↔ G.Adj i j := by
    let d := weight B j.val - weight B i.val
    have inc := weights_lt base lt
    have room : d < t+1 := by
      dsimp [d]
      have := upper j
      omega
    have rel := canonical_interlaces base lt room
    have value : (d : ℤ) = gap B j.val i.val := by
      dsimp [d, gap]
      exact Nat.cast_sub inc.le
    constructor
    · intro joined
      obtain ⟨e, a, b, edge, eq, actual⟩ :=
        forward_of_adj joined (ordered lt)
      have same : e = d := unique_offset (mono_entry (canonicalRow B t i)) actual rel
      have signed : (e : ℤ) = gap B a.val b.val := eq
      rw [same] at signed
      have role : gap B j.val i.val = gap B a.val b.val := value.symm.trans signed
      obtain ⟨ja, ib⟩ := gap_injective_pair base (fun h => edge.ne (Fin.ext h)) role
      have hj : j = a := Fin.ext ja
      have hi : i = b := Fin.ext ib
      rw [hi, hj]
      exact edge.symm
    · intro edge
      exact ⟨fun h => lt.ne (injective h), Or.inl ⟨d, j, i, edge.symm, value, rel⟩⟩
  refine ⟨injective, ?_⟩
  intro i j
  rcases lt_trichotomy i j with lt | eq | gt
  · exact increasing lt
  · subst j
    simp
  · exact ⟨fun h => ((increasing gt).mp h.symm).symm, fun h => ((increasing gt).mpr h.symm).symm⟩

#print axioms canonical_interlaces
#print axioms canonical_induced

end W868.KomjathClique
