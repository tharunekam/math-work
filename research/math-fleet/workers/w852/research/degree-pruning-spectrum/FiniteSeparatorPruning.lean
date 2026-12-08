import DegreePruning

/-!
Finite separators control all infinite-threshold pruning processes at once.
A certificate may use the connected components after deleting its separator.
The argument uses only the absence of edges between different pieces outside the separator.
-/

namespace DegreePruning

open Cardinal Ordinal Set
open scoped Cardinal

variable {V : Type}

/-- Every layer stays inside its initial vertex set. -/
theorem layer_subset_start (κ : Cardinal) (N : V → Set V) (S : Set V) (a : Ordinal) :
    layer κ N S a ⊆ S := by
  simpa only [zero_layer] using (antitone_layer κ N S (show 0 ≤ a from zero_le))

/-- An arbitrary finite separator may be discarded when following one of the
remaining pieces, at every ordinal stage and every infinite threshold. -/
theorem survives_in_piece {κ : Cardinal} (hi : ℵ₀ ≤ κ) (N : V → Set V)
    (S P K : Set V) (small : #K < κ)
    (boundary : ∀ v ∈ P, N v ∩ S ⊆ P ∪ K) (a : Ordinal) :
    ∀ v ∈ P, v ∈ layer κ N S a → v ∈ layer κ N P a := by
  induction a using Ordinal.limitRecOn with
  | zero => simpa only [zero_layer] using (fun v (hv : v ∈ P) (_ : v ∈ S) => hv)
  | add_one a ih =>
    intro v hv live
    rw [successor_layer] at live ⊢
    refine ⟨ih v hv live.1,large_of_small_exception hi small ?_ live.2⟩
    intro w hw
    obtain inside | exceptional := boundary v hv ⟨hw.1,layer_subset_start κ N S a hw.2⟩
    · exact Or.inl ⟨hw.1,ih w inside hw.2⟩
    · exact Or.inr exceptional
  | limit a h ih =>
    intro v hv live
    rw [limit_layer κ N S h,Set.mem_iInter] at live
    rw [limit_layer κ N P h,Set.mem_iInter]
    exact fun b => ih b.val b.property v hv (live b)

theorem empty_after_small_layer {κ : Cardinal} (N : V → Set V)
    (S K : Set V) (a : Ordinal) (small : #K < κ) (inside : layer κ N S a ⊆ K) :
    layer κ N S (a+1) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro v live
  rw [successor_layer] at live
  have sub : N v ∩ layer κ N S a ⊆ K := fun _ h => inside h.2
  exact small.not_ge (live.2.trans (Cardinal.mk_le_mk_of_subset sub))

/-- A finite-separator rank witness. In the split case each surviving vertex
belongs to a lower-rank piece closed under adjacency outside the separator.
Taking the pieces to be components gives Schmidt's rank recursion. -/
inductive SeparatorCertificate (N : V → Set V) : Set V → Ordinal → Prop
  | finite (S : Set V) (h : S.Finite) : SeparatorCertificate N S 0
  | split (S K : Set V) (a : Ordinal) (small : K.Finite)
      (piece : ↥(S \ K) → Set V) (rank : ↥(S \ K) → Ordinal)
      (contains : ∀ v, v.val ∈ piece v)
      (inside : ∀ v, piece v ⊆ S \ K)
      (boundary : ∀ v, ∀ x ∈ piece v, N x ∩ S ⊆ piece v ∪ K)
      (below : ∀ v, rank v < a)
      (children : ∀ v, SeparatorCertificate N (piece v) (rank v)) :
      SeparatorCertificate N S a

/-- The vertices of the connected component of u in the induced graph on U. -/
def componentVertices (G : SimpleGraph V) (U : Set V) (u : U) : Set V :=
  {x | ∃ hx : x ∈ U, (G.induce U).Reachable u ⟨x,hx⟩}

/-- The usual recursive Schmidt decomposition yields an actual certificate:
remove a finite separator and bound each remaining connected component. -/
theorem component_separator (G : SimpleGraph V) (S K : Set V) (a : Ordinal) (fin : K.Finite)
    (smaller : ∀ u : ↥(S \ K), ∃ b < a, SeparatorCertificate G.neighborSet
      (componentVertices G (S \ K) u) b) : SeparatorCertificate G.neighborSet S a := by
  classical
  choose rank short certified using smaller
  apply SeparatorCertificate.split S K a fin (componentVertices G (S \ K)) rank
  · intro u
    exact ⟨u.property,SimpleGraph.Reachable.rfl⟩
  · intro u x hx
    exact hx.choose
  · intro u x hx y hy
    by_cases exceptional : y ∈ K
    · exact Or.inr exceptional
    · obtain ⟨hxs,reach⟩ := hx
      have hys : y ∈ S \ K := ⟨hy.2,exceptional⟩
      have edge : (G.induce (S \ K)).Adj ⟨x,hxs⟩ ⟨y,hys⟩ := hy.1
      exact Or.inl ⟨hys,reach.trans edge.reachable⟩
  · exact short
  · exact certified

/-- A rank-α finite-separator certificate makes the (α+1)-layer empty. -/
theorem separator_exhausts {κ : Cardinal} (hi : ℵ₀ ≤ κ) (N : V → Set V)
    {S : Set V} {a : Ordinal} (c : SeparatorCertificate N S a) :
    layer κ N S (a+1) = ∅ := by
  induction c with
  | finite S fin =>
    apply empty_after_small_layer N S S 0 ((Cardinal.lt_aleph0_iff_set_finite.mpr fin).trans_le hi)
    exact layer_subset_start κ N S 0
  | split S K a fin piece rank contains _inside boundary below _children ih =>
    have small : #K < κ := (Cardinal.lt_aleph0_iff_set_finite.mpr fin).trans_le hi
    apply empty_after_small_layer N S K a small
    intro v hv
    by_contra miss
    let u : ↥(S \ K) := ⟨v,layer_subset_start κ N S a hv,miss⟩
    have inPiece := survives_in_piece hi N S (piece u) K small (boundary u) a v (contains u) hv
    have earlier : v ∈ layer κ N (piece u) (rank u + 1) :=
      antitone_layer κ N (piece u) (Order.succ_le_of_lt (below u)) inPiece
    rw [ih u] at earlier
    exact earlier

/-- If every earlier stage of a limit β is inhabited, any finite-separator
rank witness is at least β. This applies at the first loss of a nonempty
principal order type in an Erdős 601 counterexample. -/
theorem limit_le_separator_rank {κ : Cardinal} (hi : ℵ₀ ≤ κ) (N : V → Set V)
    {S : Set V} {a b : Ordinal} (c : SeparatorCertificate N S a)
    (lim : Order.IsSuccLimit b) (alive : ∀ i < b, (layer κ N S i).Nonempty) : b ≤ a := by
  by_contra! lt
  have before : a+1 < b := lim.succ_lt lt
  obtain ⟨v,hv⟩ := alive (a+1) before
  rw [separator_exhausts hi N c] at hv
  exact hv

end DegreePruning
