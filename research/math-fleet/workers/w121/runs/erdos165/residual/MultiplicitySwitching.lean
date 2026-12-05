import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos165.MultiplicitySwitching

variable {V U : Type*} [DecidableEq V] [DecidableEq U]

def Independent (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ E u v

def RankLE (E : V → V → Prop) (W : Finset V) (a : ℕ) : Prop :=
  ∀ I ⊆ W, Independent E I → I.card ≤ a

structure TriangleFree (E : V → V → Prop) : Prop where
  symm : ∀ u v, E u v → E v u
  irrefl : ∀ u, ¬ E u u
  noTriangle : ∀ u v w, E u v → E v w → E w u → False

/-- Every extra vertex is a false twin of its projected original.
Edges between copies are pulled back from the old graph. -/
def cloneRel (E : V → V → Prop) (p : U → V) :
    V ⊕ U → V ⊕ U → Prop :=
  fun x y => E (Sum.elim id p x) (Sum.elim id p y)

theorem clone_triangleFree (E : V → V → Prop) (p : U → V)
    (hE : TriangleFree E) : TriangleFree (cloneRel E p) := by
  constructor
  · intro x y h
    exact hE.symm _ _ h
  · intro x
    exact hE.irrefl _
  · intro x y z hxy hyz hzx
    exact hE.noTriangle _ _ _ hxy hyz hzx

/-- Arbitrary multiplicities, represented by a finite extra index set K
and its projection p. An oversized replacement forces an old independent
set avoiding the entire puncture Y, with a sufficiently large weighted
intersection with the extra indices. -/
theorem multiplicity_witness
    (E : V → V → Prop) (p : U → V) (W Y : Finset V)
    (K : Finset U) (a n : ℕ)
    (hE : TriangleFree E)
    (hP : ∀ u ∈ K, p u ∈ W \ Y)
    (horder : ∀ (R : V ⊕ U → V ⊕ U → Prop)
      (T : Finset (V ⊕ U)), TriangleFree R → RankLE R T a → T.card ≤ n)
    (hsize : n < (W \ Y).card + K.card) :
    ∃ I ⊆ W \ Y, Independent E I ∧
      a < I.card + (K.filter (fun u => p u ∈ I)).card := by
  classical
  by_contra hnone
  have hcap : RankLE (cloneRel E p) ((W \ Y).disjSum K) a := by
    intro D hD hi
    let L := D.toLeft
    let J := D.toRight
    let I := L ∪ J.image p
    have hL : L ⊆ W \ Y := by
      intro x hx
      have hx' : Sum.inl x ∈ D := Finset.mem_toLeft.mp hx
      simpa using hD hx'
    have hJ : J ⊆ K := by
      intro u hu
      have hu' : Sum.inr u ∈ D := Finset.mem_toRight.mp hu
      simpa using hD hu'
    have hI : I ⊆ W \ Y := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hL hx
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        exact hP u (hJ hu)
    have hiI : Independent E I := by
      intro x hx y hy
      rcases Finset.mem_union.mp hx with hx | hx <;>
        rcases Finset.mem_union.mp hy with hy | hy
      · exact hi (Sum.inl x) (Finset.mem_toLeft.mp hx)
          (Sum.inl y) (Finset.mem_toLeft.mp hy)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        exact hi (Sum.inl x) (Finset.mem_toLeft.mp hx)
          (Sum.inr v) (Finset.mem_toRight.mp hv)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        exact hi (Sum.inr u) (Finset.mem_toRight.mp hu)
          (Sum.inl y) (Finset.mem_toLeft.mp hy)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        exact hi (Sum.inr u) (Finset.mem_toRight.mp hu)
          (Sum.inr v) (Finset.mem_toRight.mp hv)
    have hLI : L ⊆ I := by
      intro x hx
      exact Finset.mem_union_left _ hx
    have hJK : J ⊆ K.filter (fun u => p u ∈ I) := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨hJ hu, Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u, hu, rfl⟩)⟩
    have hsum : L.card + J.card = D.card :=
      Finset.card_toLeft_add_card_toRight
    have hl := Finset.card_le_card hLI
    have hj := Finset.card_le_card hJK
    by_contra hbig
    exact hnone ⟨I, hI, hiI, by omega⟩
  have hb := horder (cloneRel E p) ((W \ Y).disjSum K)
    (clone_triangleFree E p hE) hcap
  rw [Finset.card_disjSum] at hb
  omega

/-- If every independent projected set has extra-copy weight at most d,
the oversized graft supplies a near-maximum old independent set, avoiding
Y and using at least one extra-copy label. -/
theorem weighted_rank_witness
    (E : V → V → Prop) (p : U → V) (W Y : Finset V)
    (K : Finset U) (a n d : ℕ)
    (hE : TriangleFree E)
    (hP : ∀ u ∈ K, p u ∈ W \ Y)
    (hW : RankLE E W a)
    (hweight : ∀ I ⊆ W \ Y, Independent E I →
      (K.filter (fun u => p u ∈ I)).card ≤ d)
    (horder : ∀ (R : V ⊕ U → V ⊕ U → Prop)
      (T : Finset (V ⊕ U)), TriangleFree R → RankLE R T a → T.card ≤ n)
    (hsize : n < (W \ Y).card + K.card) :
    ∃ I ⊆ W \ Y, Independent E I ∧ I.card ≤ a ∧
      a < I.card + d ∧ (K.filter (fun u => p u ∈ I)).Nonempty := by
  classical
  obtain ⟨I, hI, hi, hw⟩ := multiplicity_witness E p W Y K a n hE hP horder hsize
  have hIW : I ⊆ W := hI.trans Finset.sdiff_subset
  have ha := hW I hIW hi
  have hd := hweight I hI hi
  have hn : (K.filter (fun u => p u ∈ I)).Nonempty := by
    by_contra he
    have hz : K.filter (fun u => p u ∈ I) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp he
    rw [hz, Finset.card_empty] at hw
    omega
  exact ⟨I, hI, hi, ha, by omega, hn⟩

/-- One copy per vertex of X gives the exact cardinal intersection bound. -/
theorem duplicate_witness
    (E : V → V → Prop) (W X Y : Finset V) (a n : ℕ)
    (hE : TriangleFree E) (hX : X ⊆ W \ Y)
    (horder : ∀ (R : V ⊕ V → V ⊕ V → Prop)
      (T : Finset (V ⊕ V)), TriangleFree R → RankLE R T a → T.card ≤ n)
    (hsize : n < (W \ Y).card + X.card) :
    ∃ I ⊆ W \ Y, Independent E I ∧ a < I.card + (I ∩ X).card := by
  classical
  obtain ⟨I, hI, hi, hw⟩ :=
    multiplicity_witness E id W Y X a n hE (fun _ hu => hX hu) horder hsize
  have heq : X.filter (fun u => id u ∈ I) = I ∩ X := by
    ext v
    simp [and_comm]
  rw [heq] at hw
  exact ⟨I, hI, hi, hw⟩

/-- For an edge (or any rank-one X), a single duplicated copy of each
vertex forces an exactly maximum independent set meeting X. -/
theorem rank_one_duplicate
    (E : V → V → Prop) (W X Y : Finset V) (a n : ℕ)
    (hE : TriangleFree E) (hX : X ⊆ W \ Y)
    (hW : RankLE E W a) (hRank : RankLE E X 1)
    (horder : ∀ (R : V ⊕ V → V ⊕ V → Prop)
      (T : Finset (V ⊕ V)), TriangleFree R → RankLE R T a → T.card ≤ n)
    (hsize : n < (W \ Y).card + X.card) :
    ∃ I ⊆ W \ Y, Independent E I ∧ I.card = a ∧ (I ∩ X).Nonempty := by
  classical
  obtain ⟨I, hI, hi, hw⟩ := duplicate_witness E W X Y a n hE hX horder hsize
  have ha := hW I (hI.trans Finset.sdiff_subset) hi
  have hiX : Independent E (I ∩ X) := by
    intro u hu v hv
    exact hi u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
  have hcard := hRank (I ∩ X) Finset.inter_subset_right hiX
  have hn : (I ∩ X).Nonempty := by
    by_contra he
    have hz : I ∩ X = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    rw [hz, Finset.card_empty] at hw
    omega
  exact ⟨I, hI, hi, by omega, hn⟩

end Erdos165.MultiplicitySwitching

#print axioms Erdos165.MultiplicitySwitching.clone_triangleFree
#print axioms Erdos165.MultiplicitySwitching.multiplicity_witness
#print axioms Erdos165.MultiplicitySwitching.weighted_rank_witness
#print axioms Erdos165.MultiplicitySwitching.duplicate_witness
#print axioms Erdos165.MultiplicitySwitching.rank_one_duplicate
