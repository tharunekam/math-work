import RamseyCrossAugmentedSplitting

namespace Erdos165.RobustLocalRankLocks

open Erdos165.SignedPartialSplitting
open Erdos165.CrossAugmentedSplitting

variable {V : Type*} [DecidableEq V]

/-- A lower bound on every vertex-deletion cost of reducing the rank. -/
def DeletionCost (E : V → V → Prop) (W : Finset V) (a : ℕ)
    (cost : ℕ → ℕ) : Prop :=
  ∀ Z ⊆ W, ∀ r ≤ a, RankLE E (W \ Z) (a-r) → cost r ≤ Z.card

theorem antineighborhood_witness (E : V → V → Prop) (W Z : Finset V)
    (a r : ℕ) (cost : ℕ → ℕ)
    (hc : DeletionCost E W a cost) (hZ : Z ⊆ W) (hr : r < a)
    (hsmall : Z.card < cost (r+1)) :
    ∃ I ⊆ W \ Z, Independent E I ∧ a-r ≤ I.card := by
  by_contra hn
  have hbound : RankLE E (W \ Z) (a-(r+1)) := by
    intro I hI hi
    have hb : ¬ a-r ≤ I.card := fun h => hn ⟨I,hI,hi,h⟩
    omega
  have h := hc Z hZ (r+1) (by omega) hbound
  omega

/-- Uniform copies with arbitrary edgewise signs. -/
def UniformCompatible (E : V → V → Prop) (X : Finset V)
    (c : V → V → Bool) (I : Finset V) (i : Bool) : Prop :=
  ∀ x ∈ I, x ∈ X → ∀ u ∈ I, u ∉ X → E x u → i ≠ c x u

theorem uniform_lift (E : V → V → Prop) (X : Finset V) (c : V → V → Bool)
    (W Y I : Finset V) (i : Bool) (hI : I ⊆ W \ Y)
    (hIo : Independent E (I \ X)) (hc : UniformCompatible E X c I i) :
    ∃ D ⊆ splitVertices W X Y, Independent (augRel E X c) D ∧
      D.card = I.card := by
  classical
  let f : V → V × Bool := fun x => (x, if x ∈ X then i else false)
  let D := I.image f
  have hD : D ⊆ splitVertices W X Y := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    change (x, if x ∈ X then i else false) ∈ splitVertices W X Y
    by_cases hxX : x ∈ X
    · rw [if_pos hxX]
      cases i
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨x,hI hx,rfl⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨x,hxX,rfl⟩))
    · rw [if_neg hxX]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨x,hI hx,rfl⟩))
  have hDi : Independent (augRel E X c) D := by
    intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
    change ¬ augRel E X c
      (x, if x ∈ X then i else false) (y, if y ∈ X then i else false)
    by_cases hxX : x ∈ X <;> by_cases hyX : y ∈ X
    · simp [augRel,hxX,hyX]
    · simp only [augRel,hxX,hyX,if_true,if_false]
      exact fun h => hc x hx hxX y hy hyX h.1 h.2
    · simp only [augRel,hxX,hyX,if_true,if_false]
      exact fun h => hc y hy hyX x hx hxX h.1 h.2
    · simp only [augRel,hxX,hyX,if_true,if_false]
      exact hIo x (Finset.mem_sdiff.mpr ⟨hx,hxX⟩)
        y (Finset.mem_sdiff.mpr ⟨hy,hyX⟩)
  refine ⟨D,hD,hDi,?_⟩
  unfold D
  exact Finset.card_image_of_injective _ (fun u v h => congrArg Prod.fst h)

/-- A candidate with a unique possible edge crossing the split lifts for
every signing, not just for the coordinated subclass. -/
theorem unique_edge_unsafe (E : V → V → Prop) (W X Y I : Finset V)
    (c : V → V → Bool) (a : ℕ) (x u : V)
    (hI : I ⊆ W \ Y) (hIo : Independent E (I \ X))
    (hlarge : a < I.card)
    (hcross : ∀ v ∈ I, v ∈ X → ∀ w ∈ I, w ∉ X →
      E v w → v=x ∧ w=u) :
    ¬ RankLE (augRel E X c) (splitVertices W X Y) a := by
  intro hsafe
  have hcompat : UniformCompatible E X c I (!(c x u)) := by
    intro v hv hvX w hw hwX he
    obtain ⟨rfl,rfl⟩ := hcross v hv hvX w hw hwX he
    cases c x u <;> decide
  obtain ⟨D,hD,hi,hcard⟩ := uniform_lift E X c W Y I _ hI hIo hcompat
  have h := hsafe D hD hi
  omega

/-- If a punctured closed edge neighborhood costs too little to lower
rank by two, an actual oversized witness survives every signing. -/
theorem robust_edge_unsafe (E : V → V → Prop) (W X Y Z : Finset V)
    (c : V → V → Bool) (a : ℕ) (cost : ℕ → ℕ)
    (hE : TriangleFree E) (hc : DeletionCost E W a cost)
    (hZ : Z ⊆ W) (hY : Y ⊆ Z) (ha : 2 ≤ a)
    (x u : V) (hx : x ∈ W \ Y) (hu : u ∈ W \ Y)
    (hxX : x ∈ X) (huX : u ∉ X)
    (hclose : ∀ v ∈ W, (v=x ∨ v=u ∨ E x v ∨ E u v) → v ∈ Z)
    (hsmall : Z.card < cost 2) :
    ¬ RankLE (augRel E X c) (splitVertices W X Y) a := by
  classical
  obtain ⟨A,hA,hi,hcard⟩ :=
    antineighborhood_witness E W Z a 1 cost hc hZ (by omega) hsmall
  have hxW := (Finset.mem_sdiff.mp hx).1
  have huW := (Finset.mem_sdiff.mp hu).1
  have hxZ := hclose x hxW (Or.inl rfl)
  have huZ := hclose u huW (Or.inr (Or.inl rfl))
  have hxA : x ∉ A := fun h => (Finset.mem_sdiff.mp (hA h)).2 hxZ
  have huA : u ∉ A := fun h => (Finset.mem_sdiff.mp (hA h)).2 huZ
  have hxu : x ≠ u := fun h => huX (h ▸ hxX)
  have hxanti : ∀ v ∈ A, ¬ E x v := by
    intro v hv he
    have hv' := Finset.mem_sdiff.mp (hA hv)
    exact hv'.2 (hclose v hv'.1 (Or.inr (Or.inr (Or.inl he))))
  have huanti : ∀ v ∈ A, ¬ E u v := by
    intro v hv he
    have hv' := Finset.mem_sdiff.mp (hA hv)
    exact hv'.2 (hclose v hv'.1 (Or.inr (Or.inr (Or.inr he))))
  let I := insert x (insert u A)
  have hI : I ⊆ W \ Y := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hx
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hu
    have hv' := Finset.mem_sdiff.mp (hA hv)
    exact Finset.mem_sdiff.mpr ⟨hv'.1,fun hy => hv'.2 (hY hy)⟩
  have hIo : Independent E (I \ X) := by
    intro v hv w hw he
    obtain ⟨hv,hvX⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hw,hwX⟩ := Finset.mem_sdiff.mp hw
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hvX hxX
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hwX hxX
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hE.irrefl u he
      · exact huanti w hw he
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · exact huanti v hv (hE.symm _ _ he)
      · exact hi v hv w hw he
  have hcross : ∀ v ∈ I, v ∈ X → ∀ w ∈ I, w ∉ X →
      E v w → v=x ∧ w=u := by
    intro v hv hvX w hw hwX he
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · exact False.elim (hwX hxX)
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact ⟨rfl,rfl⟩
        · exact False.elim (hxanti w hw he)
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact False.elim (huX hvX)
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact False.elim (hxanti v hv (hE.symm _ _ he))
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact False.elim (huanti v hv (hE.symm _ _ he))
          · exact False.elim (hi v hv w hw he)
  have hxnot : x ∉ insert u A := by simp [hxu,hxA]
  have hIcard : I.card = A.card+2 := by
    unfold I
    rw [Finset.card_insert_of_notMem hxnot, Finset.card_insert_of_notMem huA]
    omega
  exact unique_edge_unsafe E W X Y I c a x u hI hIo (by omega) hcross

end Erdos165.RobustLocalRankLocks

#print axioms Erdos165.RobustLocalRankLocks.antineighborhood_witness
#print axioms Erdos165.RobustLocalRankLocks.uniform_lift
#print axioms Erdos165.RobustLocalRankLocks.unique_edge_unsafe
#print axioms Erdos165.RobustLocalRankLocks.robust_edge_unsafe
