import RamseyRobustLocalRankLocks

namespace Erdos165.BipartiteRankLocks

open Erdos165.SignedPartialSplitting
open Erdos165.CrossAugmentedSplitting
open Erdos165.RobustLocalRankLocks

variable {V : Type*} [DecidableEq V]

/-- Every uniform-label local improvement inside a low-cost closed pool
extends to a global improvement for arbitrary edgewise signs. -/
theorem local_uniform_capacity (E : V → V → Prop) (W X Y Z L : Finset V)
    (c : V → V → Bool) (i : Bool) (a r : ℕ) (cost : ℕ → ℕ)
    (hE : TriangleFree E) (hc : DeletionCost E W a cost)
    (hZ : Z ⊆ W) (hY : Y ⊆ Z)
    (hL : L ⊆ W \ Y) (hLZ : L ⊆ Z)
    (hLo : Independent E (L \ X))
    (hcompat : UniformCompatible E X c L i)
    (hclose : ∀ u ∈ L, ∀ v ∈ W, E u v → v ∈ Z)
    (hr : r < a) (hsmall : Z.card < cost (r+1))
    (hsafe : RankLE (augRel E X c) (splitVertices W X Y) a) :
    L.card ≤ r := by
  classical
  obtain ⟨I,hI,hi,hcard⟩ :=
    antineighborhood_witness E W Z a r cost hc hZ hr hsmall
  have hanti : ∀ u ∈ L, ∀ v ∈ I, ¬ E u v := by
    intro u hu v hv he
    obtain ⟨hvW,hvZ⟩ := Finset.mem_sdiff.mp (hI hv)
    exact hvZ (hclose u hu v hvW he)
  have hd : Disjoint L I := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvL hvI
    exact (Finset.mem_sdiff.mp (hI hvI)).2 (hLZ hvL)
  let J := L ∪ I
  have hJ : J ⊆ W \ Y := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvL | hvI
    · exact hL hvL
    · obtain ⟨hvW,hvZ⟩ := Finset.mem_sdiff.mp (hI hvI)
      exact Finset.mem_sdiff.mpr ⟨hvW,fun hvY => hvZ (hY hvY)⟩
  have hJo : Independent E (J \ X) := by
    intro u hu v hv he
    obtain ⟨huJ,huX⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hvJ,hvX⟩ := Finset.mem_sdiff.mp hv
    rcases Finset.mem_union.mp huJ with huL | huI
    · rcases Finset.mem_union.mp hvJ with hvL | hvI
      · exact hLo u (Finset.mem_sdiff.mpr ⟨huL,huX⟩)
          v (Finset.mem_sdiff.mpr ⟨hvL,hvX⟩) he
      · exact hanti u huL v hvI he
    · rcases Finset.mem_union.mp hvJ with hvL | hvI
      · exact hanti v hvL u huI (hE.symm _ _ he)
      · exact hi u huI v hvI he
  have hJc : UniformCompatible E X c J i := by
    intro u hu huX v hv hvX he
    rcases Finset.mem_union.mp hu with huL | huI
    · rcases Finset.mem_union.mp hv with hvL | hvI
      · exact hcompat u huL huX v hvL hvX he
      · exact False.elim (hanti u huL v hvI he)
    · rcases Finset.mem_union.mp hv with hvL | hvI
      · exact False.elim (hanti v hvL u huI (hE.symm _ _ he))
      · exact False.elim (hi u huI v hvI he)
  obtain ⟨D,hD,hDi,hDc⟩ := uniform_lift E X c W Y J i hJ hJo hJc
  have hb := hsafe D hD hDi
  have hjc : J.card = L.card + I.card := by
    unfold J
    exact Finset.card_union_of_disjoint hd
  omega

/-- Each sign-layer vertex cover must pay the entire local rank deficit. -/
theorem signed_cover_cost (E : V → V → Prop) (W X Y Z P Q C : Finset V)
    (c : V → V → Bool) (i : Bool) (a r : ℕ) (cost : ℕ → ℕ)
    (hE : TriangleFree E) (hc : DeletionCost E W a cost)
    (hZ : Z ⊆ W) (hY : Y ⊆ Z)
    (hP : P ⊆ X) (hQ : ∀ v ∈ Q, v ∉ X)
    (hQi : Independent E Q)
    (hK : P ∪ Q ⊆ W \ Y) (hKZ : P ∪ Q ⊆ Z)
    (hclose : ∀ u ∈ P ∪ Q, ∀ v ∈ W, E u v → v ∈ Z)
    (hr : r < a) (hsmall : Z.card < cost (r+1))
    (hC : C ⊆ P ∪ Q)
    (hcover : ∀ x ∈ P, ∀ u ∈ Q, E x u → c x u = i → x ∈ C ∨ u ∈ C)
    (hsafe : RankLE (augRel E X c) (splitVertices W X Y) a) :
    P.card + Q.card ≤ r + C.card := by
  classical
  let L := (P ∪ Q) \ C
  have hLsub : L ⊆ P ∪ Q := fun _ h => (Finset.mem_sdiff.mp h).1
  have hLq : ∀ u ∈ L \ X, u ∈ Q := by
    intro u hu
    obtain ⟨huL,huX⟩ := Finset.mem_sdiff.mp hu
    rcases Finset.mem_union.mp (hLsub huL) with huP | huQ
    · exact False.elim (huX (hP huP))
    · exact huQ
  have hLo : Independent E (L \ X) := by
    intro u hu v hv
    exact hQi u (hLq u hu) v (hLq v hv)
  have hcompat : UniformCompatible E X c L i := by
    intro x hx hxX u hu huX he hsign
    have hxP : x ∈ P := by
      rcases Finset.mem_union.mp (hLsub hx) with hxP | hxQ
      · exact hxP
      · exact False.elim (hQ x hxQ hxX)
    have huQ := hLq u (Finset.mem_sdiff.mpr ⟨hu,huX⟩)
    rcases hcover x hxP u huQ he hsign.symm with hxC | huC
    · exact (Finset.mem_sdiff.mp hx).2 hxC
    · exact (Finset.mem_sdiff.mp hu).2 huC
  have hb := local_uniform_capacity E W X Y Z L c i a r cost hE hc hZ hY
    (fun _ h => hK (hLsub h)) (fun _ h => hKZ (hLsub h))
    hLo hcompat (fun u hu => hclose u (hLsub hu)) hr hsmall hsafe
  have hd : Disjoint P Q := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvP hvQ
    exact hQ v hvQ (hP hvP)
  have hdc : Disjoint L C := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvL hvC
    exact (Finset.mem_sdiff.mp hvL).2 hvC
  have heq : L ∪ C = P ∪ Q := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with hvL | hvC
      · exact hLsub hvL
      · exact hC hvC
    · intro hv
      by_cases hvC : v ∈ C
      · exact Finset.mem_union.mpr (Or.inr hvC)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hv,hvC⟩))
  have hcardK := Finset.card_union_of_disjoint hd
  have hcardLC := Finset.card_union_of_disjoint hdc
  rw [heq] at hcardLC
  omega

/-- The two covers can overlap in vertices, but each pays the full
deficit. This is the cardinal inequality underlying the cut test. -/
theorem two_signed_cover_cost (E : V → V → Prop) (W X Y Z P Q C₀ C₁ : Finset V)
    (c : V → V → Bool) (a r : ℕ) (cost : ℕ → ℕ)
    (hE : TriangleFree E) (hc : DeletionCost E W a cost)
    (hZ : Z ⊆ W) (hY : Y ⊆ Z)
    (hP : P ⊆ X) (hQ : ∀ v ∈ Q, v ∉ X) (hQi : Independent E Q)
    (hK : P ∪ Q ⊆ W \ Y) (hKZ : P ∪ Q ⊆ Z)
    (hclose : ∀ u ∈ P ∪ Q, ∀ v ∈ W, E u v → v ∈ Z)
    (hr : r < a) (hsmall : Z.card < cost (r+1))
    (hC₀ : C₀ ⊆ P ∪ Q) (hC₁ : C₁ ⊆ P ∪ Q)
    (hcover₀ : ∀ x ∈ P, ∀ u ∈ Q, E x u → c x u = false → x ∈ C₀ ∨ u ∈ C₀)
    (hcover₁ : ∀ x ∈ P, ∀ u ∈ Q, E x u → c x u = true → x ∈ C₁ ∨ u ∈ C₁)
    (hsafe : RankLE (augRel E X c) (splitVertices W X Y) a) :
    2 * (P.card + Q.card) ≤ 2*r + C₀.card + C₁.card := by
  have h₀ := signed_cover_cost E W X Y Z P Q C₀ c false a r cost hE hc hZ hY
    hP hQ hQi hK hKZ hclose hr hsmall hC₀ hcover₀ hsafe
  have h₁ := signed_cover_cost E W X Y Z P Q C₁ c true a r cost hE hc hZ hY
    hP hQ hQi hK hKZ hclose hr hsmall hC₁ hcover₁ hsafe
  omega

end Erdos165.BipartiteRankLocks

#print axioms Erdos165.BipartiteRankLocks.local_uniform_capacity
#print axioms Erdos165.BipartiteRankLocks.signed_cover_cost
#print axioms Erdos165.BipartiteRankLocks.two_signed_cover_cost
