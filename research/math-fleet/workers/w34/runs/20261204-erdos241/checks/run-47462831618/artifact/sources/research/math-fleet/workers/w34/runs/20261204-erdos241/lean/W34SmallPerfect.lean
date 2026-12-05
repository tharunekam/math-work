import W34GroupSigned

/-!
# Perfect finite B3 witnesses at cardinalities one, two and three

The computation enumerates ordered triples of the explicit finite set.
The multiset reduction below includes repeated labels. All decisions are
evaluated by the Lean kernel.
-/

namespace W34SmallPerfect

open W34GroupSigned

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def orderedCheck (A : Finset G) : Prop :=
  ∀ p ∈ (A ×ˢ A) ×ˢ A, ∀ q ∈ (A ×ˢ A) ×ˢ A,
    p.1.1+p.1.2+p.2 = q.1.1+q.1.2+q.2 →
      ({p.1.1,p.1.2,p.2} : Multiset G) = {q.1.1,q.1.2,q.2}

omit [DecidableEq G] in
theorem isB3_of_orderedCheck {A : Finset G} (h : orderedCheck A) : IsB3 A := by
  intro m n hm hn hms hns hs
  obtain ⟨a,b,c,rfl⟩ := Multiset.card_eq_three.mp hm
  obtain ⟨d,e,f,rfl⟩ := Multiset.card_eq_three.mp hn
  have pm : ((a,b),c) ∈ (A ×ˢ A) ×ˢ A :=
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hms a (by simp),hms b (by simp)⟩,
      hms c (by simp)⟩
  have qm : ((d,e),f) ∈ (A ×ˢ A) ×ˢ A :=
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hns d (by simp),hns e (by simp)⟩,
      hns f (by simp)⟩
  apply h _ pm _ qm
  simpa [add_assoc] using hs

def singletonWitness : Finset (ZMod 1) := {0}

def pairWitness : Finset (ZMod 4) := {0,1}

def tripleWitness : Finset (ZMod 2 × ZMod 6) := {(0,0),(0,1),(1,2)}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem singleton_perfect :
    singletonWitness.card=1 ∧ IsB3 singletonWitness ∧ signedSupport singletonWitness=Finset.univ := by
  refine ⟨by decide, isB3_of_orderedCheck ?_, by decide⟩
  unfold orderedCheck
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pair_perfect :
    pairWitness.card=2 ∧ IsB3 pairWitness ∧ signedSupport pairWitness=Finset.univ := by
  refine ⟨by decide, isB3_of_orderedCheck ?_, by decide⟩
  unfold orderedCheck
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem triple_perfect :
    tripleWitness.card=3 ∧ IsB3 tripleWitness ∧ signedSupport tripleWitness=Finset.univ := by
  refine ⟨by decide, isB3_of_orderedCheck ?_, by decide⟩
  unfold orderedCheck
  decide

end W34SmallPerfect
