import C4IndependentCounting

/-!
# Private-neighbor replacement in a maximum independent set

This exchange lemma is valid for every simple graph. In the application to
Erdős 159, C4-freeness controls the private-neighbor fibers separately.
The distinguished outside vertex must be distinct from all representatives.
Two actual neighbors in the independent set imply this necessary condition.
-/

namespace Erdos159Research

open SimpleGraph Finset

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Private representatives belonging to distinct vertices are distinct. -/
theorem private_representatives_injective {I T : Finset V} (hTI : T ⊆ I)
    (p : V → V) (hp : ∀ v ∈ T, PrivateNeighbor G I v (p v)) :
    Set.InjOn p (T : Set V) := by
  intro v hv w hw heq
  have hedge : G.Adj (p v) w := by
    rw [heq]
    exact (hp w hw).2.1.symm
  exact ((hp v hv).2.2 w (hTI hw) hedge).symm

/-- Two distinct neighbors in `I` rule out being any private representative. -/
theorem two_neighbors_not_private {I : Finset V} {q a b v : V}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    (hqa : G.Adj q a) (hqb : G.Adj q b) : ¬ PrivateNeighbor G I v q := by
  intro hprivate
  exact hab ((hprivate.2.2 a ha hqa).trans (hprivate.2.2 b hb hqb).symm)

/--
Replacing `T` by independent private representatives and one further vertex
would strictly enlarge a maximum independent set. The explicit image exclusion
ensures that the additional vertex really is an additional vertex.
-/
theorem maximum_private_exchange [Finite V] [DecidableEq V] {I T : Finset V}
    (hI : G.IsMaximumIndepSet I) (hTI : T ⊆ I) (q : V) (p : V → V)
    (hq : q ∉ I)
    (hsupport : ∀ v ∈ I, G.Adj q v → v ∈ T)
    (hp : ∀ v ∈ T, PrivateNeighbor G I v (p v))
    (hpair : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → ¬ G.Adj (p v) (p w))
    (havoid : ∀ v ∈ T, ¬ G.Adj q (p v))
    (hqrep : q ∉ T.image p) : False := by
  classical
  let R : Finset V := (I \ T) ∪ T.image p
  have hcross : ∀ a ∈ I \ T, ∀ b ∈ T.image p, ¬ G.Adj a b := by
    intro a ha b hb hadj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    have hav : a = v := (hp v hv).2.2 a (Finset.mem_sdiff.mp ha).1 hadj.symm
    apply (Finset.mem_sdiff.mp ha).2
    simpa [hav] using hv
  have hR : G.IsIndepSet R := by
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp hb with hb | hb
      · exact hI.isIndepSet (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 hab
      · exact hcross a ha b hb
    · rcases Finset.mem_union.mp hb with hb | hb
      · intro hadj
        exact hcross b hb a ha hadj.symm
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
        have hvw : v ≠ w := fun heq => hab (congrArg p heq)
        exact hpair v hv w hw hvw
  have hqavoid : ∀ a ∈ R, ¬ G.Adj q a := by
    intro a ha hadj
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (Finset.mem_sdiff.mp ha).2 (hsupport a (Finset.mem_sdiff.mp ha).1 hadj)
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      exact havoid v hv hadj
  have hJ : G.IsIndepSet ((insert q R : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact hqavoid b hb
    · rcases hb with rfl | hb
      · intro hadj
        exact hqavoid a ha hadj.symm
      · exact hR ha hb hab
  have hdisjoint : Disjoint (I \ T) (T.image p) := by
    apply Finset.disjoint_left.mpr
    intro a ha hrep
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hrep
    exact (hp v hv).1 (Finset.mem_sdiff.mp ha).1
  have hrep_card : (T.image p).card = T.card :=
    Finset.card_image_of_injOn (private_representatives_injective G hTI p hp)
  have hR_card : R.card = I.card := by
    calc
      R.card = (I \ T).card + (T.image p).card := Finset.card_union_of_disjoint hdisjoint
      _ = (I \ T).card + T.card := by rw [hrep_card]
      _ = I.card := Finset.card_sdiff_add_card_eq_card hTI
  have hqR : q ∉ R := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hmem | hmem
    · exact hq (Finset.mem_sdiff.mp hmem).1
    · exact hqrep hmem
  have hmaximum := hI.maximum (insert q R) hJ
  rw [Finset.card_insert_of_notMem hqR, hR_card] at hmaximum
  omega

/-- The useful specialization: two actual `I`-neighbors make image exclusion automatic. -/
theorem maximum_private_exchange_two_neighbors [Finite V] {I T : Finset V}
    (hI : G.IsMaximumIndepSet I) (hTI : T ⊆ I) (q : V) (p : V → V)
    (hq : q ∉ I)
    (hsupport : ∀ v ∈ I, G.Adj q v → v ∈ T)
    (hp : ∀ v ∈ T, PrivateNeighbor G I v (p v))
    (hpair : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → ¬ G.Adj (p v) (p w))
    (havoid : ∀ v ∈ T, ¬ G.Adj q (p v))
    {a b : V} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    (hqa : G.Adj q a) (hqb : G.Adj q b) : False := by
  classical
  apply maximum_private_exchange G hI hTI q p hq hsupport hp hpair havoid
  intro hmem
  obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hmem
  have hprivate : PrivateNeighbor G I v q := by
    simpa [heq] using hp v hv
  exact two_neighbors_not_private G ha hb hab hqa hqb hprivate

end Erdos159Research
