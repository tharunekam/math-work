import UniformReservoirHitting

namespace OrdinalRay

open Set SimpleGraph Filter Cardinal
open scoped Cardinal

/-- Reindex a dense family along a surjection. -/
theorem martinAxiomFor_of_surjective {I J : Type} (ma : MartinAxiomFor I) (f : I → J)
    (onto : Function.Surjective f) : MartinAxiomFor J := by
  intro P _ _ ccc D dense
  obtain ⟨F,nonempty,directed,hit⟩ := ma P ccc (fun i => D (f i)) (fun i => dense (f i))
  refine ⟨F,nonempty,directed,?_⟩
  intro j
  obtain ⟨i,rfl⟩ := onto j
  exact hit i

/-- Countably many dense requirements are always simultaneously attainable. -/
theorem martinAxiomFor_countable (I : Type) [Countable I] [Nonempty I] : MartinAxiomFor I := by
  obtain ⟨f,onto⟩ := exists_surjective_nat I
  exact martinAxiomFor_of_surjective martinAxiomFor_nat f onto

/-- Each large reservoir contains a full set of independently chosen representatives
of a prescribed target cardinality. The slices used for different reservoirs may overlap. -/
theorem independent_many_per_large_reservoir {V I J : Type} (ma : MartinAxiomFor (I × J))
    {κ : Cardinal} (reg : κ.IsRegular) (width : #(I × J) < κ) (copies : #J ≤ κ)
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (A : I → Set V) (large : ∀ i, κ ≤ #(A i)) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, #J ≤ #(S ∩ A i : Set V) := by
  classical
  let K := κ.ord.ToType
  have mkK : #K = κ := by simp [K]
  have capacity : #(J × K) ≤ κ := by
    simp only [Cardinal.mk_prod,Cardinal.lift_id,mkK]
    calc
      #J * κ ≤ κ * κ := by gcongr
      _ = κ := Cardinal.mul_eq_self reg.aleph0_le
  let e (i : I) : J × K ↪ A i := Classical.choice ((Cardinal.le_def _ _).mp (capacity.trans (large i)))
  let T (r : I × J) : Set V := Set.range (fun k : K => (e r.1 (r.2,k)).val)
  have big (r : I × J) : κ ≤ #(T r) := by
    let embed (k : K) : T r := ⟨(e r.1 (r.2,k)).val,k,rfl⟩
    have inj : Function.Injective embed := by
      intro k l eq
      have v : (e r.1 (r.2,k)).val = (e r.1 (r.2,l)).val := congrArg (fun z : T r => z.val) eq
      have same : e r.1 (r.2,k) = e r.1 (r.2,l) := Subtype.ext v
      exact congrArg Prod.snd ((e r.1).injective same)
    exact mkK ▸ Cardinal.mk_le_of_injective inj
  obtain ⟨S,ind,hits⟩ := independent_hitting_large_reservoirs ma reg width G rayless T big
  have found (i : I) (j : J) : ∃ k : K, (e i (j,k)).val ∈ S := by
    obtain ⟨x,hx,k,eq⟩ := hits (i,j)
    subst x
    exact ⟨k,hx⟩
  choose atIndex lands using found
  refine ⟨S,ind,?_⟩
  intro i
  let g (j : J) : (S ∩ A i : Set V) :=
    ⟨(e i (j,atIndex i j)).val,lands i j,(e i (j,atIndex i j)).property⟩
  have inj : Function.Injective g := by
    intro j l eq
    have v : (e i (j,atIndex i j)).val = (e i (l,atIndex i l)).val :=
      congrArg (fun z : (S ∩ A i : Set V) => z.val) eq
    have same : e i (j,atIndex i j) = e i (l,atIndex i l) := Subtype.ext v
    exact congrArg Prod.fst ((e i).injective same)
  exact Cardinal.mk_le_of_injective inj

/-- One independent set meets every member of any countable sequence of uncountable
sets infinitely often, with no bound on the degrees in the original graph. -/
theorem independently_hit_uncountable_sets_infinitely {V : Type} (G : SimpleGraph V)
    (rayless : ¬ HasRay G) (A : ℕ → Set V) (large : ∀ i, ¬ (A i).Countable) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, (S ∩ A i).Infinite := by
  have size (i : ℕ) : ℵ₁ ≤ #(A i) := not_lt.mp (fun h => large i
    (Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp h)))
  obtain ⟨S,ind,inside⟩ := independent_many_per_large_reservoir
    (martinAxiomFor_countable (ℕ × ℕ)) Cardinal.isRegular_aleph_one (by simp) (by simp)
    G rayless A size
  refine ⟨S,ind,fun i => ?_⟩
  intro fin
  exact (not_lt_of_ge (inside i)) (by simpa using Set.Finite.lt_aleph0 fin)

end OrdinalRay

#print axioms OrdinalRay.martinAxiomFor_of_surjective
#print axioms OrdinalRay.martinAxiomFor_countable
#print axioms OrdinalRay.independent_many_per_large_reservoir
#print axioms OrdinalRay.independently_hit_uncountable_sets_infinitely
