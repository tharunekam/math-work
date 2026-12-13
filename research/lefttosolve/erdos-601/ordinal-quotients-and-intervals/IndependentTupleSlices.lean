import MultipleReservoirWitnesses
import JointIndependentTuples

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- A conflict between two tuples is an edge joining some two of their entries. -/
def tupleConflicts {V I J : Type} (G : SimpleGraph V) (p : J → I → V) : SimpleGraph J where
  Adj x y := x ≠ y ∧ ∃ a b, G.Adj (p x a) (p y b)
  symm := ⟨fun _ _ ⟨ne,a,b,h⟩ => ⟨ne.symm,b,a,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Pair conflicts between independent tuples of a fixed finite shape admit no infinite clique. -/
theorem tupleConflicts_no_infinite_clique {V I J : Type} [Finite I]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (p : J → I → V)
    (within : ∀ j a b, ¬ G.Adj (p j a) (p j b)) :
    ¬ ∃ e : ℕ → J, Function.Injective e ∧ ∀ x y, x < y → (tupleConflicts G p).Adj (e x) (e y) := by
  rintro ⟨e,_,clique⟩
  obtain ⟨f,inj,avoid⟩ := infinite_jointly_independent_tuples G rayless (fun n => p (e n)) (fun n => within (e n))
  have edge : (tupleConflicts G p).Adj (e (f 0)) (e (f 1)) := by
    rcases lt_trichotomy (f 0) (f 1) with lt | eq | gt
    · exact clique _ _ lt
    · exact (Nat.zero_ne_one (inj eq)).elim
    · exact (clique _ _ gt).symm
  obtain ⟨a,b,h⟩ := edge.2
  exact avoid 0 1 a b h

/-- For any infinite cardinal κ, infinitely many private points per slice suffice
to construct κ independent tuples. Distinct slices have distinct entries in each row. -/
theorem independent_tuple_slices {V I : Type} [Finite I] {κ : Cardinal} (inf : ℵ₀ ≤ κ)
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (A : I → Set V) (large : ∀ i, κ ≤ #(A i)) :
    ∃ p : κ.ord.ToType → I → V, (∀ k i, p k i ∈ A i) ∧
      (∀ i, Function.Injective (fun k => p k i)) ∧ ∀ k i j, ¬ G.Adj (p k i) (p k j) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl empty => exact ⟨fun _ i => isEmptyElim i,fun _ i => isEmptyElim i,
      fun i => isEmptyElim i,fun _ i => isEmptyElim i⟩
  | inr inhabited =>
    let K := κ.ord.ToType
    have size : #K = κ := by simp [K]
    have cap : #(K × ℕ) ≤ κ := by
      simp only [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mk_nat,size]
      exact Cardinal.mul_le_of_le inf le_rfl inf
    let e (i : I) : K × ℕ ↪ A i := Classical.choice ((Cardinal.le_def _ _).mp (cap.trans (large i)))
    let T (k : K) (i : I) := Set.range (fun n : ℕ => (e i (k,n)).val)
    have enough (k : K) (i : I) : ℵ₀ ≤ #(T k i) := by
      let g (n : ℕ) : T k i := ⟨(e i (k,n)).val,n,rfl⟩
      have gi : Function.Injective g := by
        intro a b h
        have v : (e i (k,a)).val = (e i (k,b)).val := congrArg (fun z : T k i => z.val) h
        exact congrArg Prod.snd ((e i).injective (Subtype.ext v))
      simpa only [Cardinal.mk_nat] using Cardinal.mk_le_of_injective gi
    have chosen (k : K) := independent_hitting_large_reservoirs (martinAxiomFor_countable I)
      Cardinal.isRegular_aleph0 (Cardinal.lt_aleph0_iff_finite.mpr inferInstance) G rayless (T k) (enough k)
    choose S independent visit using chosen
    have pick (k : K) (i : I) : ∃ n : ℕ, (e i (k,n)).val ∈ S k := by
      obtain ⟨x,h,n,rfl⟩ := visit k i
      exact ⟨n,h⟩
    choose n selected using pick
    refine ⟨fun k i => (e i (k,n k i)).val, fun k i => (e i _).property,?_,?_⟩
    · intro i a b h
      exact congrArg Prod.fst ((e i).injective (Subtype.ext h))
    · intro k i j edge
      exact (isIndepSet_iff G).mp (independent k) (selected k i) (selected k j) edge.ne edge

end OrdinalRay

#print axioms OrdinalRay.tupleConflicts_no_infinite_clique
#print axioms OrdinalRay.independent_tuple_slices
