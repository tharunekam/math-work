import OrdinalBlocks

/-! Transfer independent sets from selected columns along injections. -/

namespace OrdinalRay

open SimpleGraph

universe u

/-- Pull a graph back along an injection. The image of every independent set is
independent, including when the original vertices have infinite degree. -/
theorem independent_image_of_pullback {A B : Type u} (G : SimpleGraph B)
    (e : A ↪ B) {T : Set A} (h : (G.comap e).IsIndepSet T) :
    G.IsIndepSet (e '' T) := by
  apply (isIndepSet_iff G).2
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  exact h hx hy (fun eq => hne (congrArg e eq))

/-- Each column need only contain infinitely many finite-degree vertices.
The resulting independent set uses only such vertices. -/
theorem simultaneous_good_columns {J : Type u} (G : SimpleGraph (J × ℕ))
    (rich : ∀ i : J, {n : ℕ | (G.neighborSet (i,n)).Finite}.Infinite) :
    ∃ S : Set (J × ℕ), G.IsIndepSet S ∧
      (∀ x ∈ S, (G.neighborSet x).Finite) ∧
      ∀ i : J, {n : ℕ | (i,n) ∈ S}.Infinite := by
  classical
  let pick (i : J) := Nat.nth (fun n : ℕ => (G.neighborSet (i,n)).Finite)
  have inc (i : J) : StrictMono (pick i) := Nat.nth_strictMono (rich i)
  have good (i : J) (n : ℕ) : (G.neighborSet (i,pick i n)).Finite :=
    Nat.nth_mem_of_infinite (rich i) n
  let e : (J × ℕ) ↪ (J × ℕ) :=
    { toFun := fun x => (x.1, pick x.1 x.2)
      inj' := by
        rintro ⟨i,n⟩ ⟨j,m⟩ eq
        have ij : i = j := congrArg Prod.fst eq
        subst j
        have nm : n = m := (inc i).injective (congrArg Prod.snd eq)
        exact congrArg (fun t : ℕ => (i,t)) nm }
  have loc (x : J × ℕ) : ((G.comap e).neighborSet x).Finite :=
    (good x.1 x.2).preimage e.injective.injOn
  obtain ⟨T, ht, plentiful⟩ := simultaneous_all_columns (G.comap e) loc
  refine ⟨e '' T, independent_image_of_pullback G e ht, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact good x.1 x.2
  · intro i
    apply ((plentiful i).image (inc i).injective.injOn).mono
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨(i,n),hn,rfl⟩

/-- If every independent set misses all but finitely many points of some
column, one column has only finitely many finite-degree vertices. -/
theorem finite_good_column_of_obstruction {J : Type u} (G : SimpleGraph (J × ℕ))
    (obstruct : ∀ S : Set (J × ℕ), G.IsIndepSet S →
      ∃ i : J, {n : ℕ | (i,n) ∈ S}.Finite) :
    ∃ i : J, {n : ℕ | (G.neighborSet (i,n)).Finite}.Finite := by
  classical
  by_contra! all
  obtain ⟨S, hi, _, meets⟩ := simultaneous_good_columns G all
  obtain ⟨i, hf⟩ := obstruct S hi
  exact meets i hf

end OrdinalRay

#print axioms OrdinalRay.independent_image_of_pullback
#print axioms OrdinalRay.simultaneous_good_columns
#print axioms OrdinalRay.finite_good_column_of_obstruction
