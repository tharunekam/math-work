import RankedSweep

namespace OrdinalRay.RankedRequests

open SimpleGraph

universe u v w
variable {V : Type u} {I : Type v}

private theorem capture {X : Type w} (seq : ℕ → Finset X) (inc : Monotone seq)
    (F : Finset X) (hF : ∀ x ∈ F, ∃ n, x ∈ seq n) :
    ∃ n, ∀ x ∈ F, x ∈ seq n := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x F _ ih =>
    obtain ⟨n, hx⟩ := hF x (Finset.mem_insert_self _ _)
    obtain ⟨m, hm⟩ := ih (fun y hy => hF y (Finset.mem_insert_of_mem hy))
    refine ⟨max n m, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with yx | old
    · subst y
      exact inc (le_max_left _ _) hx
    · exact inc (le_max_right _ _) (hm y old)

/-- In a graph without a ray, one independent set is positive simultaneously
for every member of any finite initial family of positive ranked requests. -/
theorem independent_positive_family (D : RankedRequests V I) (G : SimpleGraph V)
    (hr : ¬ HasRay G) (F : Finset I) (live : ∀ i ∈ F, D.positive i Set.univ) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ i ∈ F, D.positive i S := by
  classical
  let start : Stage D G :=
    { chosen := ∅
      active := F
      rest := Set.univ
      ind := by simp
      safe := by simp
      live := live }
  let seq : ℕ → Stage D G := Nat.rec start
    (fun _ s => (sweep hr s s.active (fun _ h => h)).choose)
  have step (n : ℕ) : (seq n).chosen ⊆ (seq (n+1)).chosen ∧
      (seq n).active ⊆ (seq (n+1)).active ∧
      ∀ i ∈ (seq n).active, served (seq n) (seq (n+1)) i :=
    (sweep hr (seq n) (seq n).active (fun _ h => h)).choose_spec
  have verts : Monotone (fun n => (seq n).chosen) :=
    monotone_nat_of_le_succ (fun n => (step n).1)
  have tasks : Monotone (fun n => (seq n).active) :=
    monotone_nat_of_le_succ (fun n => (step n).2.1)
  let S : Set V := {x | ∃ n, x ∈ (seq n).chosen}
  let U : Set I := {i | ∃ n, i ∈ (seq n).active}
  have leaves (i : I) (hi : i ∈ U) (leaf : D.leaf i) : (S ∩ D.region i).Infinite := by
    obtain ⟨a, ha⟩ := hi
    intro fin
    obtain ⟨b, hb⟩ := capture _ verts fin.toFinset (fun x hx => (fin.mem_toFinset.mp hx).1)
    let n := max a b
    obtain ⟨x, picked, fresh, inside⟩ := ((step n).2.2 i (tasks (le_max_left _ _) ha)).1 leaf
    have hx : x ∈ S ∩ D.region i := ⟨⟨n+1, picked⟩, inside⟩
    exact fresh (verts (le_max_right _ _) (hb x (fin.mem_toFinset.mpr hx)))
  have branches (i : I) (hi : i ∈ U) (internal : ¬ D.leaf i) :
      {n : ℕ | D.child i n ∈ U}.Infinite := by
    obtain ⟨a, ha⟩ := hi
    intro fin
    have imageFin := fin.image (D.child i)
    obtain ⟨b, hb⟩ := capture _ tasks imageFin.toFinset (by
      intro j hj
      obtain ⟨m, hm, rfl⟩ := imageFin.mem_toFinset.mp hj
      exact hm)
    let n := max a b
    obtain ⟨m, activated, fresh⟩ :=
      ((step n).2.2 i (tasks (le_max_left _ _) ha)).2 internal
    have hm : D.child i m ∈ U := ⟨n+1, activated⟩
    exact fresh (tasks (le_max_right _ _) (hb _ (imageFin.mem_toFinset.mpr ⟨m, hm, rfl⟩)))
  refine ⟨S, (isIndepSet_iff G).2 ?_, ?_⟩
  · rintro x ⟨n, hx⟩ y ⟨m, hy⟩ different edge
    exact (seq (max n m)).ind (verts (le_max_left _ _) hx) (verts (le_max_right _ _) hy)
      different edge
  · intro i hi
    exact D.realize S U leaves branches i ⟨0, hi⟩

theorem independent_positive (D : RankedRequests V I) (G : SimpleGraph V)
    (hr : ¬ HasRay G) (i : I) (hi : D.positive i Set.univ) :
    ∃ S : Set V, G.IsIndepSet S ∧ D.positive i S := by
  classical
  obtain ⟨S, independent, positive⟩ := independent_positive_family D G hr {i} (by
    intro j hj
    have ji : j = i := Finset.mem_singleton.mp hj
    simpa only [ji] using hi)
  exact ⟨S, independent, positive i (Finset.mem_singleton_self i)⟩

end OrdinalRay.RankedRequests

#print axioms OrdinalRay.RankedRequests.independent_positive_family
#print axioms OrdinalRay.RankedRequests.independent_positive
