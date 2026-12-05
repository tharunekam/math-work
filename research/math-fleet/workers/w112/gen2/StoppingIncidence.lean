import StoppingFamilies

/-! Local incidence obstructions for the complete-lower-layer extension problem.
Every nonempty family of missing ridges has a physical coface of odd incidence.
A stopping family with such a coface forces disjoint cohorts at its exterior vertices. -/
namespace W112.StoppingIncidence
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies

def occupancy {m : ℕ} (C : Family m) (T : Face m) : ℕ :=
  (C.filter (· ⊆ T)).card

private theorem complement_layer {m p : ℕ} (C : Family m)
    (degrees : ∀ s ∈ C, s.card = p) :
    (Finset.univ.filter (fun face : Face m => face.card = p ∧ face ∉ Cᶜ)) = C := by
  classical
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_not]
  exact ⟨And.right, fun h => ⟨degrees s h,h⟩⟩

/-- On the original simplex, projection to any nonempty subfamily of missing
ridges has an odd physical column when all faces in the lower layer are present. -/
theorem odd_in_subfamily {m p : ℕ} {X C : Family m} (hp : 2 ≤ p)
    (ac : Acyclic X) (lower : ∀ s : Face m, s.card = p-1 → s∈X)
    (sub : C ⊆ missing X p) (nonempty : C.Nonempty) :
    ∃ T : Face m, T.card=p+1 ∧ Odd (occupancy C T) := by
  classical
  obtain ⟨e,he⟩ := nonempty
  have degrees (s : Face m) (hs : s∈C) : s.card=p := (Finset.mem_filter.mp (sub hs)).2.1
  have size := degrees e he
  by_contra hno
  have hall (T : Face m) (dt : T.card=p+1) :
      Even (((Finset.univ.filter (fun face : Face m => face.card=p ∧ face∉Cᶜ)).filter (· ⊆ T)).card) := by
    rw [complement_layer C degrees]
    exact Nat.not_odd_iff_even.mp (fun ho => hno ⟨T,dt,ho⟩)
  let b : Face m → ℤ := fun s => if e=s then 1 else 0
  have chain : IsChain X (p-2) (bd b) := by
    intro t ht
    have dt := (bd_unit_support ht).2
    exact ⟨lower t (by omega),by omega⟩
  obtain ⟨d,hd,same⟩ := ac (p-2) (bd b) chain (bd_bd b)
  obtain ⟨a,_⟩ := Finset.card_pos.mp (show 0<e.card by omega)
  have dc (s : Face m) (h : d s≠0) : s.card=p := by
    have ds := (hd s h).2
    omega
  have bc (s : Face m) (h : b s≠0) : s.card=p := by
    by_contra ne
    have different : e≠s := fun eq => ne (eq ▸ size)
    exact h (by simp [b,different])
  have pair : (∑ t : Face m, (if a∉t ∧ insert a t∉Cᶜ then (1 : ZMod 2) else 0) * (bd d t : ZMod 2)) =
      ∑ t : Face m, (if a∉t ∧ insert a t∉Cᶜ then (1 : ZMod 2) else 0) * (bd b t : ZMod 2) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [same]
  rw [evaluate_missing a hall d dc, evaluate_missing a hall b bc] at pair
  have left : (∑ s : Face m, if s∉Cᶜ then (d s : ZMod 2) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : s∈C
    · have zero : d s=0 := by
        by_contra h
        exact (Finset.mem_filter.mp (sub hs)).2.2 (hd s h).1
      simp [zero]
    · simp [hs]
  have right : (∑ s : Face m, if s∉Cᶜ then (b s : ZMod 2) else 0)=1 := by
    rw [Finset.sum_eq_single e]
    · simp [b,he]
    · intro t _ hte
      simp [b,hte.symm]
    · simp
  rw [left,right] at pair
  exact zero_ne_one pair

end W112.StoppingIncidence
