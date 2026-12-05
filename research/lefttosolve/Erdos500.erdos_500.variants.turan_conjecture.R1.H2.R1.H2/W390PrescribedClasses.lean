import W390Representatives

/-! Realization of prescribed finite vertex-class sizes on an initial segment. -/

namespace W390PrescribedClasses

open W390Representatives

private def fiberEquiv {U V I : Type*} (e : U ≃ V) (c : V → I) (i : I) :
    Fiber (c ∘ e) i ≃ Fiber c i where
  toFun x := ⟨e x.val, x.property⟩
  invFun y := ⟨e.symm y.val, by simpa only [Function.comp_apply, e.apply_symm_apply] using y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

private def sigmaFiber {I : Type*} (size : I → ℕ) (i : I) :
    Fiber (fun x : (j : I) × Fin (size j) => x.1) i ≃ Fin (size i) where
  toFun x := Fin.cast (congrArg size x.property) x.val.2
  invFun z := ⟨⟨i, z⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨j, z⟩, eq⟩
    change j = i at eq
    subst j
    rfl
  right_inv _ := rfl

/-- Individual class sizes may even vanish. -/
theorem exists_coloring {I : Type*} [Fintype I] [DecidableEq I]
    (size : I → ℕ) (n : ℕ) (total : ∑ i, size i = n) :
    ∃ c : Fin n → I, ∀ i, Fintype.card (Fiber c i) = size i := by
  classical
  let U := (j : I) × Fin (size j)
  have hn : Fintype.card U = n := by
    simpa only [U, Fintype.card_sigma, Fintype.card_fin] using total
  let equiv : U ≃ Fin n := Fintype.equivFinOfCardEq hn
  let proj : U → I := fun x => x.1
  refine ⟨proj ∘ equiv.symm, fun i => ?_⟩
  calc
    Fintype.card (Fiber (proj ∘ equiv.symm) i) = Fintype.card (Fiber proj i) :=
      Fintype.card_congr (fiberEquiv equiv.symm proj i)
    _ = Fintype.card (Fin (size i)) := Fintype.card_congr (sigmaFiber size i)
    _ = size i := Fintype.card_fin _

theorem two_size_coloring {I : Type*} [Fintype I] [DecidableEq I]
    (heavy : Finset I) (q M n : ℕ)
    (total : (Fintype.card I - heavy.card) * q + heavy.card * M = n) :
    ∃ c : Fin n → I, ∀ i, Fintype.card (Fiber c i) = if i ∈ heavy then M else q := by
  classical
  let size := fun i => if i ∈ heavy then M else q
  apply exists_coloring size n
  have fh : Finset.univ.filter (fun i => i ∈ heavy) = heavy := by ext i; simp
  have fl : Finset.univ.filter (fun i => i ∉ heavy) = Finset.univ \ heavy := by ext i; simp
  have split := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ heavy) size
  rw [fh, fl] at split
  have high : (∑ i ∈ heavy, size i) = heavy.card * M := by
    calc
      _ = ∑ _i ∈ heavy, M := Finset.sum_congr rfl (fun _ hi => if_pos hi)
      _ = _ := by simp
  have low : (∑ i ∈ Finset.univ \ heavy, size i) = (Finset.univ \ heavy).card * q := by
    calc
      _ = ∑ _i ∈ Finset.univ \ heavy, q := Finset.sum_congr rfl
        (fun _ hi => if_neg (Finset.mem_sdiff.mp hi).2)
      _ = _ := by simp
  have cards := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ heavy)
  rw [Finset.card_univ] at cards
  have comp : (Finset.univ \ heavy).card = Fintype.card I - heavy.card := by omega
  rw [← split, high, low, comp]
  exact (Nat.add_comm _ _).trans total

end W390PrescribedClasses
