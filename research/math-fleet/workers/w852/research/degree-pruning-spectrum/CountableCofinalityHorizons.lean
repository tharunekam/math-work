import HorizonCardinalProfiles

/-! A sharp rayless counterexample at every infinite threshold of countable cofinality. -/

namespace DegreePruning

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- Countable cofinality allows a rayless root to survive every finite game
while each exact horizon occurs on strictly fewer than κ neighbors. This
also applies to uncountable singular cardinals of countable cofinality. -/
theorem small_exact_fibers_of_countable_cofinality {κ : Cardinal}
    (inf : ℵ₀ ≤ κ) (cf : κ.ord.cof = ℵ₀) :
    ∃ (V : Type) (G : SimpleGraph V) (r : V), ¬ OrdinalRay.HasRay G ∧
      (∀ n : ℕ, wins κ G.neighborSet n r) ∧
      (∀ n : ℕ, #(exactHorizonNeighbors κ G.neighborSet r n) < κ) ∧
      ∀ w ∈ G.neighborSet r, ∃ n : ℕ, ¬ wins κ G.neighborSet n w := by
  classical
  let B := κ.ord.ToType
  let stage (n : ℕ) : Set.Iio ω := ⟨n,Ordinal.natCast_lt_omega0 n⟩
  have strict : StrictMono stage := by
    intro i j h
    change (i : Ordinal) < (j : Ordinal)
    exact_mod_cast h
  obtain ⟨f,hf⟩ := Ordinal.exists_isFundamentalSeq (o := κ.ord)
    (show κ.ord.cof.ord = ω by rw [cf]; simp)
  let cut (n : ℕ) : B := Ordinal.ToType.mk (f (stage n))
  have increasing : StrictMono cut :=
    Ordinal.ToType.mk.strictMono.comp (hf.strictMono.comp strict)
  have reaches (b : B) : ∃ m : ℕ, b ≤ cut m := by
    obtain ⟨_,⟨i,rfl⟩,above⟩ := hf.isCofinal_range (Ordinal.ToType.mk.symm b)
    obtain ⟨m,eq⟩ := Ordinal.lt_omega0.mp i.property
    have same : i = stage m := Subtype.ext eq
    rw [same] at above
    have lifted := (Ordinal.ToType.mk (o := κ.ord)).monotone above
    exact ⟨m,by simpa only [OrderIso.apply_symm_apply] using lifted⟩
  let S (n : ℕ) : Set B := Set.Iio (cut n)
  have small (n : ℕ) : #(S n) < κ := Cardinal.mk_Iio_toType_ord_lt (cut n)
  have tails (n : ℕ) : κ ≤ #({z : ℕ × B | n ≤ z.1 ∧ z.2 ∈ S z.1} : Set (ℕ × B)) := by
    have ex (b : B) : ∃ j : ℕ, n ≤ j ∧ b ∈ S j := by
      obtain ⟨m,hm⟩ := reaches b
      exact ⟨n+m+1,by omega,hm.trans_lt (increasing (by omega : m < n+m+1))⟩
    choose index after mem using ex
    let ins (b : B) : {z : ℕ × B | n ≤ z.1 ∧ z.2 ∈ S z.1} :=
      ⟨(index b,b),after b,mem b⟩
    have injective : Function.Injective ins := by
      intro b c eq
      exact congrArg (fun z => z.val.2) eq
    exact (Cardinal.mk_ord_toType κ).symm.le.trans (Cardinal.mk_le_of_injective injective)
  obtain ⟨V,G,r,rayless,win,card,finite⟩ :=
    rayless_realizes_horizon_cardinals inf (Cardinal.mk_ord_toType κ).ge S tails
  exact ⟨V,G,r,rayless,win,fun n => (card n).trans_lt (small n),finite⟩

/-- The threshold on cofinality is necessary and sufficient for the local
multiplicity conclusion in all rayless graphs. -/
theorem uncountable_cofinality_iff_large_exact_horizons {κ : Cardinal} (inf : ℵ₀ ≤ κ) :
    ℵ₀ < κ.ord.cof ↔
      ∀ (V : Type) (G : SimpleGraph V) (r : V), ¬ OrdinalRay.HasRay G →
        (∀ n : ℕ, wins κ G.neighborSet n r) →
        #(G.neighborSet r ∩ {w | ∀ n : ℕ, wins κ G.neighborSet n w} : Set V) < κ →
        ∀ n : ℕ, ∃ m, n ≤ m ∧ κ ≤ #(exactHorizonNeighbors κ G.neighborSet r m) := by
  constructor
  · intro cofinal V G r _ play few n
    exact exact_horizon_fibers_of_uncountable_cofinality cofinal G.neighborSet r play few n
  · intro universal
    by_contra small
    have lower : ℵ₀ ≤ κ.ord.cof :=
      Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr (isSuccLimit_ord inf))
    obtain ⟨V,G,r,rayless,play,fibers,stop⟩ :=
      small_exact_fibers_of_countable_cofinality inf (le_antisymm (le_of_not_gt small) lower)
    have empty : (G.neighborSet r ∩ {w | ∀ n : ℕ, wins κ G.neighborSet n w} : Set V) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro w ⟨adj,win⟩
      obtain ⟨j,loss⟩ := stop w adj
      exact loss (win j)
    have few : #(G.neighborSet r ∩ {w | ∀ n : ℕ, wins κ G.neighborSet n w} : Set V) < κ := by
      rw [empty]
      simpa using (Cardinal.aleph0_pos.trans_le inf)
    obtain ⟨m,_,large⟩ := universal V G r rayless play few 0
    exact (fibers m).not_ge large

end DegreePruning

#print axioms DegreePruning.small_exact_fibers_of_countable_cofinality

#print axioms DegreePruning.uncountable_cofinality_iff_large_exact_horizons
