import BoundedFreeUnion

/-! Hajnal's free-set theorem for locally μ-bounded set maps at every cardinal κ > μ⁺.
The singular case constructs cofinally many regular-sized free rows, then uses
one intermediate regular cardinal to thin them simultaneously. -/

namespace OrdinalRay

open Set Cardinal Ordinal
open scoped Cardinal

/-- A singular target may have cofinality smaller than the local degree bound. -/
theorem singular_free_set_of_bounded_map {V : Type} [LinearOrder V] [WellFoundedLT V]
    (μ κ : Cardinal.{0}) (infinite : ℵ₀ ≤ μ) (sing : κ.IsSingular) (big : Order.succ μ < κ) (large : κ ≤ #V)
    (F : V → Set V) (small : ∀ x, #(F x) ≤ μ) :
    ∃ A : Set V, κ ≤ #A ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ F x := by
  classical
  obtain ⟨d, below, cofinal⟩ := cofinal_cardinal_layers κ
  let I := κ.ord.cof.ord.ToType
  let cutBase := max κ.ord.cof (Order.succ μ)
  let cutCard := Order.succ cutBase
  have omegaBase : ℵ₀ ≤ cutBase := (infinite.trans (Order.le_succ μ)).trans (le_max_right _ _)
  have cutRegular : cutCard.IsRegular := Cardinal.isRegular_succ omegaBase
  have cutSmall : cutCard < κ := sing.isSuccLimit.succ_lt (max_lt sing.cof_ord_lt big)
  have cofCut : κ.ord.cof < cutCard := (le_max_left _ _).trans_lt (Order.lt_succ cutBase)
  have succCut : Order.succ μ < cutCard := (le_max_right _ _).trans_lt (Order.lt_succ cutBase)
  let Z := cutCard.ord.ToType
  have cardZ : #Z = cutCard := by simp [Z]
  have cofZ : Order.cof Z = cutCard := (Ordinal.cof_toType cutCard.ord).trans cutRegular.cof_ord
  let _ : Nonempty Z := Cardinal.mk_ne_zero_iff.mp (by rw [cardZ]; exact cutRegular.ne_zero)
  let m (i : I) := Order.succ (max (d i) cutCard)
  have mreg (i : I) : (m i).IsRegular :=
    Cardinal.isRegular_succ (cutRegular.aleph0_le.trans (le_max_right _ _))
  have mlower (i : I) : cutCard < m i := (le_max_right _ _).trans_lt (Order.lt_succ _)
  have msmall (i : I) : m i < κ := sing.isSuccLimit.succ_lt (max_lt (below i) cutSmall)
  have width (i : I) : #({j : I // j < i}) < κ.ord.cof := by
    have h := Cardinal.mk_Iio_lt i
      (by change (#κ.ord.cof.ord.ToType).ord = typeLT κ.ord.cof.ord.ToType; simp)
    change #(Set.Iio i) < κ.ord.cof
    simpa only [I, Cardinal.mk_toType, Cardinal.card_ord] using h
  let R (i : I) := (m i).ord.ToType
  have total : κ ≤ #(Σ i : I, R i) := by
    by_contra! short
    obtain ⟨i, hi⟩ := cofinal (Order.succ (#(Σ j : I, R j))) (sing.isSuccLimit.succ_lt short)
    have ini : Function.Injective (Sigma.mk i : R i → Sigma R) := by
      intro x y h
      exact eq_of_heq (Sigma.mk.inj h).2
    have row : m i ≤ #(Sigma R) := by
      have hcard : #(R i) = m i := by simp only [R, Cardinal.mk_toType, Cardinal.card_ord]
      exact hcard.ge.trans (Cardinal.mk_le_of_injective ini)
    exact (Order.lt_succ (#(Sigma R))).not_ge
      (hi.trans ((le_max_left _ _).trans ((Order.le_succ _).trans row)))
  apply free_set_from_bounded_rows (I := I) (Z := Z) μ κ infinite
    ((Order.lt_succ μ).trans big) large width _ _ m msmall _ _ total F small
  · rw [cofZ]
    simpa [I] using cofCut
  · rw [cofZ]
    exact (Order.lt_succ μ).trans succCut
  · intro i
    rw [(mreg i).cof_ord]
    exact succCut.trans (mlower i)
  · intro i
    rw [cardZ, (mreg i).cof_ord]
    exact mlower i

/-- Every set mapping with local degree at most μ on a well-order of size at least κ
has a free set of size at least κ, provided μ is infinite and μ⁺ < κ. -/
theorem hajnal_free_set_bounded {V : Type} [LinearOrder V] [WellFoundedLT V]
    (μ κ : Cardinal.{0}) (infinite : ℵ₀ ≤ μ) (big : Order.succ μ < κ) (large : κ ≤ #V)
    (F : V → Set V) (small : ∀ x, #(F x) ≤ μ) :
    ∃ A : Set V, κ ≤ #A ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ F x := by
  rcases Cardinal.isRegular_or_isSingular (infinite.trans ((Order.le_succ μ).trans big.le)) with reg | sing
  · exact free_set_of_bounded_map μ κ infinite large (by rw [reg.cof_ord]; exact big) F small
  · exact singular_free_set_of_bounded_map μ κ infinite sing big large F small

end OrdinalRay

#print axioms OrdinalRay.singular_free_set_of_bounded_map
#print axioms OrdinalRay.hajnal_free_set_bounded
