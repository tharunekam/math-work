import SingularFreeUnion

/-! Hajnal's free-set theorem for countable-valued maps on cardinals above aleph one.
The singular case constructs cofinally many regular-sized free rows, then uses
one intermediate regular cardinal to thin them simultaneously. -/

namespace OrdinalRay

open Set Cardinal Ordinal
open scoped Cardinal

/-- The singular-cardinal case for countable-valued mappings, with no
assumption that the cofinality of the target exceeds aleph one. -/
theorem singular_free_set_of_countable_map {V : Type} [LinearOrder V] [WellFoundedLT V]
    (κ : Cardinal.{0}) (sing : κ.IsSingular) (big : ℵ₁ < κ) (large : κ ≤ #V)
    (F : V → Set V) (small : ∀ x, (F x).Countable) :
    ∃ A : Set V, κ ≤ #A ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ F x := by
  classical
  obtain ⟨d, below, cofinal⟩ := cofinal_cardinal_layers κ
  let I := κ.ord.cof.ord.ToType
  let cutBase := max κ.ord.cof ℵ₁
  let cutCard := Order.succ cutBase
  have omegaBase : ℵ₀ ≤ cutBase := Cardinal.aleph0_lt_aleph_one.le.trans (le_max_right _ _)
  have cutRegular : cutCard.IsRegular := Cardinal.isRegular_succ omegaBase
  have cutSmall : cutCard < κ := sing.isSuccLimit.succ_lt (max_lt sing.cof_ord_lt big)
  have cofCut : κ.ord.cof < cutCard := (le_max_left _ _).trans_lt (Order.lt_succ cutBase)
  have alephCut : ℵ₁ < cutCard := (le_max_right _ _).trans_lt (Order.lt_succ cutBase)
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
  apply free_set_from_cofinal_rows (I := I) (Z := Z) κ
    (Cardinal.aleph0_lt_aleph_one.trans big) large width _ _ m msmall _ _ total F small
  · rw [cofZ]
    simpa [I] using cofCut
  · rw [cofZ]
    exact Cardinal.aleph0_lt_aleph_one.trans alephCut
  · intro i
    rw [(mreg i).cof_ord]
    exact alephCut.trans (mlower i)
  · intro i
    rw [cardZ, (mreg i).cof_ord]
    exact mlower i

/-- For every κ above aleph one, every countable set mapping on a well-order
of cardinality at least κ has a free subset of cardinality at least κ. -/
theorem hajnal_free_set_countable {V : Type} [LinearOrder V] [WellFoundedLT V]
    (κ : Cardinal.{0}) (big : ℵ₁ < κ) (large : κ ≤ #V)
    (F : V → Set V) (small : ∀ x, (F x).Countable) :
    ∃ A : Set V, κ ≤ #A ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ F x := by
  rcases Cardinal.isRegular_or_isSingular (Cardinal.aleph0_lt_aleph_one.trans big).le with reg | sing
  · exact free_set_of_countable_map κ large (by rw [reg.cof_ord]; exact big) F small
  · exact singular_free_set_of_countable_map κ sing big large F small

end OrdinalRay

#print axioms OrdinalRay.singular_free_set_of_countable_map
#print axioms OrdinalRay.hajnal_free_set_countable
