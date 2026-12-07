import RelativeCoordinateRank

namespace Erdos132.RelativeFieldGrowth
open IntermediateField ArbitraryFieldSpokes ArbitraryFieldRows Polynomial
open scoped ComplexConjugate Classical

noncomputable def raw (K : IntermediateField ℚ ℂ) (p : ℂ) : IntermediateField ℚ ℂ :=
  K ⊔ IntermediateField.adjoin ℚ ({p,conj p}:Set ℂ)

noncomputable def grow (K : IntermediateField ℚ ℂ) (p : ℂ) : IntermediateField ℚ ℂ :=
  (algebraicClosure (raw K p) ℂ).restrictScalars ℚ

theorem raw_in_grow (K : IntermediateField ℚ ℂ) (p : ℂ) : raw K p ≤ grow K p := by
  intro z hz
  exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (A:=ℂ) (⟨z,hz⟩ : raw K p))

theorem grows (K : IntermediateField ℚ ℂ) (p : ℂ) :
    K ≤ grow K p ∧ p∈grow K p ∧ conj p∈grow K p := by
  have inclusion := raw_in_grow K p
  have rhs : IntermediateField.adjoin ℚ ({p,conj p}:Set ℂ) ≤ raw K p := le_sup_right
  refine ⟨le_trans le_sup_left inclusion,?_,?_⟩
  · exact inclusion (rhs (IntermediateField.subset_adjoin ℚ _ (by simp)))
  · exact inclusion (rhs (IntermediateField.subset_adjoin ℚ _ (by simp)))

theorem closed (K : IntermediateField ℚ ℂ) (p : ℂ) : IsAlgClosed (grow K p) := by
  change IsAlgClosed (algebraicClosure (raw K p) ℂ)
  exact (IsAlgClosed.algebraicClosure_eq_bot_iff _ ℂ).mp
    (algebraicClosure.algebraicClosure_eq_bot (raw K p) ℂ)

theorem mem_closed {L : IntermediateField ℚ ℂ} (c : IsAlgClosed L) {z : ℂ}
    (alg : IsAlgebraic L z) : z ∈ L := by
  have hz := mem_algebraicClosure_iff.mpr alg
  rw [(IsAlgClosed.algebraicClosure_eq_bot_iff L ℂ).mpr c] at hz
  obtain ⟨x,hx⟩ := IntermediateField.mem_bot.mp hz
  exact hx ▸ x.property

theorem algebraic_envelope_le (G L : IntermediateField ℚ ℂ) (c : IsAlgClosed L)
    (inc : G ≤ L) : (algebraicClosure G ℂ).restrictScalars ℚ ≤ L := by
  intro z hz
  have old : IsAlgebraic G z := mem_algebraicClosure_iff.mp hz
  exact mem_closed c (IsAlgebraic.tower_top_of_subalgebra_le
    (A:=G.toSubalgebra) (B:=L.toSubalgebra) inc old)

theorem minimal (K L : IntermediateField ℚ ℂ) (p : ℂ) (c : IsAlgClosed L)
    (inc : K ≤ L) (pi : p∈L) (ci : conj p∈L) : grow K p ≤ L := by
  have rawIncl : raw K p ≤ L := by
    apply sup_le inc
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with eq|eq
    · exact eq.symm ▸ pi
    · exact (Set.mem_singleton_iff.mp eq).symm ▸ ci
  exact algebraic_envelope_le (raw K p) L c rawIncl

noncomputable def conjugation : ℂ →ₐ[ℚ] ℂ :=
  { starRingEnd ℂ with commutes' := (starRingEnd ℂ).map_rat_algebraMap }

noncomputable def conjugated (L : IntermediateField ℚ ℂ) := L.comap conjugation

noncomputable def conjEquiv (L : IntermediateField ℚ ℂ) : L ≃+* conjugated L where
  toFun z := ⟨conj (z:ℂ),by
    change conj (conj (z:ℂ))∈L
    simpa using z.property⟩
  invFun z := ⟨conj (z:ℂ),z.property⟩
  left_inv z := by ext; simp
  right_inv z := by ext; simp
  map_mul' x y := by apply Subtype.ext; exact map_mul (starRingEnd ℂ) _ _
  map_add' x y := by apply Subtype.ext; exact map_add (starRingEnd ℂ) _ _

/-- The algebraic closure of the field obtained by adjoining a site
and its conjugate to a stable base is again conjugation-stable. -/
theorem stable (K : IntermediateField ℚ ℂ) (p : ℂ) (st : ∀x∈K,conj x∈K) :
    ∀ z ∈ grow K p, conj z ∈ grow K p := by
  let L := grow K p
  letI : IsAlgClosed L := closed K p
  have conjugateClosed : IsAlgClosed (conjugated L) := IsAlgClosed.of_ringEquiv _ (conjEquiv L)
  obtain ⟨inc,pm,cm⟩ := grows K p
  have base : K ≤ conjugated L := fun x hx => inc (st x hx)
  have pc : p∈conjugated L := cm
  have cc : conj p∈conjugated L := by
    change conj (conj p) ∈ grow K p
    simpa using pm
  exact minimal K (conjugated L) p conjugateClosed base pc cc

theorem quadratic_algebraic {K : IntermediateField ℚ ℂ} {p : ℂ}
    (q : QuadraticOver K p) : IsAlgebraic K p := by
  obtain ⟨a,b,eq⟩ := q
  let f : K[X] := X^2 + C a * X + C b
  refine ⟨f,?_,?_⟩
  · intro zero
    have coefficient := congrArg (fun g : K[X] => g.coeff 2) zero
    simp [f,Polynomial.coeff_X_pow,Polynomial.coeff_C_mul] at coefficient
  · simpa [f] using eq

theorem outside_quadratics {K : IntermediateField ℚ ℂ} (c : IsAlgClosed K)
    {p : ℂ} (out : p ∉ K) : OutsideQuadratics K p :=
  fun q => out (mem_closed c (quadratic_algebraic q))

end Erdos132.RelativeFieldGrowth
#print axioms Erdos132.RelativeFieldGrowth.grows
#print axioms Erdos132.RelativeFieldGrowth.closed
#print axioms Erdos132.RelativeFieldGrowth.minimal
#print axioms Erdos132.RelativeFieldGrowth.stable
#print axioms Erdos132.RelativeFieldGrowth.quadratic_algebraic
#print axioms Erdos132.RelativeFieldGrowth.outside_quadratics
