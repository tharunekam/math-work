/- SPDX-License-Identifier: Apache-2.0 -/
import W61MeasureLimsup
import W19NeighborhoodPruning

/-!
The successor-row argument follows the structure of W19PrincipalPartition.vertexPartition,
adapted from the accepted Erdős 591 proof by @aliuyar1234. The measurable event
and the countable-limit argument below replace the two-color pigeonhole steps.
-/

namespace W61OrdinalProbability

open MeasureTheory Ordinal Cardinal Set

universe u v

variable {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
variable (ε : ENNReal)

/-- A measurable event of measure at least the uniform marginal lower bound
witnesses the prescribed ordinal rank in the successful indices. -/
def Law (a : Ordinal.{u}) : Prop :=
  ∀ {X : Type u} [LinearOrder X] [WellFoundedLT X], ∀ E : X → Set Ω,
    (∀ x, MeasurableSet (E x)) → (∀ x, ε ≤ μ (E x)) → ω ^ a ≤ typeLT X →
    ∃ C : Set Ω, MeasurableSet C ∧ ε ≤ μ C ∧
      ∀ t ∈ C, ω ^ a ≤ typeLT {x : X // t ∈ E x}

private theorem type_rows (a : Ordinal.{u}) :
    typeLT (ULift.{u} ℕ ×ₗ ((ω : Ordinal.{u}) ^ a).ToType) = ω ^ (a + 1) := by
  let J := ULift.{u} ℕ
  let A := ((ω : Ordinal.{u}) ^ a).ToType
  let eqv : ((· < ·) : (J ×ₗ A) → _ → Prop) ≃r
      Prod.Lex ((· < ·) : J → _ → Prop) ((· < ·) : A → _ → Prop) := ⟨ofLex,Iff.rfl⟩
  have hJ : typeLT J = (ω : Ordinal.{u}) := by
    change Ordinal.type (ULift.down ⁻¹'o ((· < ·) : ℕ → ℕ → Prop)) = _
    rw [Ordinal.type_ulift, Ordinal.type_nat_lt, Ordinal.lift_omega0]
  rw [eqv.ordinalType_congr, type_prod_lex, type_toType, hJ, opow_add_one]

omit [MeasurableSpace Ω] in
private theorem positive_successors {C : ℕ → Set Ω} {t : Ω}
    (hits : ∀ m : ℕ, ∃ n ≥ m, t ∈ C n) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ ∀ n, t ∈ C (idx n) := by
  choose next later yes using hits
  let idx : ℕ → ℕ := Nat.rec (next 0) (fun _ n => next (n+1))
  refine ⟨idx, strictMono_nat_of_lt_succ (fun n => later (idx n+1)),?_⟩
  intro n
  cases n with
  | zero => exact yes 0
  | succ n => exact yes (idx n+1)

theorem omega_power (a : Ordinal.{u}) : a.card ≤ ℵ₀ → Law μ ε a := by
  classical
  induction a using limitRecOn with
  | zero =>
    intro _ X _ _ E hm he size
    have nonempty : Nonempty X := by
      apply (type_ne_zero_iff_nonempty (r := LT.lt)).mp
      intro eq
      simp [eq] at size
    obtain ⟨x⟩ := nonempty
    refine ⟨E x,hm x,he x,?_⟩
    intro t ht
    rw [opow_zero,Order.one_le_iff_ne_zero,type_ne_zero_iff_nonempty]
    exact ⟨⟨x,ht⟩⟩
  | add_one a ih =>
    intro count X _ _ E hm he size
    let A := ((ω : Ordinal.{u}) ^ a).ToType
    let P := ULift.{u} ℕ ×ₗ A
    have hA : typeLT A = ω ^ a := type_toType _
    have hp : typeLT P = ω ^ (a+1) := type_rows a
    obtain ⟨e⟩ := type_le_iff'.mp (hp.le.trans size)
    let coord (n : ℕ) (x : A) : X := e (toLex (ULift.up n,x))
    have countA : a.card ≤ ℵ₀ := (Ordinal.card_le_card (show a ≤ a+1 from le_self_add)).trans count
    have row (n : ℕ) : ∃ C : Set Ω, MeasurableSet C ∧ ε ≤ μ C ∧
        ∀ t ∈ C, ω ^ a ≤ typeLT {x : A // t ∈ E (coord n x)} :=
      ih countA (fun x => E (coord n x)) (fun x => hm _) (fun x => he _) hA.ge
    choose C measurable lower good using row
    obtain ⟨B,hB,hμ,hit⟩ := W61MeasureLimsup.exists_event μ C measurable ε lower
    refine ⟨B,hB,hμ,?_⟩
    intro t ht
    obtain ⟨idx,asc,success⟩ := positive_successors (hit t ht)
    have embed (n : ℕ) :
        Nonempty (((· < ·) : A → A → Prop) ↪r
          ((· < ·) : {x : A // t ∈ E (coord (idx n) x)} → _ → Prop)) :=
      type_le_iff'.mp (hA.le.trans (good (idx n) t (success n)))
    let f (n : ℕ) := Classical.choice (embed n)
    let point (p : P) : {x : X // t ∈ E x} :=
      ⟨coord (idx (ofLex p).1.down) (f (ofLex p).1.down (ofLex p).2).val,
        (f (ofLex p).1.down (ofLex p).2).property⟩
    refine hp.ge.trans (W19NeighborhoodPruning.monoBound point ?_)
    intro x y hxy
    apply e.map_rel_iff.mpr
    rw [Prod.Lex.lt_iff] at hxy ⊢
    rcases hxy with before | ⟨eq,before⟩
    · exact Or.inl (asc before)
    · apply Or.inr
      have same : (ofLex x).1.down = (ofLex y).1.down := congrArg ULift.down eq
      refine ⟨congrArg (fun n => (ULift.up (idx n) : ULift.{u} ℕ)) same,?_⟩
      rw [same]
      exact (f _).map_rel_iff.mpr before
  | limit a lim ih =>
    intro count X _ _ E hm he size
    have : Countable a.ToType := Cardinal.mk_le_aleph0_iff.mp ((Cardinal.mk_toType a).le.trans count)
    have : Nonempty a.ToType := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
      (by rw [type_toType]; exact lim.ne_bot)
    obtain ⟨z,onto⟩ := exists_surjective_nat a.ToType
    let acc : ℕ → a.ToType := Nat.rec (z 0) (fun n old => max old (z (n+1)))
    have mono : Monotone acc := monotone_nat_of_le_succ (fun n => le_max_left _ _)
    have cover (n : ℕ) : z n ≤ acc n := by
      cases n with
      | zero => exact le_rfl
      | succ n => exact le_max_right _ _
    let d (n : ℕ) := typein ((· < ·) : a.ToType → _ → Prop) (acc n)
    have below (n : ℕ) : d n < a := (typein_lt_type _ _).trans_eq (type_toType a)
    have stage (n : ℕ) : ∃ C : Set Ω, MeasurableSet C ∧ ε ≤ μ C ∧
        ∀ t ∈ C, ω ^ (d n) ≤ typeLT {x : X // t ∈ E x} :=
      ih (d n) (below n) ((Ordinal.card_le_card (below n).le).trans count) E hm he
        (((isNormal_opow one_lt_omega0).monotone (below n).le).trans size)
    choose C measurable lower good using stage
    obtain ⟨B,hB,hμ,hit⟩ := W61MeasureLimsup.exists_event μ C measurable ε lower
    refine ⟨B,hB,hμ,?_⟩
    intro t ht
    apply ((isNormal_opow (a := (ω : Ordinal.{u})) one_lt_omega0).le_iff_forall_le lim).mpr
    intro b hb
    obtain ⟨w,hw⟩ := typein_surj ((· < ·) : a.ToType → _ → Prop) (hb.trans_eq (type_toType a).symm)
    obtain ⟨m,em⟩ := onto w
    obtain ⟨n,hn,success⟩ := hit t ht m
    have bound : w ≤ acc n := em ▸ ((cover m).trans (mono hn))
    have db : b ≤ d n := hw ▸ (typein_le_typein _).mpr (not_lt_of_ge bound)
    exact ((isNormal_opow one_lt_omega0).monotone db).trans (good n t success)

end W61OrdinalProbability
