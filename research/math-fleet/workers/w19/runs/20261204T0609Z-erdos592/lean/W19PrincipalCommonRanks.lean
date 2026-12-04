/- SPDX-License-Identifier: Apache-2.0 -/
import W19GuardTransversal

/-! All finite joint-neighborhood ranks are cofinal in every suborder
large enough to contain a given countable double omega power. The proof
uses increasing guard tuples and consecutive copies of a principal width
indexed by the initial segments of a surjective enumeration. -/
namespace W19PrincipalCommonRanks
open Ordinal Set W19NeighborhoodPruning W19FiniteGuardGrid W19PrincipalGuardCenters

theorem successor {V : Type} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
    {γ : Ordinal.{0}} (nonzero : γ ≠ 0) (hV : typeLT V = ω^(ω^γ))
    (k : ℕ) (previous : LawAt (typeLT V) k) : LawAt (typeLT V) (k+1) := by
  classical
  apply W19PrincipalGuardCenters.transfer
  intro g no θ small
  by_contra stop
  have bound (d : Fin (k+1) ↪ V) : typeLT (common g univ d) ≤ θ :=
    le_of_not_gt (fun high => stop ⟨d,fun _ => mem_univ _,high⟩)
  have lim : Order.IsSuccLimit ((ω : Ordinal.{0})^γ) :=
    isSuccLimit_opow_left isSuccLimit_omega0 nonzero
  have wide : ω < typeLT V := by
    rw [hV]
    simpa only [opow_one] using
      ((isNormal_opow one_lt_omega0).strictMono (one_lt_opow.mpr ⟨one_lt_omega0,nonzero⟩))
  obtain ⟨κ,hκ,big⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero lim).mp
    ((max_lt small wide).trans_eq hV)
  let X := ((ω : Ordinal.{0})^κ).ToType
  have hX : typeLT X = ω^κ := type_toType _
  let : NoMaxOrder V := isSuccPrelimit_type_lt_iff.mp (hV ▸
    (isSuccLimit_opow_left isSuccLimit_omega0 (opow_ne_zero _ omega0_ne_zero)).isSuccPrelimit)
  obtain ⟨z,surj⟩ := exists_surjective_nat V
  let A (n : ℕ) := Set.Iic (z n)
  let need (n : ℕ) := (ω : Ordinal.{0})^κ * typeLT (A n)
  have fits (n : ℕ) : need n < typeLT V := by
    apply lt_of_lt_of_eq _ hV.symm
    exact isPrincipal_mul_omega0_opow_opow γ ((isNormal_opow one_lt_omega0).strictMono hκ)
      ((bounded_prefix_small _).trans_eq hV)
  obtain ⟨c,asc,large⟩ := separated hV k previous g no need fits
  let C (t : Fin k) := range (fun n => c n t)
  have thin (t : Fin k) : typeLT (C t) = ω :=
    ((asc t).orderIso _).ordinalType_congr.symm.trans type_nat_lt
  have place (n : ℕ) : ∃ e : (A n) ×ₗ X → V, StrictMono e ∧ ∀ p t, g.Adj (c n t) (e p) := by
    let P := (A n) ×ₗ X
    let a : ((·<·) : P → P → Prop) ≃r
      Prod.Lex ((·<·) : A n → _ → Prop) ((·<·) : X → _ → Prop) := ⟨ofLex,Iff.rfl⟩
    have order : typeLT P = need n := by rw [a.ordinalType_congr,type_prod_lex,hX]
    obtain ⟨e⟩ := type_le_iff'.mp (order.le.trans (large n))
    exact ⟨fun p => (e p).val,fun _ _ h => e.map_rel_iff.mpr h,fun p => (e p).property.2⟩
  choose e mono linked using place
  let J := Σ n : ℕ, A n
  have : Nonempty J := ⟨⟨0,⟨z 0,le_rfl⟩⟩⟩
  let p (j : J) (x : X) := e j.1 (toLex (j.2,x))
  have inc (j : J) : StrictMono (p j) := fun _ _ h =>
    mono _ (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,h⟩))
  have trim (j : J) : ∃ s : X → X, StrictMono s ∧ ∀ x t, p j (s x) ∉ C t := by
    obtain ⟨s,hs,out⟩ := W19UniformRanks.avoidFinite (p j) (inc j) hX C
      (fun t => (thin t).trans_lt ((le_max_right _ _).trans_lt big)) Finset.univ
    exact ⟨s,hs,fun x t => out x t (Finset.mem_univ _)⟩
  choose s hs off using trim
  let point (j : J) (x : X) := p j (s j x)
  obtain ⟨f,hf⟩ := W19GuardTransversal.select k hX g (fun j : J => c j.1) point
    (fun j => (inc j).comp (hs j)) (fun j x => linked j.1 _)
    (fun i j x t eq => off j x t ⟨i.1,eq.symm⟩)
    (fun d => (bound d).trans_lt ((le_max_left _ _).trans_lt big))
  let I := range (fun j : J => point j (f j))
  apply no I _ (le_antisymm (type_set_le _) ?_)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact hf i j
  · by_contra! low
    obtain ⟨w,eq⟩ := typein_surj ((·<·) : V → _ → Prop) low
    obtain ⟨v,gt⟩ := exists_gt w
    obtain ⟨n,eqn⟩ := surj v
    let embed (x : Set.Iio v) : I :=
      let i : J := ⟨n,x.val,by simpa only [A,eqn,Set.mem_Iic] using x.property.le⟩
      ⟨point i (f i),i,rfl⟩
    have increasing : StrictMono embed := fun _ _ h => mono n (Prod.Lex.lt_iff.mpr (Or.inl h))
    have mass := monoBound embed increasing
    rw [Ordinal.type_Iio_lt,←eq] at mass
    exact (not_le_of_gt ((typein_lt_typein _).mpr gt)) mass

/-- The same countable source and exponent work for all finite arities,
all proper ordinal thresholds and every larger well-ordered host. -/
theorem all_arities {V : Type} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
    {γ : Ordinal.{0}} (nonzero : γ ≠ 0) (hV : typeLT V = ω^(ω^γ)) (k : ℕ) :
    LawAt (typeLT V) k := by
  induction k with
  | zero => exact W19PrincipalGuardCenters.zero _
  | succ k ih => exact successor nonzero hV k ih
end W19PrincipalCommonRanks
