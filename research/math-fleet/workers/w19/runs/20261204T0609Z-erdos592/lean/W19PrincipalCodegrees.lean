/- SPDX-License-Identifier: Apache-2.0
Uniformly bounded ordinal codegrees force an independent copy for every
countable order omega^(omega^gamma), gamma nonzero. The one-summand,
two-summand and open three-summand families are all included.
-/
import W19GeneralDegreeCenters
namespace W19PrincipalCodegrees
open Ordinal Set W19NeighborhoodPruning
noncomputable section

theorem independent {V : Type} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
    {γ θ : Ordinal.{0}} (nonzero : γ≠0) (hV : typeLT V=ω^(ω^γ)) (small : θ<typeLT V)
    (G : SimpleGraph V) (bound : ∀ v w : V,v≠w → typeLT (G.commonNeighbors v w)≤θ) :
    ∃ I : Set V,G.IsIndepSet I ∧ typeLT I=typeLT V := by
  classical
  by_contra! no
  have lim : Order.IsSuccLimit ((ω : Ordinal.{0})^γ) := isSuccLimit_opow_left isSuccLimit_omega0 nonzero
  have wide : ω<typeLT V := by
    rw [hV]
    simpa only [opow_one] using
      ((isNormal_opow one_lt_omega0).strictMono (one_lt_opow.mpr ⟨one_lt_omega0,nonzero⟩))
  obtain ⟨κ,hκ,big⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero lim).mp
    ((max_lt small wide).trans_eq hV)
  let X := ((ω : Ordinal.{0})^κ).ToType
  have hX : typeLT X=ω^κ := type_toType _
  let : NoMaxOrder V := isSuccPrelimit_type_lt_iff.mp (hV ▸
    (isSuccLimit_opow_left isSuccLimit_omega0 (opow_ne_zero _ omega0_ne_zero)).isSuccPrelimit)
  obtain ⟨z,surj⟩ := exists_surjective_nat V
  let A (n : ℕ) := Set.Iic (z n)
  let need (n : ℕ) := (ω : Ordinal.{0})^κ * typeLT (A n)
  have fits (n : ℕ) : need n<typeLT V := by
    apply (lt_of_lt_of_eq _ hV.symm)
    exact isPrincipal_mul_omega0_opow_opow γ ((isNormal_opow one_lt_omega0).strictMono hκ)
      ((bounded_prefix_small _).trans_eq hV)
  obtain ⟨c,hc,large⟩ := W19GeneralDegreeCenters.centers nonzero hV G no need fits
  have thin : typeLT (range c)=ω := (hc.orderIso c).ordinalType_congr.symm.trans type_nat_lt
  have place (n : ℕ) : ∃ e : (A n) ×ₗ X → V, StrictMono e ∧ ∀ q,G.Adj (c n) (e q) := by
    let P := (A n) ×ₗ X
    let a : ((·<·) : P → P → Prop) ≃r Prod.Lex ((·<·) : A n → _ → Prop) ((·<·) : X → _ → Prop) :=
      ⟨ofLex,Iff.rfl⟩
    have order : typeLT P=need n := by rw [a.ordinalType_congr,type_prod_lex,hX]
    obtain ⟨e⟩ := type_le_iff'.mp (order.le.trans (large n))
    exact ⟨fun q => (e q).val,fun _ _ h => e.map_rel_iff.mpr h,fun q => (e q).property⟩
  choose e mono adj using place
  let J := Σ n : ℕ,A n
  have : Nonempty J := ⟨⟨0,⟨z 0,le_rfl⟩⟩⟩
  let p (j : J) (x : X) := e j.1 (toLex (j.2,x))
  have inc (j : J) : StrictMono (p j) := fun _ _ h =>
    mono _ (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,h⟩))
  have trim (j : J) : ∃ s : X → X,StrictMono s ∧ ∀ x,p j (s x)∉range c := by
    obtain ⟨s,hs,out⟩ := W19UniformRanks.avoidFinite (p j) (inc j) hX (fun _ : Unit => range c)
      (fun _ => thin.trans_lt ((le_max_right _ _).trans_lt big)) Finset.univ
    exact ⟨s,hs,fun x => out x () (Finset.mem_univ _)⟩
  choose s hs off using trim
  let point (j : J) (x : X) := p j (s j x)
  obtain ⟨f,hf⟩ := W19TransversalGrid.select hX G point (fun j => (inc j).comp (hs j))
    (fun j => c j.1) (fun _ _ => adj _ _) (by
      intro i j x
      apply (bound _ _ ?_).trans_lt ((le_max_left _ _).trans_lt big)
      exact fun eq => off j x ⟨i.1,eq⟩)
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
end
end W19PrincipalCodegrees
