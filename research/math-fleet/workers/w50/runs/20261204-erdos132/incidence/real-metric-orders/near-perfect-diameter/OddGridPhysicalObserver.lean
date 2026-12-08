import OddFootprintObserverUnique
import ThreeUnmatchedConcyclicComplete

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane)
open Erdos132.RegularRingCoordinates (chart polygon site rootValue root_norm)

/-- Physical similarity form of the odd-order uniqueness theorem. An
observer using exactly half as many permitted ordinary lengths as retained
sites is uniquely determined, even when the retained set has several holes. -/
theorem odd_grid_observer_unique {n : ℕ} [NeZero n] (odd : Odd n) (c b : ℂ) (hb : b≠0)
    (T : Finset Plane) (grid : T⊆polygon n c b hb) (coprime : Nat.Coprime n T.card)
    (L : Finset ℝ) (broad : 1<L.card) (size : T.card=2*L.card) (positive : ∀d∈L,0<d)
    (x y : Plane) (xo : x≠chart c) (yo : y≠chart c)
    (left : ∀p∈T,dist p x∈L) (right : ∀p∈T,dist p y∈L) : x=y := by
  classical
  let f : Plane ↪ ℂ :=
    ⟨fun p=>(chart.symm p-c)/b,by
      intro p q h
      apply chart.symm.injective
      have e : chart.symm p-c=chart.symm q-c := (div_left_inj' hb).mp h
      linear_combination e⟩
  have atSite (i : rootsOfUnity n ℂ) : f (site n c b hb i)=rootValue i := by
    change (chart.symm (chart (c+b*rootValue i))-c)/b=rootValue i
    rw [chart.symm_apply_apply,add_sub_cancel_left]
    field_simp [hb]
  have origin : f (chart c)=0 := by
    change (chart.symm (chart c)-c)/b=0
    rw [chart.symm_apply_apply,sub_self,zero_div]
  have scale (p q : Plane) : dist (f p) (f q)=dist p q/‖b‖ := by
    change dist ((chart.symm p-c)/b) ((chart.symm q-c)/b)=_
    rw [dist_eq_norm,←sub_div,sub_sub_sub_cancel_right,norm_div,←dist_eq_norm,chart.symm.dist_map]
  let U := T.map f
  let B := L.image (fun t : ℝ=>(t/‖b‖)^2)
  have bp : 0<‖b‖ := norm_pos_iff.mpr hb
  have cardB : B.card=L.card := by
    apply card_image_of_injOn
    intro s hs t ht eq
    have e := congrArg Real.sqrt eq
    rw [Real.sqrt_sq (div_nonneg (positive s hs).le bp.le),Real.sqrt_sq (div_nonneg (positive t ht).le bp.le)] at e
    exact (div_left_inj' bp.ne').mp e
  have cardU : U.card=T.card := card_map _
  have unit (z : ℂ) (hz : z∈U) : ‖z‖=1 ∧ z^n=1 := by
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hz
    obtain ⟨i,_,ip⟩ := mem_map.mp (grid hp)
    rw [←ip,atSite]
    exact ⟨root_norm i,by simpa only [rootValue,Units.val_pow_eq_pow_val,Units.val_one] using
      congrArg (fun u : ℂˣ=>(u:ℂ)) ((mem_rootsOfUnity n i.val).mp i.property)⟩
  have allowed (w : Plane) (ok : ∀p∈T,dist p w∈L) (z : ℂ) (hz : z∈U) : dist z (f w)^2∈B := by
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hz
    rw [scale]
    exact mem_image_of_mem _ (ok p hp)
  apply f.injective
  exact Erdos132.DiameterObserverReflection.unique_doubled_odd_observer n odd U B
    (by rw [cardU];exact coprime) (by omega) (by omega) (fun z h=>(unit z h).1) (fun z h=>(unit z h).2)
    (f x) (f y) (fun eq=>xo (f.injective (eq.trans origin.symm))) (fun eq=>yo (f.injective (eq.trans origin.symm)))
    (allowed x left) (allowed y right)

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.odd_grid_observer_unique
