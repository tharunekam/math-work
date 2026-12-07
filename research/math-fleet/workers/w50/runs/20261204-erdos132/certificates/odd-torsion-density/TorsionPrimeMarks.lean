import TorsionCanonicalDensity
import Mathlib.Combinatorics.Additive.CauchyDavenport

namespace Erdos132.TorsionPrimeMarks

open OddGridAxis OddGridSpectrum OddOrbitPure PhysicalOddSpokes OddPlaneTransport
open OMA.S_erdos_132 (rareDistances)
open scoped Classical Pointwise BigOperators

/-- A finite cyclic angular parameter with explicit quotient law. -/
theorem chart {p : ℕ} [NeZero p] {ζ : ℂ} (hz : IsPrimitiveRoot ζ p) :
    ∃f : ZMod p→ℂ,Function.Injective f ∧ (∀a b,f (a-b)=f a/f b) ∧
      Finset.univ.image f=grid p := by
  classical
  let u := (hz.isUnit (NeZero.ne p)).unit
  have hu : IsPrimitiveRoot u p := IsPrimitiveRoot.isUnit_unit (NeZero.ne p) hz
  let E := hu.zmodEquivZPowers
  let val (x : Additive (Subgroup.zpowers u)) : ℂ := ((Additive.toMul x).val : ℂ)
  let f := fun a => val (E a)
  have inj : Function.Injective f := by
    intro a b h
    apply E.injective
    apply Additive.toMul.injective
    exact Subtype.ext (Units.ext h)
  have sub (a b : ZMod p) : f (a-b)=f a/f b := by
    change val (E (a-b))=_
    rw [map_sub]
    change (((Additive.toMul (E a)).val / (Additive.toMul (E b)).val : ℂˣ) : ℂ)=_
    simp [f,val]
  have atNat (i : ℕ) : f (i:ZMod p)=ζ^i := by
    change val (hu.zmodEquivZPowers (i:ZMod p))=_
    rw [hu.zmodEquivZPowers_apply_natCast]
    simp [val,u]
  have inside : Finset.univ.image f⊆grid p := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    apply (mem_grid (Nat.pos_of_ne_zero (NeZero.ne p))).mpr
    rw [←ZMod.natCast_zmod_val a,atNat,pow_right_comm,hz.pow_eq_one,one_pow]
  refine ⟨f,inj,sub,Finset.eq_of_subset_of_card_le inside ?_⟩
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,ZMod.card]
  exact hz.card_nthRootsFinset.le

theorem realized {p : ℕ} (hp : p.Prime) (f : ZMod p→ℂ) (inj : Function.Injective f)
    (quotient : ∀a b,f (a-b)=f a/f b) (unit : ∀a,‖f a‖=1) (U : Finset (ZMod p))
    (full : U.Nonempty) : min p (2*U.card-1)≤2*(palette (U.image f)).card+1 := by
  classical
  let V := ((U-U).erase 0).image f
  have source := ZMod.cauchy_davenport hp full (show (-U).Nonempty by simpa using full)
  have many : min p (2*U.card-1)≤(U-U).card := by
    simpa [sub_eq_add_neg,two_mul] using source
  obtain ⟨a,ha⟩ := full
  have zero : (0:ZMod p)∈U-U := Finset.mem_sub.mpr ⟨a,ha,a,ha,sub_self _⟩
  have restored : V.card+1=(U-U).card := by
    dsimp [V]
    rw [Finset.card_image_of_injective _ inj,Finset.card_erase_add_one zero]
  have circles : ∀v∈V,‖v‖=1 := by
    intro v hv
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
    exact unit k
  have support : Set.MapsTo (sqd 1) (↑V : Set ℂ) (↑(palette (U.image f)) : Set ℂ) := by
    intro v hv
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨nz,hit⟩ := Finset.mem_erase.mp hk
    obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_sub.mp hit
    have ne : f i≠f j := fun e => nz (sub_eq_zero.mpr (inj e))
    refine Finset.mem_image.mpr ⟨(f i,f j),Finset.mem_offDiag.mpr
      ⟨Finset.mem_image_of_mem _ hi,Finset.mem_image_of_mem _ hj,ne⟩,?_⟩
    have formula := old_squared (unit i) (unit j)
    have flip := symmetric (1:ℂ) (f (i-j))
    have second := old_squared (unit (i-j)) (by norm_num : ‖(1:ℂ)‖=1)
    rw [div_one,quotient] at second
    exact formula.trans (second.symm.trans flip.symm)
  have lim : V.card≤2*(palette (U.image f)).card := calc
    _ = ∑d∈palette (U.image f),(V.filter (fun v => sqd 1 v=d)).card :=
      Finset.card_eq_sum_card_fiberwise support
    _ ≤ ∑_d∈palette (U.image f),(2:ℕ) := Finset.sum_le_sum
      (fun d _ => UnitShellRarity.two_neighbors V circles (by norm_num : (1:ℂ)≠0) d)
    _ = _ := by simp [Nat.mul_comm]
  omega

theorem labels {p : ℕ} [NeZero p] (hp : p.Prime) {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    {B : Finset ℂ} (sub : B⊆grid p) (full : B.Nonempty) :
    min p (2*B.card-1)≤2*(palette B).card+1 := by
  classical
  obtain ⟨f,inj,quotient,all⟩ := chart hz
  let U := Finset.univ.filter (fun a => f a∈B)
  have exactSet : U.image f=B := by
    ext x
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp ha).2
    · intro h
      have inRange := sub h
      rw [←all] at inRange
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp inRange
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  have pop : U.card=B.card := by rw [←exactSet,Finset.card_image_of_injective _ inj]
  have non : U.Nonempty := Finset.card_pos.mp (by rw [pop];exact Finset.card_pos.mpr full)
  have unit (a : ZMod p) : ‖f a‖=1 := by
    have inGrid : f a∈grid p := by rw [←all];exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact unit_of_root (NeZero.ne p) ((mem_grid (Nat.pos_of_ne_zero (NeZero.ne p))).mp inGrid)
  simpa only [pop,exactSet] using realized hp f inj quotient unit U non

theorem hundred_one {p : ℕ} [NeZero p] (hp : p.Prime) {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (odd : Odd p) (cop : Nat.Coprime 2 p) (size : 201≤p) {A B : Finset ℂ} (sub : B⊆grid p)
    (inA : B⊆A) (marks : B.card=101) (bound : A.card≤503) :
    2≤(rareDistances (model A)).card := by
  have enough := labels hp hz sub (Finset.card_pos.mp (by omega))
  apply TorsionCanonicalDensity.rich_hundred_one hz odd cop (by omega) sub inA marks _ bound
  omega

theorem thousand_nine {p : ℕ} [NeZero p] (hp : p.Prime) {ζ : ℂ} (hz : IsPrimitiveRoot ζ p)
    (odd : Odd p) (cop : Nat.Coprime 2 p) (size : 2017≤p) {A B : Finset ℂ} (sub : B⊆grid p)
    (inA : B⊆A) (marks : B.card=1009) (bound : A.card≤16127) :
    2≤(rareDistances (model A)).card := by
  have enough := labels hp hz sub (Finset.card_pos.mp (by omega))
  apply TorsionCanonicalDensity.rich_thousand_nine hz odd cop (by omega) sub inA marks _ bound
  omega

#print axioms chart
#print axioms realized
#print axioms labels
#print axioms hundred_one
#print axioms thousand_nine

end Erdos132.TorsionPrimeMarks