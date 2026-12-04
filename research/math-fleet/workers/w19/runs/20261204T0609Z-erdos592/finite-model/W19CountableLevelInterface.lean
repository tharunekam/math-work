/- SPDX-License-Identifier: Apache-2.0
Generic word-carrier pullback in every universe, with no injectivity
assumption and no restriction on the height in the source universe.
-/
import W19FourCoreInterface
namespace W19CountableLevelInterface
open Ordinal W19FirstRunGraph W19FourCoreInterface
universe u v

/-- Lifting commutes with the ordinal omega-exponential, at arbitrary
ordinal exponent. Every proper initial segment below a lift is lifted;
the finite-coefficient description of ordinals below an omega-power
handles both successor and limit steps in one induction. -/
theorem lift_omega_opow (b : Ordinal.{v}) :
    lift.{u} ((ω : Ordinal.{v}) ^ b) = (ω : Ordinal.{max u v}) ^ lift.{u} b := by
  induction b using WellFoundedLT.induction with | ind b ih
  by_cases zero : b=0
  · simp [zero]
  have nz : lift.{u} b ≠ 0 := fun e => zero (lift_inj.mp (e.trans lift_zero.symm))
  apply le_antisymm
  · by_contra! bad
    obtain ⟨x,hx,eq⟩ := lt_lift_iff.mp bad
    obtain ⟨d,hd,n,hn⟩ := (lt_omega0_opow zero).mp hx
    have lifted := lift_lt.{u,v}.mpr hn
    rw [lift_mul,lift_natCast,ih d hd,eq] at lifted
    exact (not_lt_of_ge (opow_mul_lt_opow (natCast_lt_omega0 n) (lift_lt.{u,v}.mpr hd)).le) lifted
  · by_contra! bad
    obtain ⟨e,he,n,h⟩ := (lt_omega0_opow nz).mp bad
    obtain ⟨d,hd,rfl⟩ := lt_lift_iff.mp he
    rw [← ih d hd,← lift_natCast.{u,v} n,←lift_mul,lift_lt] at h
    exact (not_lt_of_ge (opow_mul_lt_opow (natCast_lt_omega0 n) hd).le) h

/-- The source carrier and extraction are in Type 0. Both target ordinals
are at the arbitrary requested level u; f need not preserve order or
separate vertices. -/
theorem negative_of_hits {V : Type} [LinearOrder V] [WellFoundedLT V] (γ : Ordinal.{0})
    (hV : typeLT V = (ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) ^ γ)) (f : V → Vertex)
    (hits : ∀ S : Set V, typeLT S = typeLT V → ∃ x ∈ S, ∃ y ∈ S, Adj (f x) (f y)) :
    ¬ OrdinalCardinalRamsey ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ lift.{u} γ))
      ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ lift.{u} γ)) 3 := by
  intro ramsey
  let U := ULift.{u} V
  have liftType : lift.{u} (typeLT V) = (ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ lift.{u} γ) := by
    rw [hV,lift_omega_opow,lift_omega_opow]
  have ty : typeLT U = (ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ lift.{u} γ) := liftType
  let g : U → Vertex := fun x => f x.down
  obtain ⟨S,ind,full⟩ := (W19OrdinalCoreNarrow.ordinalCardinalRamsey_nat_iff_on _ _ 3 ty).mp ramsey (pull g) (pullFree g)
  let T : Set V := fun x => ULift.up x ∈ S
  let iso : ULift.{u} T ≃o S :=
    { toFun := fun t => ⟨ULift.up t.down.1,t.down.2⟩
      invFun := fun x => ULift.up ⟨x.1.down,x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have ht : typeLT T = typeLT V :=
    lift_inj.mp ((show lift.{u} (typeLT T) = typeLT S from iso.ordinalType_congr).trans (full.trans liftType.symm))
  obtain ⟨x,hx,y,hy,edge⟩ := hits T ht
  have neq : (ULift.up x : U) ≠ ULift.up y := by
    intro e
    have hxy : x=y := congrArg ULift.down e
    subst y
    exact W19FirstRunGraph.irrefl (f x) edge
  exact ind hx hy neq edge
end W19CountableLevelInterface
