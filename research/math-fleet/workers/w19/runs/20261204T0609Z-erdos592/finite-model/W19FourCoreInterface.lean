/-
The exact universe-polymorphic four-summand negative Ramsey conclusion
conditional on an edge in every full W4 subset. No injectivity of f.
-/
import W19FirstRunGraph
import W19FourLevelExtraction
import W19OrdinalCoreNarrow
import W19TwoPart2
import Mathlib.Order.ULift
namespace W19FourCoreInterface
open Ordinal W19FirstRunGraph W19FourLevelExtraction
universe u

def pull {V : Type u} (f : V → Vertex) : SimpleGraph V where
  Adj x y := Adj (f x) (f y)
  symm := ⟨fun _ _ h => W19FirstRunGraph.symm h⟩
  loopless := ⟨fun x => W19FirstRunGraph.irrefl (f x)⟩

theorem pullFree {V : Type u} (f : V → Vertex) : (pull f).CliqueFree 3 := by
  classical
  intro T ht
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := SimpleGraph.is3Clique_iff.mp ht
  exact triangleFree hab hbc (W19FirstRunGraph.symm hac)

private theorem liftAlpha (j : ℕ) :
    Ordinal.lift.{u} (α j) = (ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ j) := by
  induction j with
  | zero => simp [α]
  | succ j ih => rw [alpha_succ,Erdos591Proof.liftOmegaPower (alpha_big j),ih,pow_succ,Ordinal.opow_mul]

/-- No ordered or injective map is assumed: any word colouring which puts
a graph edge inside every full-type subset suffices, in every universe. -/
theorem negative_of_hits (f : W4 → Vertex)
    (hits : ∀ S : Set W4, typeLT S = α 4 → ∃ x ∈ S, ∃ y ∈ S, Adj (f x) (f y)) :
    ¬ OrdinalCardinalRamsey ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ (4 : ℕ)))
      ((ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ (4 : ℕ))) 3 := by
  intro ramsey
  let U := ULift.{u} W4
  have liftType : Ordinal.lift.{u} (α 4) = (ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ (4 : ℕ)) := liftAlpha 4
  have ty : typeLT U = (ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ (4 : ℕ)) := by
    rw [show typeLT U = Ordinal.lift.{u} (typeLT W4) from rfl,typeW4,liftType]
  let g : U → Vertex := fun x => f x.down
  obtain ⟨S,ind,full⟩ := (W19OrdinalCoreNarrow.ordinalCardinalRamsey_nat_iff_on _ _ 3 ty).mp ramsey (pull g) (pullFree g)
  let T : Set W4 := fun x => ULift.up x ∈ S
  let iso : ULift.{u} T ≃o S :=
    { toFun := fun t => ⟨ULift.up t.down.1,t.down.2⟩
      invFun := fun x => ULift.up ⟨x.1.down,x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have ht : typeLT T = α 4 :=
    Ordinal.lift_inj.mp ((show Ordinal.lift.{u} (typeLT T) = typeLT S from iso.ordinalType_congr).trans
      (full.trans liftType.symm))
  obtain ⟨x,hx,y,hy,edge⟩ := hits T ht
  have neq : (ULift.up x : U) ≠ ULift.up y := by
    intro e
    have hxy : x=y := congrArg ULift.down e
    subst y
    exact W19FirstRunGraph.irrefl (f x) edge
  exact ind hx hy neq edge

end W19FourCoreInterface
