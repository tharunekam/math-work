import RamseyModuleReplacement
import RamseyNativeThreshold

namespace Erdos77Modules

open Erdos77Bounds Erdos77Pivot

private theorem second_le_two_ramsey (b : ℕ) : b+1≤SimpleGraph.classicalRamsey 2 (b+1) :=by
  classical
  let G:SimpleGraph (Fin b):=⊥
  have red : G.CliqueFree 2:=SimpleGraph.cliqueFree_bot le_rfl
  have blue : Gᶜ.CliqueFree (b+1):=Gᶜ.cliqueFree_of_card_lt (by simp)
  by_contra! small
  have cut : SimpleGraph.classicalRamsey 2 (b+1)≤(Finset.univ : Finset (Fin b)).card:=by
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  rcases clique_or_compl_of_classicalRamsey_le_card G 2 (b+1) Finset.univ cut with
    ⟨S,_,hit⟩|⟨S,_,hit⟩
  · exact red S hit
  · exact blue S hit

/-- The constructive pivot-splice lower bound exceeds the red-times-blue cograph
budget whenever both capacities reach two. -/
theorem linear_excess {r b : ℕ} (rp : 0<r) (bp : 2≤b) :
    r*b+r≤SimpleGraph.classicalRamsey (r+1) (b+1) :=by
  have base:=Nat.mul_le_mul_left r (second_le_two_ramsey b)
  have amp:=classicalRamsey_positive_dilation 1 b r (by decide) bp rp
  simpa only [Nat.mul_add,Nat.mul_one] using base.trans (by simpa only [Nat.mul_one] using amp)

/-- Every mixed module of a Ramsey-critical graph exceeds the product of
its own two clique numbers. This rules out every mixed cograph module. -/
theorem mixed_module_exceeds_product {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (touch : V→Prop) {k l : ℕ}
    (critical : SimpleGraph.classicalRamsey k l≤Fintype.card V+Fintype.card W+1)
    (red : (attach G H touch).CliqueFree k) (blue : (attach G H touch)ᶜ.CliqueFree l)
    (mixedR : 2≤H.cliqueNum) (mixedB : 2≤Hᶜ.cliqueNum) :
    H.cliqueNum*Hᶜ.cliqueNum+H.cliqueNum-1≤Fintype.card W :=by
  have eqn:=module_is_critical G H touch critical red blue
  have lo:=linear_excess (Nat.lt_of_lt_of_le (by decide : 0<2) mixedR) mixedB
  rw [eqn] at lo
  omega

theorem product_bounded_module_pure {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (touch : V→Prop) {k l : ℕ}
    (critical : SimpleGraph.classicalRamsey k l≤Fintype.card V+Fintype.card W+1)
    (red : (attach G H touch).CliqueFree k) (blue : (attach G H touch)ᶜ.CliqueFree l)
    (product : Fintype.card W≤H.cliqueNum*Hᶜ.cliqueNum) :
    H.cliqueNum≤1 ∨ Hᶜ.cliqueNum≤1 :=by
  by_contra! mixed
  have bound:=mixed_module_exceeds_product G H touch critical red blue mixed.1 mixed.2
  omega

end Erdos77Modules

#print axioms Erdos77Modules.linear_excess
#print axioms Erdos77Modules.mixed_module_exceeds_product
#print axioms Erdos77Modules.product_bounded_module_pure
