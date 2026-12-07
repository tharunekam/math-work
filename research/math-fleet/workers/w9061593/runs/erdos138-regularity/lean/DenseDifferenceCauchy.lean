import DenseQuadExtension
import Mathlib.Combinatorics.Additive.CauchyDavenport

namespace E138Regularity.Higher
open Finset
open scoped Pointwise

/-- A cut with too many vertices cannot avoid all differences from D. -/
theorem dense_difference_crosses_cut {p:ℕ} [Fact p.Prime] (D U W:Finset (ZMod p))
    (hu:U.Nonempty) (hw:W.Nonempty)
    (hd:D.Nonempty) (size:p+1<D.card+U.card+W.card) :
    ∃ u∈U, ∃ w∈W, w-u∈D := by
  classical
  by_contra! none
  have hn : (-U).Nonempty := by
    obtain ⟨x,hx⟩ := hu
    exact ⟨-x,by simpa using hx⟩
  have cd := ZMod.cauchy_davenport (Fact.out : p.Prime) hw hn
  simp only [Finset.card_neg] at cd
  have disj : Disjoint (W+(-U)) D := by
    rw [Finset.disjoint_left]
    intro x hx hxD
    obtain ⟨w,hw,z,hz,rfl⟩ := Finset.mem_add.mp hx
    have hu' : -z∈U := by simpa using hz
    apply none (-z) hu' w hw
    simpa using hxD
  have cap := Finset.card_le_univ ((W+(-U))∪D)
  rw [Finset.card_union_of_disjoint disj, ZMod.card] at cap
  have pos := Finset.card_pos.mpr hd
  omega

/-- All origins in a sufficiently large shared domain give the same output
difference, even when there is no single intermediate origin for a particular
pair. Cauchy-Davenport rules out a cut between any two distinct values. -/
theorem constant_on_large_origin_set {p:ℕ} [Fact p.Prime]
    {H:Type*} [AddCommGroup H] (D V:Finset (ZMod p)) (g:ZMod p→H) (h:ZMod p)
    (add : ∀ x∈D, ∀ y∈D, x+y∈D → g (x+y)=g x+g y)
    (both : ∀ x∈V, x∈D ∧ x+h∈D)
    (size : p+1<D.card+V.card) (x y:ZMod p) (hx:x∈V) (hy:y∈V) :
    g (y+h)-g y=g (x+h)-g x := by
  classical
  let val (a:ZMod p) := g (a+h)-g a
  let U := V.filter (fun a => val a=val x)
  let W := V\U
  have xU : x∈U := Finset.mem_filter.mpr ⟨hx,rfl⟩
  by_contra ne
  have yW : y∈W := Finset.mem_sdiff.mpr ⟨hy,fun yU => ne (Finset.mem_filter.mp yU).2⟩
  have sub : U⊆V := Finset.filter_subset _ _
  have partition : W.card+U.card=V.card := Finset.card_sdiff_add_card_eq_card sub
  have dnon : D.Nonempty := ⟨x,(both x hx).1⟩
  obtain ⟨u,hu,w,hw,delta⟩ := dense_difference_crosses_cut D U W
    ⟨x,xU⟩ ⟨y,yW⟩ dnon (by omega)
  have uV : u∈V := sub hu
  have wV : w∈V := (Finset.mem_sdiff.mp hw).1
  have e₀ : u+(w-u)=w := by abel
  have e₁ : (u+h)+(w-u)=w+h := by abel
  have A := add u (both u uV).1 (w-u) delta (by rw [e₀]; exact (both w wV).1)
  have B := add (u+h) (both u uV).2 (w-u) delta (by rw [e₁]; exact (both w wV).2)
  rw [e₀] at A
  rw [e₁] at B
  have eq : val w=val u := by dsimp [val]; rw [A,B]; abel
  exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr
    ⟨wV,eq.trans (Finset.mem_filter.mp hu).2⟩)

end E138Regularity.Higher
