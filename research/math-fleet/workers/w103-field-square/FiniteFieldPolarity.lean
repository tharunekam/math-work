import SquarePlatformUpper
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-! The affine polarity construction for the lower half of Parsons's classical
prime-power square formula. The earlier prime proof uses modular integers. Here
the coordinates range over any finite field. -/
namespace Ramsey552.FiniteFieldPolarity
open EdgePentagons RegularOrders ApexEndpointOrder

variable {F : Type} [Field F]

private def Block (u a : F × F) : Prop := u.2 + a.2 = u.1 * a.1

private theorem symmetric {u a : F × F} (h : Block u a) : Block a u := by
  simpa only [Block, add_comm, mul_comm] using h

private theorem one_in_class {u v a : F × F} (idx : u.1 = v.1)
    (hu : Block u a) (hv : Block v a) : u = v := by
  apply Prod.ext idx
  have sum_eq : u.2 + a.2 = v.2 + a.2 := by
    calc u.2 + a.2 = u.1 * a.1 := hu
         _ = v.1 * a.1 := by rw [idx]
         _ = v.2 + a.2 := Eq.symm hv
  exact add_right_cancel sum_eq

private theorem unique_block {u v a b : F × F} (different : u ≠ v)
    (ua : Block u a) (va : Block v a) (ub : Block u b) (vb : Block v b) : a = b := by
  change u.2 + a.2 = u.1 * a.1 at ua
  change v.2 + a.2 = v.1 * a.1 at va
  change u.2 + b.2 = u.1 * b.1 at ub
  change v.2 + b.2 = v.1 * b.1 at vb
  have prod : (u.1 - v.1) * (a.1 - b.1) = 0 := by
    calc
      _ = (u.1*a.1-v.1*a.1) - (u.1*b.1-v.1*b.1) := by ring
      _ = 0 := by rw [← ua, ← va, ← ub, ← vb]; ring
  rcases mul_eq_zero.mp prod with left | right
  · exact (different (one_in_class (sub_eq_zero.mp left) ua va)).elim
  · exact one_in_class (sub_eq_zero.mp right) (symmetric ua) (symmetric ub)

abbrev Vertex (F : Type) := (F × F) ⊕ F

private def Adj : Vertex F → Vertex F → Prop
  | .inl x, .inl y => x ≠ y ∧ Block x y
  | .inl x, .inr j => x.1 = j
  | .inr j, .inl x => x.1 = j
  | .inr _, .inr _ => False

private def graph (F : Type) [Field F] : Graph (Vertex F) where
  adj := Adj
  symm := by
    intro x y h
    cases x <;> cases y <;> simp only [Adj] at *
    · exact ⟨Ne.symm h.1, symmetric h.2⟩
    all_goals exact h
  loopless := by
    intro x h
    cases x with
    | inl _ => exact h.1 rfl
    | inr _ => exact h
  unique := by
    intro x y a b ne xa ya xb yb
    cases x <;> cases y <;> cases a <;> cases b <;> simp only [Adj] at xa ya xb yb
    all_goals first | contradiction | skip
    · exact congrArg Sum.inl (unique_block (fun e => ne (congrArg Sum.inl e)) xa.2 ya.2 xb.2 yb.2)
    · exact (ne (congrArg Sum.inl (one_in_class (xb.trans yb.symm) xa.2 ya.2))).elim
    · exact (ne (congrArg Sum.inl (one_in_class (xa.trans ya.symm) xb.2 yb.2))).elim
    · exact congrArg Sum.inr (xa.symm.trans xb)
    · exact congrArg Sum.inl (one_in_class (ya.trans yb.symm) (symmetric xa.2) (symmetric xb.2))
    · exact congrArg Sum.inl (one_in_class (xa.trans xb.symm) (symmetric ya.2) (symmetric yb.2))
    · exact (ne (congrArg Sum.inr (xa.symm.trans ya))).elim

private theorem neighbors (x : Vertex F) :
    ∃ f : F → Vertex F, Function.Injective f ∧ ∀ j, (graph F).adj x (f j) := by
  classical
  cases x with
  | inr a =>
    exact ⟨fun j => .inl (a,j), fun _ _ eq => congrArg Prod.snd (Sum.inl.inj eq), fun _ => rfl⟩
  | inl u =>
    let f (j : F) : Vertex F := if j = u.1 then .inr u.1 else .inl (j,u.1*j-u.2)
    refine ⟨f, ?_, ?_⟩
    · intro i j eq
      by_cases hi : i = u.1 <;> by_cases hj : j = u.1
      · exact hi.trans hj.symm
      · simp [f, hi, hj] at eq
      · simp [f, hi, hj] at eq
      · exact congrArg Prod.fst (Sum.inl.inj (by simpa only [f,if_neg hi,if_neg hj] using eq))
    · intro j
      by_cases h : j = u.1
      · simp only [f, if_pos h]; rfl
      · simp only [f, if_neg h]
        refine ⟨fun eq => h (congrArg Prod.fst eq).symm, ?_⟩
        change u.2 + (u.1*j-u.2) = u.1*j
        ring

/-- A quadrilateral-free graph on q²+q vertices with at least q red neighbors
at every vertex, whenever a field of order q exists. -/
theorem at_order (F : Type) [Field F] [Fintype F] {q : Nat} (size : Fintype.card F = q) :
    ∃ g : Graph (Fin (q*q+q)), Minimum g q := by
  classical
  let index : F ≃ Fin q := Fintype.equivFinOfCardEq size
  let label : Vertex F ≃ Fin (q*q+q) :=
    Fintype.equivFinOfCardEq (by simp [Vertex, size])
  let g := transport (graph F) label.symm (fun _ _ e => label.symm.injective e)
  refine ⟨g, ?_⟩
  intro x
  obtain ⟨f, inj, edge⟩ := neighbors (label.symm x)
  refine ⟨fun i => label (f (index.symm i)), fun _ _ e => index.symm.injective (inj (label.injective e)), ?_⟩
  intro i
  change (graph F).adj (label.symm x) (label.symm (label (f (index.symm i))))
  rw [label.symm_apply_apply]
  exact edge (index.symm i)

open SimpleGraph SimpleFour CycleCopies RamseyColorings

/-- Parsons's square quadrilateral-versus-star formula for every finite field. -/
theorem square (F : Type) [Field F] [Fintype F] {q : Nat} (size : Fintype.card F = q) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin (q*q))) = q*q+q+1 := by
  have two : 2 ≤ q := by
    rw [← size]
    exact Fintype.one_lt_card
  obtain ⟨g, minimum⟩ := at_order F size
  have avoid := ApexEndpointOrder.excludes_blue_star (m := q*q) g minimum
  have noBlue : (RamseyColorings.Star (q*q)).Free (asSimple g)ᶜ := by
    rintro ⟨star⟩
    apply avoid
    refine ⟨star (Sum.inl 0),fun i=>star (Sum.inr i),?_,?_⟩
    · intro i j eq
      exact Sum.inr_injective (star.injective eq)
    · intro i
      exact star.toHom.map_adj (show (RamseyColorings.Star (q*q)).Adj (Sum.inl 0) (Sum.inr i) by
        simp [RamseyColorings.Star,completeBipartiteGraph])
  have lower := RamseyThreshold.lower (m:=q*q) (k:=q)
    (fun n small=>RamseyColorings.restrict (asSimple g) small (native_free g) noBlue)
  rw [PlatformRamsey.threshold_eq] at lower
  exact Nat.le_antisymm (SquarePlatformRamsey.upper two) lower

end Ramsey552.FiniteFieldPolarity
