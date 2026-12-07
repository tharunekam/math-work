import FleetHelpers.BlowupCount

/-! Double counting complete clone assignments versus selected sections.
The disjoint type-pool proof makes the number of accepted sections per
complete assignment constant. This module isolates the exact arithmetic
bridge, independently of a particular type partition. Candidate source. -/

namespace FleetHelpers.CloneChoiceDoubleCount

open Finset

/-- A finite incidence matrix has the same total by rows and by columns. -/
theorem sum_filter_swap {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a : A, ((univ : Finset B).filter (R a)).card) =
      ∑ b : B, ((univ : Finset A).filter (fun a => R a b)).card := by
  classical
  let X := (a : A) × ↥((univ : Finset B).filter (R a))
  let Y := (b : B) × ↥((univ : Finset A).filter (fun a => R a b))
  let swap : X ≃ Y :=
    { toFun := fun x => ⟨x.2.val, ⟨x.1, mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp x.2.property).2⟩⟩⟩
      invFun := fun y => ⟨y.2.val, ⟨y.1, mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp y.2.property).2⟩⟩⟩
      left_inv := by rintro ⟨a,b⟩; rfl
      right_inv := by rintro ⟨b,a⟩; rfl }
  simpa only [X,Y,Fintype.card_sigma,Fintype.card_coe] using Fintype.card_congr swap

variable {W : Type*} [Fintype W] [DecidableEq W] {t : ℕ}

/-- Complete clone assignments extending the prescribed section on e are
exactly the arbitrary clone assignments on its complement. -/
theorem extensions_card (e : Finset W) (c : ↥e → Fin t) :
    ((univ : Finset (W → Fin t)).filter
      (fun f => ∀ w : ↥e, f w.val = c w)).card =
      t ^ (Fintype.card W - e.card) := by
  classical
  let B := (univ : Finset (W → Fin t)).filter (fun f => ∀ w : ↥e, f w.val = c w)
  let C := (univ : Finset W) \\ e
  let ext : ↥B ≃ (↥C → Fin t) :=
    { toFun := fun f w => f.val w.val
      invFun := fun u => ⟨fun w => if h : w ∈ e then c ⟨w,h⟩
        else u ⟨w,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩, by
          apply mem_filter.mpr
          refine ⟨mem_univ _,?_⟩
          intro w
          simp [w.property]⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext w
        by_cases hw : w ∈ e
        · have eq := (mem_filter.mp f.property).2 ⟨w,hw⟩
          change (if h : w ∈ e then c ⟨w,h⟩
            else f.val w) = f.val w
          rw [dif_pos hw]
          exact eq.symm
        · change (if h : w ∈ e then c ⟨w,h⟩
            else f.val w) = f.val w
          rw [dif_neg hw]
      right_inv := by
        intro u
        funext w
        have hw : w.val ∉ e := (mem_sdiff.mp w.property).2
        change (if h : w.val ∈ e then c ⟨w.val,h⟩
          else u ⟨w.val,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩) = u w
        rw [dif_neg hw] }
  have hC : C.card = Fintype.card W - e.card := by
    simp [C, card_sdiff (subset_univ e)]
  change B.card = _
  calc
    B.card = Fintype.card ↥B := (Fintype.card_coe B).symm
    _ = Fintype.card (↥C → Fin t) := Fintype.card_congr ext
    _ = t ^ C.card := by simp
    _ = _ := by rw [hC]

/-- A code fixes its base support and one physical clone per base colour. -/
abbrev Codes (H : Finset (Finset W)) (t : ℕ) :=
  (e : ↥H) × (↥e.val → Fin t)

/-- If every complete clone assignment admits exactly P of the selected
section codes and all base supports have rank p, then the selected codes
number P*t^p. This is the constant-row-count bridge, not a premise about
the limiting density. -/
theorem constant_assignment_count (H : Finset (Finset W))
    (G : Finset (Codes H t)) {p P : ℕ}
    (uniform : H.IsUniform p) (hp : p ≤ Fintype.card W)
    (positive : 0 < t)
    (each : ∀ f : W → Fin t,
      ((univ : Finset ↥G).filter (fun c =>
        ∀ w : ↥c.val.1.val, f w.val = c.val.2 w)).card = P) :
    G.card = P*t^p := by
  classical
  let R (f : W → Fin t) (c : ↥G) : Prop :=
    ∀ w : ↥c.val.1.val, f w.val = c.val.2 w
  have dbl := sum_filter_swap R
  have row : (∑ f : W → Fin t, ((univ : Finset ↥G).filter (R f)).card) =
      P*t^(Fintype.card W) := by
    calc
      _ = ∑ _f : W → Fin t, P := sum_congr rfl (fun f _ => each f)
      _ = _ := by simp [mul_comm]
  have col : (∑ c : ↥G, ((univ : Finset (W → Fin t)).filter
      (fun f => R f c)).card) = G.card*t^(Fintype.card W-p) := by
    calc
      _ = ∑ _c : ↥G, t^(Fintype.card W-p) := by
        apply sum_congr rfl
        intro c _
        change ((univ : Finset (W → Fin t)).filter
          (fun f => ∀ w : ↥c.val.1.val, f w.val = c.val.2 w)).card = _
        rw [extensions_card, uniform _ c.val.1.property]
      _ = _ := by simp
  rw [row,col] at dbl
  have power : t^(Fintype.card W) = t^p*t^(Fintype.card W-p) := by
    rw [← pow_add, Nat.add_sub_of_le hp]
  rw [power, ← mul_assoc] at dbl
  exact (mul_right_cancel₀ (by positivity : t^(Fintype.card W-p) ≠ 0) dbl).symm

end FleetHelpers.CloneChoiceDoubleCount
