import OriginalAxisInvariantAtom
import OriginalModalVerticalFiber
import PopularActualRectangleDirections

open scoped BigOperators
open Finset Classical

namespace E138Regularity.OriginalMixedMark

theorem masks_are_original_corners {G : Type*} [AddCommGroup G] {m : ℕ}
    (x h : Fin m → G) (S : Finset (Fin m)) :
    OMA.OriginalRectangleMass.actualCorner (fun i => decide (i ∉ S)) x (x+h) = corner x h S := by
  funext i
  by_cases hi : i ∈ S <;>
    simp [hi, corner, OMA.OriginalRectangleMass.actualCorner, Pi.add_apply]

set_option maxHeartbeats 1600000 in
/-- On many actual directions, a positive family of heights carries one vertical
Freiman map and a common physical origin. Each height still has at least t^m
original origins realizing the registered mixed mark on all genuine corners. -/
theorem dense_original_modal_vertical_models {G Z V : Type*} {q : ℕ}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup Z] [Fintype Z]
    [DecidableEq Z] [AddCommGroup V] (m t : ℕ)
    (A : Finset ((Fin m → G) × Z)) (F : (Fin m → G) → Z → V) {d : ℝ} (hd : 0 ≤ d)
    (density : d ≤ 𝔼 z : Z, 𝔼 w : Fin m → G, if (w,z) ∈ A then (1:ℝ) else 0)
    (horizontal : ∀ z i w, IsAddFreimanHom 2 {u | (Function.update w i u,z) ∈ A}
      Set.univ (fun u => F (Function.update w i u) z))
    (vertical : ∀ w, IsAddFreimanHom q {z | (w,z) ∈ A} Set.univ (F w))
    (surplus : ((m * (Fintype.card G)^(m-1) * (t-1) : ℕ) : ℝ) <
      d^(2^m)/4 * (Fintype.card (Fin m → G) : ℝ)) :
    ∃ T : Finset (Fin m → G), d^(2^m)/2 * (Fintype.card (Fin m → G) : ℝ) ≤ T.card ∧
      ∀ h ∈ T, ∃ (a : Fin m → G) (B : Finset Z) (tag : Z → V) (C : Z → Finset (Fin m → G)),
        d^(2^m)/4 * (Fintype.card Z : ℝ) * (t^m : ℕ) ≤
          (Fintype.card (Fin m → G) : ℝ) * B.card ∧
        IsAddFreimanHom q (B : Set Z) Set.univ tag ∧
        ∀ z ∈ B, a ∈ C z ∧ t^m ≤ (C z).card ∧
          ∀ x ∈ C z, (∀ S, (corner x h S,z) ∈ A) ∧
            OMA.MixedDifferenceFaces.mixed F x (x+h) z = tag z := by
  classical
  obtain ⟨T,rows,large,good⟩ := OMA.OriginalRectangleMass.popular_actual_rectangles
    (G:=G) (H:=Z) (d:=d) m A hd (by
      apply density.trans
      apply le_of_eq
      apply Finset.expect_congr rfl
      intro z _
      apply Finset.expect_congr rfl
      intro w _
      by_cases hw : (w,z) ∈ A <;> simp only [if_pos hw,if_neg hw])
  refine ⟨T,large,?_⟩
  intro h hh
  obtain ⟨hrows,hlarge⟩ := good h hh
  let O (z : Z) := univ.filter fun x : Fin m → G =>
    ∀ v : Fin m → Bool, (OMA.OriginalRectangleMass.actualCorner v x (x+h),z) ∈ A
  let L (z : Z) (x : Fin m → G) := mixed (fun w => F w z) x h
  have genuine (z : Z) (x : Fin m → G) (hx : x ∈ O z) (S : Finset (Fin m)) :
      (corner x h S,z) ∈ A := by
    rw [← masks_are_original_corners]
    exact (mem_filter.mp hx).2 _
  have invariant (z : Z) (i : Fin m) (x : Fin m → G) (hx : x ∈ O z)
      (y : Fin m → G) (hy : y ∈ O z) (same : ∀ j, j ≠ i → y j=x j) : L z y=L z x :=
    original_mixed_line_invariant {w | (w,z) ∈ A} (fun w => F w z) (horizontal z)
      y x h i same (genuine z y hy) (genuine z x hx)
  have pick (z : Z) : ∃ b : Fin m → G, z ∈ rows h →
      t^m ≤ ((O z).filter fun x => L z x = L z b).card := by
    by_cases hz : z ∈ rows h
    · have hs : m * (Fintype.card G)^(m-1) * (t-1) < (O z).card := by
        exact_mod_cast surplus.trans_le (hlarge z hz)
      obtain ⟨b,_,bound⟩ := OMA.OriginalRectangleMass.original_axis_invariant_atom
        (O z) (L z) t (by simpa only [Fintype.card_fin] using hs) (invariant z)
      exact ⟨b,fun _ => by simpa only [Fintype.card_fin] using bound⟩
    · exact ⟨0,fun hz' => (hz hz').elim⟩
  choose root hroot using pick
  let tag (z : Z) := L z (root z)
  let C (z : Z) := (O z).filter fun x => L z x = tag z
  have supplied (z : Z) (_hz : z ∈ rows h) (x : Fin m → G) (hx : x ∈ C z) :
      (∀ S, (corner x h S,z) ∈ A) ∧ mixed (fun w => F w z) x h = tag z :=
    ⟨genuine z x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  obtain ⟨a,B,sub,count,freiman,realizes⟩ := popular_modal_vertical_fiber
    (A : Set ((Fin m → G) × Z)) F vertical h (rows h) C tag (t^m) hroot supplied
  refine ⟨a,B,tag,C,?_,freiman,?_⟩
  · calc
      _ ≤ ((rows h).card : ℝ)*(t^m : ℕ) :=
        mul_le_mul_of_nonneg_right hrows (by positivity)
      _ ≤ _ := by exact_mod_cast count
  · intro z hz
    obtain ⟨ha,hr,_⟩ := realizes z hz
    refine ⟨ha,hr,?_⟩
    intro x hx
    obtain ⟨hg,hl⟩ := supplied z (sub hz) x hx
    exact ⟨hg,(mixed_eq_original_faces F x h z).symm.trans hl⟩

end E138Regularity.OriginalMixedMark
