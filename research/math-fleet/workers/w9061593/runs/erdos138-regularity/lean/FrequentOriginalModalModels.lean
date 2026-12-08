import TotalThinOriginalAtoms
import PositiveOriginalModalDensity

open scoped BigOperators
open Finset Classical

namespace E138Regularity.OriginalMixedMark

/-- The chosen physical origin works on a full μ/4 fraction of heights,
independently of the small weight of any one mixed-output class. All
heights in B simultaneously retain the original vertical Freiman order. -/
theorem frequent_original_modal_vertical_models {G Z V : Type*} {q : ℕ}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup Z] [Fintype Z]
    [DecidableEq Z] [AddCommGroup V] (m : ℕ) (hm : 0 < m)
    (A : Finset ((Fin m → G) × Z)) (F : (Fin m → G) → Z → V) {d : ℝ} (hd : 0 < d)
    (density : d ≤ 𝔼 z : Z, 𝔼 w : Fin m → G, if (w,z) ∈ A then (1:ℝ) else 0)
    (horizontal : ∀ z i w, IsAddFreimanHom 2 {u | (Function.update w i u,z) ∈ A}
      Set.univ (fun u => F (Function.update w i u) z))
    (vertical : ∀ w, IsAddFreimanHom q {z | (w,z) ∈ A} Set.univ (F w)) :
    let μ := d^(2^m)
    let α := μ/4
    let λ' := (α/(m:ℝ))^m
    ∃ T : Finset (Fin m → G), μ/2 * (Fintype.card (Fin m → G) : ℝ) ≤ T.card ∧
      ∀ h ∈ T, ∃ (a : Fin m → G) (B : Finset Z) (tag : Z → V) (C : Z → Finset (Fin m → G)),
        α*(Fintype.card Z : ℝ) ≤ B.card ∧ IsAddFreimanHom q (B : Set Z) Set.univ tag ∧
        ∀ z ∈ B, a ∈ C z ∧ λ'*(Fintype.card (Fin m → G) : ℝ) ≤ (C z).card ∧
          ∀ x ∈ C z, (∀ S, (corner x h S,z) ∈ A) ∧
            OMA.MixedDifferenceFaces.mixed F x (x+h) z = tag z := by
  classical
  intro μ α λ'
  let X := Fin m → G
  have hα : 0 < α := div_pos (pow_pos hd _) (by norm_num)
  have nx : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  have nz : 0 ≤ (Fintype.card Z:ℝ) := by positivity
  have cardX : (Fintype.card X:ℝ)=(Fintype.card G:ℝ)^m := by simp [X,Fintype.card_fun]
  obtain ⟨t,toll,lower⟩ := positive_mode_threshold (Fintype.card G) m Fintype.card_pos hm α hα
  rw [← cardX] at toll lower
  let cost := m*(Fintype.card G)^(m-1)*(t-1)
  obtain ⟨T,many,all⟩ := OMA.OriginalRectangleMass.popular_original_direction_total m A hd.le density
  refine ⟨T,many,?_⟩
  intro h hh
  let O := OMA.OriginalRectangleMass.validOriginalOrigins A h
  let L (z : Z) (x : X) := mixed (fun w => F w z) x h
  let big (z : Z) := (O z).filter fun x => t^m ≤ ((O z).filter fun y => L z y=L z x).card
  have genuine (z : Z) (x : X) (hx : x ∈ O z) (S : Finset (Fin m)) :
      (corner x h S,z) ∈ A := by
    rw [← masks_are_original_corners]
    exact (mem_filter.mp hx).2 _
  have paid (z : Z) : (O z).card ≤ (big z).card+cost := by
    have inv (i : Fin m) (x : X) (hx : x ∈ O z) (y : X) (hy : y ∈ O z)
        (same : ∀ j, j ≠ i → y j=x j) : L z y=L z x :=
      original_mixed_line_invariant {w | (w,z) ∈ A} (fun w => F w z) (horizontal z)
        y x h i same (genuine z y hy) (genuine z x hx)
    simpa only [big,cost,Fintype.card_fin] using
      OMA.OriginalRectangleMass.keep_all_large_original_atoms (O z) (L z) t inv
  obtain ⟨a,ha⟩ := fixed_origin_total_heights (univ : Finset Z) big
  let B := univ.filter fun z => a ∈ big z
  let tag (z : Z) := L z a
  let C (z : Z) := (O z).filter fun x => L z x=tag z
  have included (z : Z) (hz : z ∈ B) : a ∈ O z ∧ t^m ≤ (C z).card :=
    mem_filter.mp ((mem_filter.mp hz).2)
  have trueTag (z : Z) (_hz : z ∈ B) (x : X) (hx : x ∈ C z) :
      (∀ S, (corner x h S,z) ∈ A) ∧ OMA.MixedDifferenceFaces.mixed F x (x+h) z=tag z :=
    ⟨genuine z x (mem_filter.mp hx).1,
      (mixed_eq_original_faces F x h z).symm.trans (mem_filter.mp hx).2⟩
  have lost : (∑ z : Z, ((O z).card:ℝ)) ≤
      (∑ z : Z, ((big z).card:ℝ))+(Fintype.card Z:ℝ)*(cost:ℝ) := by
    calc
      _ ≤ ∑ z : Z, (((big z).card:ℝ)+(cost:ℝ)) := sum_le_sum (fun z _ => by exact_mod_cast paid z)
      _ = _ := by simp [sum_add_distrib]
  have initial : 2*(α*(Fintype.card Z:ℝ)*(Fintype.card X:ℝ)) ≤ ∑ z : Z, ((O z).card:ℝ) := by
    calc
      _ = μ/2*(Fintype.card Z:ℝ)*(Fintype.card X:ℝ) := by dsimp only [α]; ring
      _ ≤ _ := all h hh
  have cut : (Fintype.card Z:ℝ)*(cost:ℝ) ≤ α*(Fintype.card Z:ℝ)*(Fintype.card X:ℝ) := by
    calc
      _ ≤ (Fintype.card Z:ℝ)*(α*(Fintype.card X:ℝ)) := mul_le_mul_of_nonneg_left toll.le nz
      _ = _ := by ring
  have anchor : (∑ z : Z, ((big z).card:ℝ)) ≤ (Fintype.card X:ℝ)*(B.card:ℝ) := by
    exact_mod_cast ha
  refine ⟨a,B,tag,C,?_,?_,?_⟩
  · apply (mul_le_mul_iff_right₀ nx).mp
    calc
      _ ≤ ∑ z : Z, ((big z).card:ℝ) := by linarith
      _ ≤ (Fintype.card X:ℝ)*(B.card:ℝ) := anchor
      _ = _ := mul_comm _ _
  · exact fixed_origin_vertical_freiman (A : Set (X × Z)) F vertical a h (B : Set Z) tag
      (fun z hz => genuine z a (included z hz).1) (fun _ _ => rfl)
  · intro z hz
    exact ⟨mem_filter.mpr ⟨(included z hz).1,rfl⟩,lower.trans (by exact_mod_cast (included z hz).2),
      trueTag z hz⟩

end E138Regularity.OriginalMixedMark
