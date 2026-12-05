import OMAReductions.R_Green69_green_69_R5
import Mathlib

/-!
The parent reduction of @julianibarz chooses one triple from each rich line.
We retain enough information about each representative to allow every permutation
of its vertices. In particular, any two vertices recover the original line.
-/

namespace Green69Fleet

private abbrev Plane := ℝ × ℝ

private theorem injective_three {α : Type*} {f : Fin 3 → α}
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h12 : f 1 ≠ f 2) :
    Function.Injective f := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem rich_line_representative (A : Finset Plane) (L : AffineSubspace ℝ Plane)
    (hL : L ∈ Green69.tripleLines A) :
    ∃ f : Fin 3 → ↥A, Function.Injective f ∧
      (∀ i, (f i).val ∈ L) ∧
      ∀ i j, i ≠ j → line[ℝ, (f i).val, (f j).val] = L := by
  classical
  obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hzline, rfl⟩ := hL
  let f : Fin 3 → ↥A := ![⟨x,hx⟩, ⟨y,hy⟩, ⟨z,hz⟩]
  have hf : Function.Injective f := by
    apply injective_three
    · intro h
      exact hxy (congrArg Subtype.val h)
    · intro h
      exact hzx (congrArg Subtype.val h).symm
    · intro h
      exact hzy (congrArg Subtype.val h).symm
  let S : Set Plane := {z, x, y}
  have hs : Collinear ℝ S := collinear_insert_of_mem_affineSpan_pair hzline
  have hmem : ∀ i, (f i).val ∈ S := by
    intro i
    fin_cases i <;> simp [f,S]
  have hl : line[ℝ, x, y] = affineSpan ℝ S :=
    hs.affineSpan_eq_of_ne (p₁ := x) (p₂ := y) (by simp [S]) (by simp [S]) hxy
  refine ⟨f, hf, ?_, ?_⟩
  · intro i
    rw [hl]
    exact subset_affineSpan ℝ S (hmem i)
  · intro i j hij
    rw [hl]
    apply hs.affineSpan_eq_of_ne (hmem i) (hmem j)
    exact fun h => hij (hf (Subtype.ext h))

end Green69Fleet
