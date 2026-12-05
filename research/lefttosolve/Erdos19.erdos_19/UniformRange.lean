import SingletonPalette
import MobileExtension

open Finset

namespace Erdos19Packing

/-- Uniform linear supports in the displayed cardinality range admit a
proper coloring by the n ground points. The proof inducts on the family,
then handles empty, singleton, and nonsingleton colors after one deletion. -/
theorem uniform_range {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (high : 2 * r * r - r ≤ n)
    (uniform : ∀ A ∈ K, A.card = r)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (cutoff : K.card + (2 * ((n - 1) / (r - 1) + (r - 1) * (r - 1)) + r * r) ≤ 3 * n) :
    ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  have room : 0 < n ∧ 2 * ((r - 1) * (r - 1)) ≤ n := by
    cases r with
    | zero => omega
    | succ s =>
      have expansion : 2 * (s + 1) * (s + 1) = 2 * (s * s) + 4 * s + 2 := by ring
      change 2 * (s + 1) * (s + 1) - (s + 1) ≤ n at high
      simp only [Nat.succ_sub_one]
      omega
  revert uniform linear cutoff
  induction K using Finset.induction_on with
  | empty =>
    intro _ _ _
    exact ⟨fun A => False.elim (notMem_empty _ A.property),
      fun A => False.elim (notMem_empty _ A.property)⟩
  | @insert x S hx ih =>
    intro uniform linear cutoff
    have small : S.card + (2 * ((n - 1) / (r - 1) + (r - 1) * (r - 1)) + r * r) ≤ 3 * n := by
      rw [card_insert_of_notMem hx] at cutoff
      omega
    obtain ⟨prev, correct⟩ := ih (fun A h => uniform A (mem_insert.mpr (Or.inr h)))
      (fun A hA B hB => linear A (mem_insert.mpr (Or.inr hA)) B (mem_insert.mpr (Or.inr hB))) small
    let c (A : Finset (Fin n)) : Fin n := if h : A ∈ S then prev ⟨A, h⟩ else ⟨0, room.1⟩
    let K := insert x S
    have xK : x ∈ K := mem_insert_self _ _
    have old (A) (hA : A ∈ K) (B) (hB : B ∈ K) (ax : A ≠ x) (bx : B ≠ x)
        (ne : A ≠ B) (eqn : c A = c B) : Disjoint A B := by
      have aS := (mem_insert.mp hA).resolve_left ax
      have bS := (mem_insert.mp hB).resolve_left bx
      by_contra meet
      have diff : (⟨A, aS⟩ : S) ≠ ⟨B, bS⟩ := fun eqn => ne (congrArg Subtype.val eqn)
      apply correct ⟨A, aS⟩ ⟨B, bS⟩ diff (not_disjoint_iff_nonempty_inter.mp meet)
      simpa only [c, dif_pos aS, dif_pos bS] using eqn
    by_cases hmin : ∀ i : Fin n, 2 ≤ ((K.erase x).filter (fun A => c A = i)).card
    · exact extend_nonsingle_deletion_coloring K x c hr high uniform linear xK old hmin cutoff
    push Not at hmin
    obtain ⟨i, tiny⟩ := hmin
    let F := (K.erase x).filter (fun A => c A = i)
    have memF (A) (hA : A ∈ K) (ne : A ≠ x) (col : c A = i) : A ∈ F :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨ne, hA⟩, col⟩
    by_cases hF : F.Nonempty
    · obtain ⟨y, hy⟩ := hF
      obtain ⟨hErase, hyCol⟩ := mem_filter.mp hy
      obtain ⟨yx, yK⟩ := mem_erase.mp hErase
      have one : F.card ≤ 1 := by change F.card < 2 at tiny; omega
      have singleton (A) (hA : A ∈ K) (ax : A ≠ x) (same : c A = c y) : A = y :=
        card_le_one.mp one A (memF A hA ax (same.trans hyCol)) y hy
      exact extend_singleton_deletion_coloring K x y c hr room.2 uniform linear xK yK yx.symm
        old singleton
    · exact fill_free_deletion_color K x c old i (fun A hA ax col =>
        (hF ⟨A, memF A hA ax col⟩).elim)

end Erdos19Packing
