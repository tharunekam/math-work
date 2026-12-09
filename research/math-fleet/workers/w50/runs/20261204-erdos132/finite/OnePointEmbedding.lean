import PhysicalOnePointExtension
import PaletteRefinement

namespace Erdos132.OnePointEmbedding

open Erdos132.PatternRestriction
open Erdos132.PhysicalOnePointExtension

private theorem label_swap {n k : Nat} (pattern : Colouring n k) (i j : Fin n) :
    label pattern i j = label pattern j i := by
  simp only [label, min_comm, max_comm]

theorem exists_extension {n k : Nat} (positive : 0 < k)
    (core : Colouring n k) (target : Colouring (n + 1) k)
    (old : Embedding core target) :
    ∃ spokes : Fin n → Fin k,
      Nonempty (Embedding (joined positive (Nat.le_refl k) core spokes) target) := by
  classical
  obtain ⟨permutation, standard⟩ :=
    Erdos132.PaletteRefinement.exists_standardizing_permutation (by omega : n ≤ n + 1) old.site
  have oldSite (i : Fin n) : permutation.symm i.castSucc = old.site i := by
    have agrees : permutation (old.site i) = i.castSucc := standard i
    rw [← agrees, Equiv.symm_apply_apply]
  let colorEquiv : Equiv.Perm (Fin k) :=
    Equiv.ofBijective old.colour
      ⟨old.colour.injective, Finite.surjective_of_injective old.colour.injective⟩
  let spokes (i : Fin n) : Fin k :=
    colorEquiv.symm (label target (old.site i) (permutation.symm (Fin.last n)))
  have upper (i j : Fin (n + 1)) (ordered : i < j) :
      label target (permutation.symm i) (permutation.symm j) =
        old.colour (joined positive (Nat.le_refl k) core spokes i j) := by
    have first : i.val < n := by
      have second_bound := j.isLt
      have smaller : i.val < j.val := ordered
      omega
    let ii : Fin n := ⟨i.val, first⟩
    have first_equal : ii.castSucc = i := Fin.ext rfl
    by_cases second : j.val < n
    · let jj : Fin n := ⟨j.val, second⟩
      have second_equal : jj.castSucc = j := Fin.ext rfl
      have old_order : ii < jj := ordered
      rw [← first_equal, ← second_equal, oldSite, oldSite]
      simp only [joined, dif_pos ii.isLt, dif_pos jj.isLt]
      simpa only [label, min_eq_left old_order.le, max_eq_right old_order.le] using
        old.edges ii jj old_order.ne
    · have last_equal : j = Fin.last n := by
        apply Fin.ext
        have bound := j.isLt
        change j.val = n
        omega
      have last_not_old : ¬ (Fin.last n).val < n := by simp
      rw [← first_equal, last_equal, oldSite]
      simp only [joined, dif_pos ii.isLt, dif_neg last_not_old]
      change label target (old.site ii) (permutation.symm (Fin.last n)) =
        colorEquiv (colorEquiv.symm
          (label target (old.site ii) (permutation.symm (Fin.last n))))
      exact (colorEquiv.apply_symm_apply _).symm
  refine ⟨spokes, ⟨{
    site := ⟨permutation.symm, permutation.symm.injective⟩
    colour := old.colour
    edges := ?_ }⟩⟩
  intro i j distinct
  rcases lt_or_gt_of_ne distinct with ordered | ordered
  · change label target (permutation.symm i) (permutation.symm j) =
      old.colour (joined positive (Nat.le_refl k) core spokes (min i j) (max i j))
    rw [min_eq_left ordered.le, max_eq_right ordered.le]
    exact upper i j ordered
  · change label target (permutation.symm i) (permutation.symm j) =
      old.colour (joined positive (Nat.le_refl k) core spokes (min i j) (max i j))
    rw [min_eq_right ordered.le, max_eq_left ordered.le]
    rw [label_swap target (permutation.symm i) (permutation.symm j)]
    exact upper j i ordered

end Erdos132.OnePointEmbedding

#print axioms Erdos132.OnePointEmbedding.exists_extension
