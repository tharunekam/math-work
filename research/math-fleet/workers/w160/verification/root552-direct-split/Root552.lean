import TenSigned
import Root586
import Root591
import Root592

/-! Exact three-simplex transport for sparse-half root 552.
In the source simplex, only the ratio of coordinates 3 and 6 is needed.
The three previously checked donors use the same graph automorphism. -/
namespace W160TenRoot552
open W160TenPacket W160TenMeaning W160TenCover W160TenSigned
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 0

private def rootWeights : Array ℕ := #[15951709564504714639544060158622564352, 261336858768895822037037590621884721922048, 261336857795340164688534869116304184311808, 261352808531230158930567918632004797595648, 261352808531230162557124003037033558704128, 348454460963562488158042130711523576775680, 261344833650062992297080803584446239344128, 261336858768895822037037590621060088204288, 261352808531230162557124003037033508375552, 15951709505083592532484878903583706112]

private def f : V → V := ![1, 0, 3, 2, 5, 4, 7, 6, 8, 9]
private def perm : V ≃ V where
  toFun := f
  invFun := f
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private theorem preserves : ∀ x y, rel (perm x) (perm y) ↔ rel x y := by decide +kernel

private def donor592 : Array ℕ := #[15951709564504714639544060158622564352, 261336858768895822037037590621884721922048, 261336858768836400915373253297574078578688, 348454460963562488158042117201549345161216, 261352808531230158930567918632004797595648, 15950736008840112581918377601969160192, 261336858768895822037037577111085890142208, 261352808531230158930567918632004747267072, 261352808531230162557124003037033508375552, 87133553904231167208645264377850089180160]
private def coefficients592 : Array (Array ℤ) := #[#[2, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 2, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 2, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 2, 0], #[0, 0, 0, 0, 0, 0, 0, 2, 0, 0], #[0, 0, 0, 2, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 2, 0, 0, 0, 0, -1, 1], #[0, 0, 0, 0, 0, 0, 2, 0, 0, 0], #[0, 0, 0, 0, 2, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 2, 0, 0, 0, 0]]
private def c592 (i k : V) : ℤ := (coefficients592[i.val]!)[k.val]!

private theorem rows592 : ∀ i, (∑ k, c592 i k) = (2 : ℤ) ∧ ∀ x : V,
    (∑ k : V, c592 i k * (digit donor592[k.val]! x.val : ℤ)) =
      (2 : ℤ) * (digit rootWeights[i.val]! (perm x).val : ℤ) := by decide +kernel

private theorem usual592 : ∀ i k : V, k ≠ 8 → 0 ≤ c592 i k := by decide +kernel

private theorem column592_8 (a : V → ℝ) :
    (∑ i : V, a i * (c592 i 8 : ℝ)) = 2 * a 3 - a 6 := by
  simp [Fin.sum_univ_succ, c592, coefficients592] <;> ring

private theorem positive592 (a : V → ℝ) (ha : ∀ i, 0 ≤ a i)
    (lo : a 6 ≤ 2 * a 3) (k : V) : 0 ≤ ∑ i, a i * (c592 i k : ℝ) := by
  by_cases h8 : k = 8
  · subst k
    rw [column592_8]
    linarith
  · apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (ha i) (by exact_mod_cast usual592 i k h8)

private def donor591 : Array ℕ := #[15951709564504714639544060158622564352, 261336858768895822037037590621884721922048, 261336858768836400915373253297574078578688, 348454460963562488158042117201549345161216, 261352808531230158930567918632004797595648, 15950736008840112581918377601969160192, 261336858768895822037037577111085890142208, 130684380120397330009104321460108007572992, 261352808531230158930567918632004747267072, 87133553904231167208645264377850089180160]
private def coefficients591 : Array (Array ℤ) := #[#[2, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 2, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 2, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 2, 0, 0, 0, -4, 0, 4], #[0, 0, 0, 0, 0, 0, 0, 0, 2, 0], #[0, 0, 0, 2, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, 0, 0, 0, 2, 0, -1], #[0, 0, 0, 0, 0, 0, 2, 0, 0, 0], #[0, 0, 0, 0, 2, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 2, 0, 0, 0, 0]]
private def c591 (i k : V) : ℤ := (coefficients591[i.val]!)[k.val]!

private theorem rows591 : ∀ i, (∑ k, c591 i k) = (2 : ℤ) ∧ ∀ x : V,
    (∑ k : V, c591 i k * (digit donor591[k.val]! x.val : ℤ)) =
      (2 : ℤ) * (digit rootWeights[i.val]! (perm x).val : ℤ) := by decide +kernel

private theorem usual591 : ∀ i k : V, k ≠ 7 → k ≠ 9 → 0 ≤ c591 i k := by decide +kernel

private theorem column591_7 (a : V → ℝ) :
    (∑ i : V, a i * (c591 i 7 : ℝ)) = 2 * a 6 - 4 * a 3 := by
  simp [Fin.sum_univ_succ, c591, coefficients591] <;> ring

private theorem column591_9 (a : V → ℝ) :
    (∑ i : V, a i * (c591 i 9 : ℝ)) = 4 * a 3 - a 6 := by
  simp [Fin.sum_univ_succ, c591, coefficients591] <;> ring

private theorem positive591 (a : V → ℝ) (ha : ∀ i, 0 ≤ a i)
    (lo : 2 * a 3 ≤ a 6) (hi : a 6 ≤ 4 * a 3) (k : V) : 0 ≤ ∑ i, a i * (c591 i k : ℝ) := by
  by_cases h7 : k = 7
  · subst k
    rw [column591_7]
    linarith
  · by_cases h9 : k = 9
    · subst k
      rw [column591_9]
      linarith
    · apply Finset.sum_nonneg
      intro i _
      exact mul_nonneg (ha i) (by exact_mod_cast usual591 i k h7 h9)

private def donor586 : Array ℕ := #[15951709564504714639544060158622564352, 261336858768895822037037590621884721922048, 261336858768836400915373253297574078578688, 348454460963562488158042117201549345161216, 261344833650062990483802747871957635563520, 261352808531230158930567918632004797595648, 15950736008840112581918377601969160192, 261336858768895822037037577111085890142208, 130684380120397330009104321460108007572992, 261352808531230158930567918632004747267072]
private def coefficients586 : Array (Array ℤ) := #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 1, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 1, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 3, -4, 0, 0, 0, 2, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1], #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 1, 0, 0], #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0]]
private def c586 (i k : V) : ℤ := (coefficients586[i.val]!)[k.val]!

private theorem rows586 : ∀ i, (∑ k, c586 i k) = (1 : ℤ) ∧ ∀ x : V,
    (∑ k : V, c586 i k * (digit donor586[k.val]! x.val : ℤ)) =
      (1 : ℤ) * (digit rootWeights[i.val]! (perm x).val : ℤ) := by decide +kernel

private theorem usual586 : ∀ i k : V, k ≠ 4 → 0 ≤ c586 i k := by decide +kernel

private theorem column586_4 (a : V → ℝ) :
    (∑ i : V, a i * (c586 i 4 : ℝ)) = a 6 - 4 * a 3 := by
  simp [Fin.sum_univ_succ, c586, coefficients586] <;> ring

private theorem positive586 (a : V → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hi : 4 * a 3 ≤ a 6) (k : V) : 0 ≤ ∑ i, a i * (c586 i k : ℝ) := by
  by_cases h4 : k = 4
  · subst k
    rw [column586_4]
    linarith
  · apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (ha i) (by exact_mod_cast usual586 i k h4)

/-- Every real weighting in the original root simplex has a sparse half. -/
theorem sparse_root : Good rootWeights := by
  intro w hw
  obtain ⟨a,ha,h1,hcoords⟩ := hw
  by_cases lower : a 6 ≤ 2 * a 3
  · apply transfer_at donor592 perm preserves W160TenRoot592.sparse_root w
    exact signed_cover donor592 rootWeights perm 2 (by decide) c592 rows592
      a w h1 hcoords (positive592 a ha lower)
  by_cases upper : 4 * a 3 ≤ a 6
  · apply transfer_at donor586 perm preserves W160TenRoot586.sparse_root w
    exact signed_cover donor586 rootWeights perm 1 (by decide) c586 rows586
      a w h1 hcoords (positive586 a ha upper)
  · apply transfer_at donor591 perm preserves W160TenRoot591.sparse_root w
    exact signed_cover donor591 rootWeights perm 2 (by decide) c591 rows591
      a w h1 hcoords (positive591 a ha (le_of_lt (lt_of_not_ge lower)) (le_of_lt (lt_of_not_ge upper)))

end W160TenRoot552
