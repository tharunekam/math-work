import Mathlib

namespace Erdos552

/-- Distinct common middle vertices map injectively to ordered
endpoint pairs when each endpoint pair has at most one middle. -/
theorem two_cell_endpoint_injection {ι : Type*} (Z P Q : Finset ι)
    (f g : ι → ι) (hf : ∀ z ∈ Z, f z ∈ P)
    (hg : ∀ z ∈ Z, g z ∈ Q)
    (hu : ∀ z ∈ Z, ∀ w ∈ Z, f z = f w → g z = g w → z = w) :
    Z.card ≤ P.card * Q.card := by
  classical
  let F : ι → ι × ι := fun z => (f z, g z)
  have hsub : Z.image F ⊆ P.product Q := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_product.mpr ⟨hf z hz, hg z hz⟩
  have hinj : Set.InjOn F (↑Z : Set ι) := by
    intro z hz w hw heq
    exact hu z hz w hw (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  calc
    Z.card = (Z.image F).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (P.product Q).card := Finset.card_le_card hsub
    _ = P.card * Q.card := Finset.card_product P Q

/-- Inclusion-exclusion on the allowed middle domain. -/
theorem two_cell_path_budget {ι : Type*} [DecidableEq ι]
    (X Y Ω : Finset ι) (m n x y : ℕ)
    (hX : X ⊆ Ω) (hY : Y ⊆ Ω)
    (hx : x ≤ X.card) (hy : y ≤ Y.card)
    (hinter : (X ∩ Y).card ≤ m*n) :
    x+y ≤ Ω.card+m*n := by
  have hU : (X ∪ Y).card ≤ Ω.card :=
    Finset.card_le_card (Finset.union_subset hX hY)
  have hEq := Finset.card_union_add_card_inter X Y
  omega

/-- When two core vertices share a core neighbor, the forbidden
cell overlap cancels the linear loss in the two-cell incidence budget. -/
theorem two_cell_square_identity (N t k a b e s n m q p Q : ℤ)
    (hn : n = k-q) (hm : m = k-p)
    (hs : s = (a+b-1)*k-Q)
    (h : t+e+n*(k-b)+m*(k-a)-n*m+s ≤ N) :
    k*k+t+e-k-q*p+b*q+a*p-Q ≤ N := by
  rw [hn, hm, hs] at h
  nlinarith only [h]

/-- Bounded private-cell defects force a bounded square deficit. -/
theorem two_cell_uniform_square (N k t e u a b q p Q B : ℤ)
    (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haU : a ≤ u) (hbU : b ≤ u)
    (hq : -B ≤ q ∧ q ≤ B) (hp : -B ≤ p ∧ p ≤ B)
    (hQ : Q ≤ (2*u-1)*B)
    (h : k*k+t+e-k-q*p+b*q+a*p-Q ≤ N) :
    k*k+t+e-k-B*B-(4*u-1)*B ≤ N := by
  have hpq : q*p ≤ B*B := by
    by_cases hp0 : 0 ≤ p
    · have h1 := mul_le_mul_of_nonneg_right hq.2 hp0
      have h2 := mul_le_mul_of_nonneg_left hp.2 hB
      nlinarith only [h1, h2]
    · have hp0' : 0 ≤ -p := by omega
      have hq' : -q ≤ B := by omega
      have hp' : -p ≤ B := by omega
      have h1 := mul_le_mul_of_nonneg_right hq' hp0'
      have h2 := mul_le_mul_of_nonneg_left hp' hB
      nlinarith only [h1, h2]
  have h1 := mul_le_mul_of_nonneg_left hq.1 hb
  have h2 := mul_le_mul_of_nonneg_right hbU hB
  have h3 := mul_le_mul_of_nonneg_left hp.1 ha
  have h4 := mul_le_mul_of_nonneg_right haU hB
  nlinarith only [h, hpq, h1, h2, h3, h4, hQ]

/-- The uniform lower-degree core has the sharper nonnegative
defect bound whenever its internal graph contains a two-edge path. -/
theorem two_cell_low_core_square (N k u j a b S : ℤ)
    (hu : 2 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : S ≤ (2*u-1)*(j+u))
    (h : k*k+u-1-j*j+a*b-S ≤ N) :
    k*k-(j*j+(2*u-1)*(j+u)) ≤ N := by
  nlinarith only [h, hS, mul_nonneg ha hb, hu]

/-- If the internal core is only a matching, the order ledger gives
the complementary square bound in the low-degree window. -/
theorem two_cell_matching_square (N k u j h D : ℤ)
    (hk : 0 ≤ k) (hj : j ≤ u-1) (hh : 0 ≤ h)
    (hD : D ≤ k+u-1)
    (hN : N = (k+u-1)*(k-j+1)+h-D) :
    k*k-j*(u-1) ≤ N := by
  have hm := mul_nonneg hk (show 0 ≤ u-1-j by omega)
  nlinarith only [hD, hN, hh, hm]

/-- The mixed cycle/matching profile meets the earlier local cell
ledgers but violates the two-cell order bound for k>7. -/
theorem two_cell_separator (t k N : ℤ)
    (ht : t = k+1) (hk : 7 < k)
    (hN : 2*N = 2*t*(t-1)-3*t) :
    N < k*k-5 := by
  rw [ht] at hN
  nlinarith only [hN, hk]

end Erdos552

#print axioms Erdos552.two_cell_endpoint_injection
#print axioms Erdos552.two_cell_path_budget
#print axioms Erdos552.two_cell_square_identity
#print axioms Erdos552.two_cell_uniform_square
#print axioms Erdos552.two_cell_low_core_square
#print axioms Erdos552.two_cell_matching_square
#print axioms Erdos552.two_cell_separator
