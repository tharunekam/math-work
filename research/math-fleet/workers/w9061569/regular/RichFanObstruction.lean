import Mathlib

open scoped BigOperators

namespace Erdos552

/-- Equal-degree commutation with a sole-leave fan center gives containment. -/
theorem rich_fan_high_containment {V : Type*} [Fintype V] [DecidableEq V]
    (A L : V → V → ℤ) (w x h : V)
    (hA : ∀ i j, 0 ≤ A i j) (hL : ∀ i j, 0 ≤ L i j)
    (hsole : ∀ i, L i x = if i = h then 1 else 0)
    (hedge : A h x = 1)
    (hcomm : (∑ i, A w i * L i x) = ∑ i, L w i * A i x) :
    L w h ≤ A w h := by
  classical
  have hlhs : (∑ i, A w i * L i x) = A w h := by
    simp [hsole, mul_ite]
  have hterm : L w h * A h x ≤ ∑ i, L w i * A i x :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hL w i) (hA i x)) (Finset.mem_univ h)
  rw [hedge, mul_one, ← hcomm, hlhs] at hterm
  exact hterm

/-- The unequal-degree commutator forces two low leave witnesses. -/
theorem rich_fan_two_low_witnesses {V : Type*} [Fintype V] [DecidableEq V]
    (A L : V → V → ℤ) (C : Finset V) (x h k : V)
    (hsole : ∀ i, L x i = if i = h then 1 else 0)
    (hedge : A h k = 1)
    (hcomm : (∑ i, A x i * L i k) = (∑ i, L x i * A i k) + 1)
    (hout : ∀ i ∉ C, A x i * L i k = 0) :
    (∑ i ∈ C, A x i * L i k) = 2 := by
  classical
  have hrhs : (∑ i, L x i * A i k) = 1 := by
    simp [hsole, ite_mul, hedge]
  have heq : (∑ i ∈ C, A x i * L i k) = ∑ i, A x i * L i k := by
    apply Finset.sum_subset (Finset.subset_univ C)
    intro i _ hi
    exact hout i hi
  rw [heq, hcomm, hrhs]
  norm_num

/-- Two distinct charged vertices per fan center give an injective capacity bound. -/
theorem rich_fan_two_endpoint_bound {J V : Type*} [Fintype J] [DecidableEq V]
    (f : J × Fin 2 → V) (S : Finset V)
    (hinj : Function.Injective f) (hmem : ∀ x, f x ∈ S) :
    2 * Fintype.card J ≤ S.card := by
  classical
  have hsub : Finset.univ.image f ⊆ S := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact hmem x
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin] at hc
  omega

/-- Two rich fans on adjacent triangle hubs exceed the leave capacity. -/
theorem rich_fan_matched_impossible (q M a b d : ℤ)
    (ha : q ≤ 2*a) (hb : q ≤ 2*b)
    (hd : d ≤ q+M) (hcap : 2*a+b ≤ d) (hq : 2*M < q) : False := by
  omega

/-- Quantization after the matching term has slope one. -/
theorem rich_fan_quantization (t I E beta : ℤ)
    (hI : I = 0 ∨ I = 1) (hE : E ≤ t)
    (hbeta : beta = E-t+I) (hn : 0 ≤ beta) :
    beta = 0 ∨ (beta = 1 ∧ I = 1 ∧ E = t) := by
  omega

/-- The hub-to-unit-class ledger permits only a low heavy vertex. -/
theorem rich_fan_hub_ledger (t I v : ℤ)
    (ht : 0 < t) (hI : I = 0 ∨ I = 1) (hv : 0 ≤ v)
    (h : t*(1-I)+v = 0) : I = 1 ∧ v = 0 := by
  rcases hI with rfl | rfl
  · simp at h
    omega
  · simp at h
    exact ⟨rfl, h⟩

/-- A zero sum of nonnegative vacancy-column entries annihilates that column. -/
theorem rich_fan_vacancy_column {V : Type*} [Fintype V]
    (D : V → V → ℤ) (eta : V → ℤ)
    (hD : ∀ i j, 0 ≤ D i j) (heta : ∀ j, eta j ≤ 1)
    (hs : (∑ i, ∑ j, D i j * (1-eta j)) = 0)
    (i j : V) (hj : eta j = 0) : D i j = 0 := by
  classical
  have hn (a b : V) : 0 ≤ D a b * (1-eta b) :=
    mul_nonneg (hD a b) (by linarith [heta b])
  have hrow : (∑ b, D i b * (1-eta b)) ≤ 0 := by
    have hle : (∑ b, D i b * (1-eta b)) ≤ ∑ a, ∑ b, D a b * (1-eta b) :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hn a b)) (Finset.mem_univ i)
    rwa [hs] at hle
  have hterm : D i j * (1-eta j) ≤ ∑ b, D i b * (1-eta b) :=
    Finset.single_le_sum (fun b _ => hn i b) (Finset.mem_univ j)
  rw [hj, sub_zero, mul_one] at hterm
  exact le_antisymm (hterm.trans hrow) (hD i j)

/-- Exact leading coefficient when all three retained budgets have slope one. -/
theorem rich_fan_linear_coefficient (t u p : ℤ) :
    2*p*(t-2*u)-2*p*(p-1)+2*p*u +
      (2*u*(p+1)+p*(p-1)-8*p+2)+2*u =
    2*p*t-p*(p-1)-8*p+4*u+2 := by ring

/-- The choice u=3, p=t-3 gives the improved linear histogram bound. -/
theorem rich_fan_linear_histogram (t s : ℤ)
    (h : 2*(t-3)*t-(t-3)*(t-4)-8*(t-3)+14 ≤
      t*(t+1)+t*3^2+(2*(s-1)-2*t^2-3*t)*3) :
    3*t^2-4*t+16 ≤ 3*s := by
  nlinarith only [h]

end Erdos552

#print axioms Erdos552.rich_fan_high_containment
#print axioms Erdos552.rich_fan_two_low_witnesses
#print axioms Erdos552.rich_fan_two_endpoint_bound
#print axioms Erdos552.rich_fan_matched_impossible
#print axioms Erdos552.rich_fan_quantization
#print axioms Erdos552.rich_fan_hub_ledger
#print axioms Erdos552.rich_fan_vacancy_column
#print axioms Erdos552.rich_fan_linear_coefficient
#print axioms Erdos552.rich_fan_linear_histogram
