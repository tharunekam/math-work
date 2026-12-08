import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact exceptional-set estimate for the finite leave-degree concentration
argument. The input energy is the centered adjacency estimate for j minus
its mean. All class splits and the mean cutoff are proved below. -/
namespace Erdos552.FiniteException

variable {V : Type*}

/-- Uniformly positive residuals on a subset consume squared energy. -/
private theorem cost (U S : Finset V) (hSU : S ⊆ U) (f : V → ℚ) (a : ℚ)
    (ha : 0 ≤ a) (hf : ∀ v ∈ S, a ≤ f v) :
    (S.card : ℚ)*a^2 ≤ ∑ v ∈ U, (f v)^2 := by
  have row (v) (hv : v ∈ S) : a^2 ≤ (f v)^2 := by
    exact pow_le_pow_left₀ ha (hf v hv) 2
  have hs := Finset.sum_le_sum row
  have hU : (∑ v ∈ S, (f v)^2) ≤ ∑ v ∈ U, (f v)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hSU (by intros; exact sq_nonneg _)
  simpa using hs.trans hU

/-- Integer excesses are bounded by `k` outside the high class `S`. -/
private theorem mean_budget (U : Finset V) (j : V → ℕ) (k J : ℕ)
    (cap : ∀ v ∈ U, j v ≤ J) :
    let S := U.filter (fun v => k < j v)
    (∑ v ∈ U, (j v : ℚ)) ≤ U.card*(k : ℚ) + S.card*((J : ℚ)-k) := by
  intro S
  let T := U.filter (fun v => ¬k < j v)
  have part := Finset.sum_filter_add_sum_filter_not U (fun v => k < j v) (fun v => (j v : ℚ))
  have cards := Finset.card_filter_add_card_filter_not (s := U) (fun v => k < j v)
  change S.card + T.card = U.card at cards
  have smax : (∑ v ∈ S, (j v : ℚ)) ≤ S.card*(J : ℚ) := by
    calc _ ≤ ∑ _ ∈ S, (J : ℚ) := Finset.sum_le_sum (fun v hv => by
          exact_mod_cast cap v (Finset.mem_filter.mp hv).1)
         _ = _ := by simp
  have tmax : (∑ v ∈ T, (j v : ℚ)) ≤ T.card*(k : ℚ) := by
    calc _ ≤ ∑ _ ∈ T, (k : ℚ) := Finset.sum_le_sum (fun v hv => by
          exact_mod_cast Nat.le_of_not_lt (Finset.mem_filter.mp hv).2)
         _ = _ := by simp
  change (∑ v ∈ S, (j v : ℚ)) + (∑ v ∈ T, (j v : ℚ)) = _ at part
  have cardsQ : (S.card : ℚ) + T.card = U.card := by exact_mod_cast cards
  linarith only [smax, tmax, part, congrArg (fun x : ℚ => x*k) cardsQ]

/-- For any finite integer excess array and nonnegative leave array satisfying
the degree-centered energy, the high-degree class captures all but explicitly
bounded low-leave exceptions. The strict separation criterion forces `b<b₀`.
`r,d,b,b₀,T,E` are rational so all comparisons can use exact numbers. -/
theorem finite_exception (U : Finset V) (j : V → ℕ) (l : V → ℚ) (k J : ℕ)
    (r d b b₀ T E : ℚ) (hU : 0 < U.card) (hJ : k < J) (hd : 1 ≤ d)
    (hb : 0 ≤ b) (hb₀ : (k : ℚ) < b₀) (cap : ∀ v ∈ U, j v ≤ J)
    (leave : ∀ v ∈ U, 0 ≤ l v) (mean : ∑ v ∈ U, (j v : ℚ) = U.card*b)
    (energy : ∑ v ∈ U, (l v-(r-(d-1)*j v-(d+j v)*b))^2 ≤ U.card*E)
    (hp : 0 < (d+(k+1 : ℕ))*b₀+(d-1)*(k+1 : ℕ)-r)
    (hn : 0 < r-(d-1)*k-(d+k)*b₀-T)
    (sep : ((b₀-k)*((d+(k+1 : ℕ))*b₀+(d-1)*(k+1 : ℕ)-r)^2) > ((J : ℚ)-k)*E) :
    b < b₀ ∧
    (((U.filter (fun v => j v ≤ k ∧ l v ≤ T)).card : ℚ) *
      (r-(d-1)*k-(d+k)*b₀-T)^2 ≤ U.card*E) := by
  let S := U.filter (fun v => k < j v)
  let L := U.filter (fun v => j v ≤ k ∧ l v ≤ T)
  let m : ℚ := (k+1 : ℕ)
  let hp' := (d+m)*b₀+(d-1)*m-r
  let hn' := r-(d-1)*k-(d+k)*b₀-T
  let f (v : V) := l v-(r-(d-1)*j v-(d+j v)*b)
  change 0 < hp' at hp
  change 0 < hn' at hn
  change (b₀-k)*hp'^2 > ((J : ℚ)-k)*E at sep
  change (∑ v ∈ U, (f v)^2) ≤ _ at energy
  have hb₀0 : 0 ≤ b₀ := le_trans (by positivity : 0 ≤ (k : ℚ)) hb₀.le
  have hD : 0 < ((J : ℚ)-k) := sub_pos.mpr (by exact_mod_cast hJ)
  have hN : 0 < (U.card : ℚ) := by exact_mod_cast hU
  have budget := mean_budget U j k J cap
  rw [mean] at budget
  change U.card*b ≤ U.card*(k : ℚ) + S.card*((J : ℚ)-k) at budget
  have small : b < b₀ := by
    by_contra! hlarge
    have hrow (v) (hv : v ∈ S) : hp' ≤ f v := by
      obtain ⟨hvU, hvj⟩ := Finset.mem_filter.mp hv
      have hj : m ≤ (j v : ℚ) := by
        dsimp only [m]; exact_mod_cast Nat.succ_le_of_lt hvj
      have h₁ := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hd)
      have h₂ := mul_le_mul_of_nonneg_right (add_le_add_right hj d) hb₀0
      have h₃ := mul_le_mul_of_nonneg_left hlarge (show 0 ≤ d+(j v : ℚ) by positivity)
      dsimp [hp', f]; linarith only [h₁, h₂, h₃, leave v hvU]
    have high := (cost U S (Finset.filter_subset _ _) f hp' hp.le hrow).trans energy
    have a := mul_le_mul_of_nonneg_left hlarge hN.le
    have z : U.card*(b₀-k) ≤ S.card*((J : ℚ)-k) := by linarith only [budget,a]
    have c := mul_le_mul_of_nonneg_right z (sq_nonneg hp')
    have e := mul_le_mul_of_nonneg_left high hD.le
    have strict := mul_lt_mul_of_pos_left sep hN
    have rev : U.card*((b₀-k)*hp'^2) ≤ U.card*(((J : ℚ)-k)*E) := calc
      U.card*((b₀-k)*hp'^2) = (U.card*(b₀-k))*hp'^2 := by ring
      _ ≤ (S.card*((J : ℚ)-k))*hp'^2 := c
      _ = ((J : ℚ)-k)*(S.card*hp'^2) := by ring
      _ ≤ ((J : ℚ)-k)*(U.card*E) := e
      _ = U.card*(((J : ℚ)-k)*E) := by ring
    exact (not_lt_of_ge rev) strict
  refine ⟨small, ?_⟩
  have hrow (v) (hv : v ∈ L) : hn' ≤ -f v := by
    obtain ⟨_, hvj, hvl⟩ := Finset.mem_filter.mp hv
    have hj : (j v : ℚ) ≤ k := by exact_mod_cast hvj
    have h₁ := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hd)
    have h₂ := mul_le_mul_of_nonneg_right (add_le_add_right hj d) hb
    have h₃ := mul_le_mul_of_nonneg_left small.le (show 0 ≤ d+(k : ℚ) by positivity)
    dsimp [hn', f]; linarith only [h₁,h₂,h₃,hvl]
  have costL := cost U L (Finset.filter_subset _ _) (fun v => -f v) hn' hn.le hrow
  simp only [even_two.neg_pow] at costL
  exact costL.trans energy

end Erdos552.FiniteException

#print axioms Erdos552.FiniteException.finite_exception
