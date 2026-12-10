import Mathlib

namespace Erdos552

/-- Reciprocity of the oriented endpoints forces a fixed-point-free involution. -/
theorem paired_budget_arc_involution {P K : Type*} (src dst : P → K)
    (hsur : ∀ k, ∃ x, src x = k)
    (hne : ∀ x, src x ≠ dst x)
    (hsym : ∀ x y, src x = dst y ↔ src y = dst x) :
    ∃ σ : K → K, Function.Involutive σ ∧
      (∀ k, σ k ≠ k) ∧ (∀ x, σ (src x) = dst x) := by
  classical
  let pick : K → P := fun k => Classical.choose (hsur k)
  have hpick (k : K) : src (pick k) = k := Classical.choose_spec (hsur k)
  let σ : K → K := fun k => dst (pick k)
  have hreturn (x : P) : σ (dst x) = src x := by
    exact ((hsym x (pick (dst x))).2 (hpick (dst x))).symm
  have hinv : Function.Involutive σ := by
    intro k
    change σ (dst (pick k)) = k
    exact (hreturn (pick k)).trans (hpick k)
  refine ⟨σ, hinv, ?_, ?_⟩
  · intro k hk
    apply hne (pick k)
    exact (hpick k).trans hk.symm
  · intro x
    calc
      σ (src x) = σ (σ (dst x)) := congrArg σ (hreturn x).symm
      _ = dst x := hinv _

/-- A fixed-point-free involution partitions the finite ordered type into pairs. -/
theorem paired_budget_even_card {K : Type*} [Fintype K] [LinearOrder K]
    (σ : K → K) (hinv : Function.Involutive σ) (hfix : ∀ k, σ k ≠ k) :
    Even (Fintype.card K) := by
  classical
  let lo : Finset K := Finset.univ.filter (fun k => k < σ k)
  let hi : Finset K := Finset.univ.filter (fun k => σ k < k)
  have hmemlo (k : K) : k ∈ lo ↔ k < σ k := by simp [lo]
  have hmemhi (k : K) : k ∈ hi ↔ σ k < k := by simp [hi]
  have himage : lo.image σ = hi := by
    ext k
    constructor
    · intro hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      apply (hmemhi _).2
      rw [hinv x]
      exact (hmemlo x).1 hx
    · intro hk
      refine Finset.mem_image.mpr ⟨σ k, ?_, hinv k⟩
      apply (hmemlo _).2
      rw [hinv k]
      exact (hmemhi k).1 hk
  have hunion : lo ∪ hi = Finset.univ := by
    ext k
    simp only [Finset.mem_union, hmemlo, hmemhi, Finset.mem_univ, iff_true]
    rcases lt_or_gt_of_ne (hfix k).symm with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hinter : lo ∩ hi = ∅ := by
    ext k
    simp only [Finset.mem_inter, hmemlo, hmemhi, Finset.notMem_empty, iff_false]
    exact fun h => (lt_asymm h.1 h.2)
  have hsame : hi.card = lo.card := by
    rw [← himage, Finset.card_image_of_injective lo hinv.injective]
  have hcount := Finset.card_union_add_card_inter lo hi
  rw [hunion, hinter, Finset.card_empty, Finset.card_univ] at hcount
  exact ⟨lo.card, by omega⟩

/-- The common hub term cancels from the high-high commutator. -/
theorem paired_budget_commutator_cancel {K : Type*} [DecidableEq K]
    (i j k l : K) (hub : ℤ)
    (h : hub + (if i = l then 1 else 0) =
         hub + (if k = j then 1 else 0)) :
    i = l ↔ k = j := by
  by_cases h1 : i = l <;> by_cases h2 : k = j <;> simp [h1,h2] at h ⊢

/-- Disjoint U-neighborhoods leave only a bounded positive-surplus budget per hub. -/
theorem paired_budget_fan_bound (t q c B R n : ℤ)
    (ht : 0 ≤ t) (hn : q-c ≤ n) (hcap : t*n+R ≤ t*q+B) :
    R ≤ t*c+B := by
  have h := mul_nonneg ht (show 0 ≤ n-(q-c) by omega)
  nlinarith only [h,hcap]

/-- Removing the active exceptional vertices gives precisely a shifted histogram. -/
theorem paired_budget_quotient_shift (t s u α : ℤ) :
    let Q := fun x : ℤ => t*(t+1)+t*u^2+(2*(x-1)-2*t^2-3*t)*u
    Q (s-α) = Q s - 2*u*α := by
  dsimp
  ring

theorem paired_budget_occupied_shift (t b u F Q K α : ℤ)
    (hb : b = t-u) :
    (b-u+1)*(F-α)+(Q-2*u*α)-t*(K-α)+u*(t-2) =
    (b-u+1)*F+Q-t*K+u*(t-2)-α := by
  subst b
  ring

theorem paired_budget_even_shift (s α k : ℤ)
    (hs : s = 2*k+1) (ha : Even α) : Odd (s-α) := by
  obtain ⟨a, ha⟩ := ha
  exact ⟨k-a, by omega⟩

end Erdos552

#print axioms Erdos552.paired_budget_arc_involution
#print axioms Erdos552.paired_budget_even_card
#print axioms Erdos552.paired_budget_commutator_cancel
#print axioms Erdos552.paired_budget_fan_bound
#print axioms Erdos552.paired_budget_quotient_shift
#print axioms Erdos552.paired_budget_occupied_shift
#print axioms Erdos552.paired_budget_even_shift
