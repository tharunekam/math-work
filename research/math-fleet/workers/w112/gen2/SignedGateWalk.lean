import Mathlib

/-! A finite antipodal signing walk on a physical row with distinct gates.
Each move may affect many vertices of the original complex at one gate.
Only incidences of the chosen row are required to have distinct gates. -/
namespace W112.SignedGateWalk

variable {I G : Type*} [Fintype I]

def score (gate : I → G) (weight : I → ℤ) (x : G → ℤ) : ℤ :=
  ∑ i, weight i * x (gate i)

omit [Fintype I] in
private theorem parity_sum (u : I → ℤ) (hu : ∀ i, u i = 1 ∨ u i = -1) (s : Finset I) :
    ∃ k : ℤ, ∑ i ∈ s, u i = (s.card : ℤ) + 2*k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨k,hk⟩ := ih
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, hk]
    rcases hu i with pos | neg
    · exact ⟨k,by omega⟩
    · exact ⟨k-1,by omega⟩

theorem odd_score_ne_zero (gate : I → G) (weight : I → ℤ) (x : G → ℤ)
    (hw : ∀ i, weight i = 1 ∨ weight i = -1) (hx : ∀ g, x g = 1 ∨ x g = -1)
    (odd : Fintype.card I % 2 = 1) : score gate weight x ≠ 0 := by
  have unit (i : I) : weight i * x (gate i) = 1 ∨ weight i * x (gate i) = -1 := by
    rcases hw i with h | h <;> rcases hx (gate i) with t | t <;> simp [h,t]
  obtain ⟨k,hk⟩ := parity_sum (fun i => weight i * x (gate i)) unit Finset.univ
  simp only [Finset.card_univ] at hk
  change (∑ i, weight i * x (gate i)) ≠ 0
  omega

theorem step_bounds (gate : I → G) (inj : Function.Injective gate) (weight : I → ℤ)
    (hw : ∀ i, weight i = 1 ∨ weight i = -1) (x y : G → ℤ)
    (hx : ∀ g, x g = 1 ∨ x g = -1) (hy : ∀ g, y g = 1 ∨ y g = -1)
    (g : G) (agree : ∀ v, v ≠ g → y v = x v) :
    -2 ≤ score gate weight y - score gate weight x ∧
      score gate weight y - score gate weight x ≤ 2 := by
  classical
  unfold score
  rw [←Finset.sum_sub_distrib]
  by_cases hit : ∃ i, gate i = g
  · obtain ⟨j,hj⟩ := hit
    have eq : (∑ i, (weight i * y (gate i) - weight i * x (gate i))) =
        weight j * y (gate j) - weight j * x (gate j) := by
      apply Finset.sum_eq_single j
      · intro b _ hb
        rw [agree (gate b) (fun he => hb (inj (he.trans hj.symm))),sub_self]
      · simp
    rw [eq]
    rcases hw j with w | w <;> rcases hx (gate j) with a | a <;>
      rcases hy (gate j) with b | b <;> norm_num [w,a,b]
  · have eq (i : I) : weight i * y (gate i) - weight i * x (gate i) = 0 := by
      rw [agree (gate i) (fun he => hit ⟨i,he⟩),sub_self]
    simp [eq]

private theorem crossing (f : ℕ → ℤ) (N : ℕ) (start : 0 < f 0) (finish : f N < 0)
    (nz : ∀ i ≤ N, f i ≠ 0) (step : ∀ i < N, -2 ≤ f (i+1) - f i) :
    ∃ i ≤ N, f i = 1 := by
  have aux : ∀ n ≤ N, f n < 0 → ∃ i ≤ n, f i = 1 := by
    intro n
    induction n with
    | zero =>
      intro _ h
      omega
    | succ n ih =>
      intro hn hneg
      by_cases prev : f n < 0
      · obtain ⟨i,hi,one⟩ := ih (by omega) prev
        exact ⟨i,by omega,one⟩
      · have nonzero := nz n (by omega)
        have small := step n (by omega)
        exact ⟨n,by omega,by omega⟩
  exact aux N (by omega) finish

theorem antipodal_score_unit (gate : I → G) (inj : Function.Injective gate) (weight : I → ℤ)
    (hw : ∀ i, weight i = 1 ∨ weight i = -1) (odd : Fintype.card I % 2 = 1)
    (walk : ℕ → G → ℤ) (N : ℕ)
    (signs : ∀ n ≤ N, ∀ g, walk n g = 1 ∨ walk n g = -1)
    (moves : ∀ n < N, ∃ g, ∀ v, v ≠ g → walk (n+1) v = walk n v)
    (ends : ∀ g, walk N g = -walk 0 g) :
    ∃ n ≤ N, score gate weight (walk n) = 1 ∨ score gate weight (walk n) = -1 := by
  let f (n : ℕ) := score gate weight (walk n)
  have opposite : f N = -f 0 := by simp [f,score,ends,mul_neg,Finset.sum_neg_distrib]
  have hz (n : ℕ) (hn : n ≤ N) : f n ≠ 0 := odd_score_ne_zero gate weight _ hw (signs n hn) odd
  have changeBound (n : ℕ) (hn : n < N) :
      -2 ≤ f (n+1)-f n ∧ f (n+1)-f n ≤ 2 := by
    obtain ⟨g,agree⟩ := moves n hn
    exact step_bounds gate inj weight hw _ _ (signs n (by omega)) (signs (n+1) (by omega)) g agree
  by_cases pos : 0 < f 0
  · obtain ⟨n,hn,one⟩ := crossing f N pos (by omega) hz (fun i hi => (changeBound i hi).1)
    exact ⟨n,hn,Or.inl one⟩
  · have init := hz 0 (by omega)
    have start : 0 < -f 0 := by omega
    have finish : -f N < 0 := by omega
    have step (i : ℕ) (hi : i < N) : -2 ≤ -f (i+1) - -f i := by
      have h := (changeBound i hi).2
      omega
    obtain ⟨n,hn,one⟩ := crossing (fun i => -f i) N start finish (fun i hi => neg_ne_zero.mpr (hz i hi)) step
    change -f n = 1 at one
    exact ⟨n,hn,Or.inr (show f n = -1 by omega)⟩


/-- On an antipodal integer walk with jumps bounded by twice M, some observed
value has absolute value at most M. -/
theorem bounded_crossing (f : ℕ → ℤ) (N : ℕ) (M : ℤ) (nonneg : 0 ≤ M)
    (ends : f N = -f 0)
    (jumps : ∀ i < N, -(2*M) ≤ f (i+1)-f i ∧ f (i+1)-f i ≤ 2*M) :
    ∃ i ≤ N, -M ≤ f i ∧ f i ≤ M := by
  by_contra no
  have outside (i : ℕ) (hi : i ≤ N) : f i < -M ∨ M < f i := by
    by_contra bad
    push Not at bad
    exact no ⟨i,hi,by omega,by omega⟩
  have same : ∀ i ≤ N, (M < f i ↔ M < f 0) := by
    intro i
    induction i with
    | zero => intro _; exact Iff.rfl
    | succ i ih =>
      intro hi
      have old := ih (by omega)
      have prev := outside i (by omega)
      have curr := outside (i+1) hi
      have bound := jumps i (by omega)
      omega
  have last := same N (by omega)
  have initial := outside 0 (by omega)
  omega

private theorem score_parity [Fintype G] (c : G → ℤ) (x : G → ℤ)
    (hx : ∀ g, x g = 1 ∨ x g = -1) :
    ∃ z : ℤ, score id c x = (∑ g, c g) + 2*z := by
  classical
  refine ⟨∑ g, if x g = -1 then -c g else 0,?_⟩
  have h (g : G) : c g * x g = c g + 2*(if x g = -1 then -c g else 0) := by
    rcases hx g with a | a
    · simp [a]
    · rw [a]
      norm_num
      ring
  unfold score
  simp only [id_eq,h,Finset.sum_add_distrib,Finset.mul_sum]

private theorem aggregate_change [Fintype G] (c : G → ℤ) (M : ℤ)
    (hc : ∀ g, -M ≤ c g ∧ c g ≤ M) (x y : G → ℤ)
    (hx : ∀ g, x g = 1 ∨ x g = -1) (hy : ∀ g, y g = 1 ∨ y g = -1)
    (g : G) (agree : ∀ v, v ≠ g → y v = x v) :
    -(2*M) ≤ score id c y - score id c x ∧ score id c y - score id c x ≤ 2*M := by
  classical
  unfold score
  simp only [id_eq,←Finset.sum_sub_distrib]
  have eq : (∑ i, (c i * y i - c i * x i)) = c g * y g - c g * x g := by
    apply Finset.sum_eq_single g
    · intro j _ hj
      rw [agree j hj,sub_self]
    · simp
  rw [eq]
  have bound := hc g
  rcases hx g with a | a <;> rcases hy g with b | b <;>
    simp only [a,b,mul_one,mul_neg,sub_neg_eq_add] <;> omega

/-- Gates may now carry any aggregate integer coefficient of absolute value
at most two. An odd aggregate row still has an actual unit evaluation. -/
theorem two_per_gate_unit [Fintype G] (c : G → ℤ) (hc : ∀ g, -2 ≤ c g ∧ c g ≤ 2)
    (odd : ∃ z : ℤ, (∑ g, c g) = 2*z+1) (walk : ℕ → G → ℤ) (N : ℕ)
    (signs : ∀ n ≤ N, ∀ g, walk n g = 1 ∨ walk n g = -1)
    (moves : ∀ n < N, ∃ g, ∀ v, v ≠ g → walk (n+1) v = walk n v)
    (ends : ∀ g, walk N g = -walk 0 g) :
    ∃ n ≤ N, score id c (walk n) = 1 ∨ score id c (walk n) = -1 := by
  let f (n : ℕ) := score id c (walk n)
  have opp : f N = -f 0 := by simp [f,score,ends,mul_neg,Finset.sum_neg_distrib]
  have changeBound (i : ℕ) (hi : i < N) :
      -(2*(2:ℤ)) ≤ f (i+1)-f i ∧ f (i+1)-f i ≤ 2*2 := by
    obtain ⟨g,agree⟩ := moves i hi
    exact aggregate_change c 2 hc _ _ (signs i (by omega)) (signs (i+1) (by omega)) g agree
  obtain ⟨n,hn,lower,upper⟩ := bounded_crossing f N 2 (by norm_num) opp changeBound
  obtain ⟨a,ha⟩ := odd
  obtain ⟨z,hz⟩ := score_parity c (walk n) (signs n hn)
  change -2 ≤ score id c (walk n) at lower
  change score id c (walk n) ≤ 2 at upper
  exact ⟨n,hn,by omega⟩

end W112.SignedGateWalk
