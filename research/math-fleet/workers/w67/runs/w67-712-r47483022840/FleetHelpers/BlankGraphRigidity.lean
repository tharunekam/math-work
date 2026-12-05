import FleetHelpers.IncompleteTournament

namespace FleetHelpers.BlankGraphRigidity

open Finset

variable {I : Type*} [Fintype I]

def excess (s : ℝ) : ℝ := max (s-1) 0

def deficit (s : ℝ) : ℝ := max (1-s) 0

def neighbours (b : I → I → Bool) (z : I → ℝ) (i : I) : ℝ :=
  ∑ j, if b i j then z j else 0

private theorem excess_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    excess s+excess t ≤ excess (s+t) := by
  unfold excess
  by_cases a : s ≤ 1
  · rw [max_eq_right (sub_nonpos.mpr a),zero_add]
    exact max_le_max_right 0 (by linarith only [hs])
  · rw [max_eq_left (by linarith only [lt_of_not_ge a] : 0 ≤ s-1)]
    by_cases q : t ≤ 1
    · rw [max_eq_right (sub_nonpos.mpr q),add_zero]
      exact le_trans (by linarith only [ht] : s-1 ≤ s+t-1) (le_max_left _ _)
    · rw [max_eq_left (by linarith only [lt_of_not_ge q] : 0 ≤ t-1)]
      exact le_trans (by linarith only : s-1+(t-1) ≤ s+t-1) (le_max_left _ _)

omit [Fintype I] in
private theorem excess_sum (s : Finset I) (z : I → ℝ) (nn : ∀ i, 0 ≤ z i) :
    (∑ i ∈ s, excess (z i)) ≤ excess (∑ i ∈ s,z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [excess]
  | @insert i s mem ih =>
    rw [sum_insert mem,sum_insert mem]
    exact le_trans (add_le_add_right ih _) (excess_add (nn i) (sum_nonneg fun j _ => nn j))

private theorem incident_excess (b : I → I → Bool) (z : I → ℝ) (nn : ∀ i, 0 ≤ z i)
    (i : I) (eqn : z i+3*neighbours b z i = 4) :
    3*neighbours b (fun j => excess (z j)) i ≤ deficit (z i) := by
  let f (j : I) : ℝ := if b i j then z j else 0
  have fn (j : I) : 0 ≤ f j := by dsimp only [f]; split <;> simp_all
  have each (j : I) : excess (f j) = if b i j then excess (z j) else 0 := by
    cases q : b i j <;> simp [q,f,excess]
  have bound := excess_sum univ f fn
  simp only [each] at bound
  change neighbours b (fun j => excess (z j)) i ≤ excess (neighbours b z i) at bound
  change neighbours b (fun j => excess (z j)) i ≤ max (neighbours b z i-1) 0 at bound
  unfold deficit
  by_cases small : z i ≤ 1
  · have pos : 0 ≤ neighbours b z i-1 := by linarith only [small,eqn]
    rw [max_eq_left pos] at bound
    rw [max_eq_left (sub_nonneg.mpr small)]
    linarith only [bound,eqn]
  · have neg : neighbours b z i-1 ≤ 0 := by linarith only [lt_of_not_ge small,eqn]
    rw [max_eq_right neg] at bound
    rw [max_eq_right (sub_nonpos.mpr (le_of_lt (lt_of_not_ge small)))]
    linarith only [bound]

private theorem flow (b : I → I → Bool) (symm : ∀ i j, b i j = b j i) (v z : I → ℝ) :
    (∑ i, v i*(3*neighbours b z i)) = ∑ j, z j*(3*neighbours b v j) := by
  simp only [neighbours,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [← symm i j]
  cases b i j <;> simp [mul_left_comm,mul_comm]

private theorem balance_point (s : ℝ) :
    s*deficit s-s*excess s = s-s^2 := by
  unfold deficit excess
  rcases le_total s 1 with h | h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring

/-- For an arbitrary symmetric omitted-pair graph, these equations force
every positive rescaled weight to be one. There is no bound on the size
of the index type. -/
theorem all_one (b : I → I → Bool) (symm : ∀ i j, b i j = b j i) (z : I → ℝ)
    (pos : ∀ i, 0 < z i) (small : ∀ i, z i < 2)
    (tight : ∀ i, z i+3*neighbours b z i = 4)
    (moments : (∑ i,z i^2) = ∑ i,z i) : ∀ i, z i=1 := by
  have nn (i : I) := (pos i).le
  have equal : (∑ i,z i*deficit (z i)) = ∑ i,z i*excess (z i) := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    simp only [balance_point,sum_sub_distrib,moments,sub_self]
  have incoming : (∑ i, z i*(3*neighbours b (fun j => excess (z j)) i)) ≤
      ∑ i,z i*deficit (z i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (incident_excess b z nn i (tight i)) (nn i)
  rw [← flow b symm (fun i => excess (z i)) z,equal] at incoming
  have gap : (∑ i,(4-2*z i)*excess (z i)) ≤ 0 := calc
    _ = (∑ i,excess (z i)*(3*neighbours b z i)) - ∑ i,z i*excess (z i) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      have rest : 3*neighbours b z i = 4-z i := by linarith only [tight i]
      rw [rest]
      ring
    _ ≤ 0 := sub_nonpos.mpr incoming
  have gn (i : I) : 0 ≤ (4-2*z i)*excess (z i) :=
    mul_nonneg (by linarith only [small i]) (le_max_right _ _)
  have cap (i : I) : z i ≤ 1 := by
    by_contra! bad
    have each := single_le_sum (f := fun j => (4-2*z j)*excess (z j)) (fun j _ => gn j) (mem_univ i)
    have epos : 0 < excess (z i) := lt_of_lt_of_le (sub_pos.mpr bad) (le_max_left _ _)
    exact (not_lt_of_ge (le_trans each gap)) (mul_pos (by linarith only [small i]) epos)
  have en (i : I) : 0 ≤ z i*(1-z i) := mul_nonneg (nn i) (sub_nonneg.mpr (cap i))
  have ezero : (∑ i,z i*(1-z i)) = 0 := calc
    _ = ∑ i,(z i-z i^2) := sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [sum_sub_distrib,moments,sub_self]
  intro i
  have each := single_le_sum (f := fun j => z j*(1-z j)) (fun j _ => en j) (mem_univ i)
  rw [ezero] at each
  have zero := (mul_eq_zero.mp (le_antisymm each (en i))).resolve_left (pos i).ne'
  linarith only [zero]

#print axioms all_one
end FleetHelpers.BlankGraphRigidity
