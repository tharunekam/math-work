import FleetHelpers.TournamentPattern
import FleetHelpers.SimplexStationarity
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.FunProp

noncomputable section
namespace FleetHelpers.TournamentPattern
open scoped BigOperators
variable {I : Type*} [Fintype I]

omit [Fintype I] in
theorem entries_le_one (r : I → I → Prop) (i j k : I) : entries r i j k ≤ 1 := by
  classical
  by_cases h : allowed r i j k <;> simp [entries,flag,h]

omit [Fintype I] in
theorem cap_entry (r : I → I → Prop) (asym : ∀ {i j}, r i j → ¬r j i)
    (total : ∀ {i j}, i≠j → r i j ∨ r j i) (i j k : I) :
    entries r i j k ≤
      (1-flag (i=j))*(1-flag (i=k)) - flag (r i j)*flag (r i k) +
      flag (i=j)*flag (r i k) + flag (r i j)*flag (i=k) := by
  classical
  have irr : ¬ r i i := fun h => asym h h
  by_cases hj : i=j
  · subst j
    by_cases hk : i=k
    · subst k
      simp [entries,allowed,flag,irr]
    by_cases ho : r i k
    · simpa [flag,irr,ho,hk] using entries_le_one r i i k
    · have rev := (total hk).resolve_left ho
      have bad : ¬ allowed r i i k := fun h => h.2.2.2 ⟨rev,rev⟩
      simp [entries,flag,bad,irr,hk,ho]
  by_cases hk : i=k
  · subst k
    by_cases ho : r i j
    · simpa [flag,irr,ho,hj] using entries_le_one r i j i
    · have rev := (total hj).resolve_left ho
      have bad : ¬ allowed r i j i := fun h => h.2.2.1 ⟨rev,rev⟩
      simp [entries,flag,bad,irr,hj,ho]
  by_cases ho : r i j
  · by_cases hp : r i k
    · have bad : ¬allowed r i j k := fun h => h.2.1 ⟨ho,hp⟩
      simp [entries,flag,bad,hj,hk,ho,hp]
    · simpa [flag,hj,hk,ho,hp] using entries_le_one r i j k
  · by_cases hp : r i k <;> simpa [flag,hj,hk,ho,hp] using entries_le_one r i j k

def massOf (x f : I → ℝ) : ℝ := ∑ j, x j*f j

def pairScore (x : I → ℝ) (G : I → I → ℝ) : ℝ := ∑ j, ∑ k, (x j*x k)*G j k

theorem pair_product (x f g : I → ℝ) :
    pairScore x (fun j k => f j*g k) = massOf x f*massOf x g := by
  unfold pairScore massOf
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem slice_le_of_cap (A : I → I → I → ℝ) (r : I → I → Prop) (x : I → ℝ)
    (nn : ∀ j, 0 ≤ x j) (mass : ∑ j, x j = 1) (i : I)
    (hcap : ∀ j k, A i j k ≤ (1-flag (i=j))*(1-flag (i=k))-
      flag (r i j)*flag (r i k)+flag (i=j)*flag (r i k)+flag (r i j)*flag (i=k)) :
    slice A x i ≤ 2*x i*outMass r x i+(1-x i-outMass r x i)^2+
      2*outMass r x i*(1-x i-outMass r x i) := by
  classical
  let u (j : I) := flag (i=j)
  let o (j : I) := flag (r i j)
  let v (j : I) := 1-u j
  have a : massOf x u = x i := by simp [massOf,u,flag,mul_ite]
  have b : massOf x o = outMass r x i := rfl
  have c : massOf x v = 1-x i := by
    change (∑ j, x j*(1-u j)) = 1-x i
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,mass]
    rw [show (∑ j, x j*u j) = x i from a]
  calc
    slice A x i ≤ pairScore x (fun j k => v j*v k-o j*o k+u j*o k+o j*u k) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (hcap j k) (mul_nonneg (nn j) (nn k))
    _ = massOf x v*massOf x v-massOf x o*massOf x o+
        massOf x u*massOf x o+massOf x o*massOf x u := by
      rw [← pair_product,← pair_product,← pair_product,← pair_product]
      simp only [pairScore,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    _ = _ := by rw [a,b,c]; ring

theorem slice_le (r : I → I → Prop) (asym : ∀ {i j}, r i j → ¬r j i)
    (total : ∀ {i j}, i≠j → r i j ∨ r j i) (x : I → ℝ)
    (nn : ∀ j, 0 ≤ x j) (mass : ∑ j, x j = 1) (i : I) :
    slice (entries r) x i ≤ 2*x i*outMass r x i+(1-x i-outMass r x i)^2+
      2*outMass r x i*(1-x i-outMass r x i) :=
  slice_le_of_cap (entries r) r x nn mass i (cap_entry r asym total i)

theorem out_le (r : I → I → Prop) (asym : ∀ {i j}, r i j → ¬r j i)
    (x : I → ℝ) (nn : ∀ j, 0 ≤ x j) (mass : ∑ j, x j = 1) (i : I) :
    x i+outMass r x i ≤ 1 := by
  classical
  have hi : ¬r i i := fun h => asym h h
  have s : (∑ j, x j*flag (i=j)) = x i := by simp [flag,mul_ite]
  rw [←s,outMass,←Finset.sum_add_distrib,←mass]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : i=j
  · subst j
    simp [flag,hi]
  · by_cases hh : r i j <;> simp [flag,hj,hh,nn j]

omit [Fintype I] in
theorem entries_swap12 (r : I → I → Prop) (i j k : I) : entries r i j k = entries r j i k := by
  unfold entries
  congr 1
  unfold allowed
  grind

omit [Fintype I] in
theorem entries_swap23 (r : I → I → Prop) (i j k : I) : entries r i j k = entries r i k j := by
  unfold entries
  congr 1
  unfold allowed
  grind

theorem upper (r : I → I → Prop) (asym : ∀ {i j}, r i j → ¬r j i)
    (total : ∀ {i j}, i≠j → r i j ∨ r j i)
    (x : I → ℝ) (nn : ∀ i, 0 ≤ x i) (mass : ∑ i, x i = 1) :
    score (entries r) x ≤ 5/9 := by
  classical
  have xin : x ∈ stdSimplex ℝ I := ⟨nn,mass⟩
  have cont : Continuous (score (entries r)) := by unfold score; fun_prop
  obtain ⟨y,hy,hmax⟩ := (isCompact_stdSimplex ℝ I).exists_isMaxOn ⟨x,xin⟩ cont.continuousOn
  have largest : ∀ z : I → ℝ, (∀ j, 0 ≤ z j) → (∑ j, z j)=1 →
      score (entries r) z ≤ score (entries r) y := fun z h₁ h₂ => hmax ⟨h₁,h₂⟩
  apply (hmax xin).trans
  by_cases h : ∀ i, y i ≤ 1/3
  · exact FleetHelpers.TournamentWeights.diffuse_bound y (outMass r y) _
      hy.1 hy.2 h (pair_identity r asym total y hy.2) (score_identity r asym y hy.2)
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have positive : 0 < y i := by linarith
    have station := FleetHelpers.SimplexStationarity.conditional_eq (entries r)
      (entries_swap12 r) (entries_swap23 r) y hy.1 hy.2 largest i positive
    change slice (entries r) y i = score (entries r) y at station
    apply FleetHelpers.TournamentWeights.heavy_bound hi.le (out_le r asym y hy.1 hy.2 i)
    rw [←station]
    exact slice_le r asym total y hy.1 hy.2 i

end FleetHelpers.TournamentPattern
