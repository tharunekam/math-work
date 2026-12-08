import Mathlib

namespace E138Regularity.Higher
open Finset
open scoped BigOperators
open Classical

/-- A coordinate fiber for any finite product parametrization. -/
noncomputable def frequencyFiber {X Y Ω : Type*} [Fintype X] (e : Y × X ≃ Ω)
    (A : Finset Ω) (y : Y) : Finset X := by
  classical exact univ.filter (fun x => e (y,x) ∈ A)

private noncomputable def packFrequencyFibers {X Y Ω : Type*} [Fintype Ω]
    (e : Y × X ≃ Ω) (D : Y → Finset X) : Finset Ω := by
  classical exact univ.filter (fun w => (e.symm w).2 ∈ D (e.symm w).1)

private theorem fiber_of_pack {X Y Ω : Type*} [Fintype X] [Fintype Ω]
    (e : Y × X ≃ Ω) (D : Y → Finset X) (y : Y) :
    frequencyFiber e (packFrequencyFibers e D) y = D y := by
  classical
  ext x
  simp [frequencyFiber,packFrequencyFibers]

theorem frequencyFiber_subset {X Y Ω : Type*} [Fintype X] (e : Y × X ≃ Ω)
    {A B : Finset Ω} (h : A ⊆ B) (y : Y) : frequencyFiber e A y ⊆ frequencyFiber e B y := by
  classical
  intro x hx
  simp only [frequencyFiber,mem_filter,mem_univ,true_and] at hx ⊢
  exact h hx

set_option maxHeartbeats 1600000 in
theorem sum_frequency_fiber_sizes {X Y Ω : Type*} [Fintype X] [Fintype Y] [Fintype Ω]
    (e : Y × X ≃ Ω) (A : Finset Ω) :
    (∑ y, (frequencyFiber e A y).card) = A.card := by
  classical
  let F (w : Ω) : ℕ := if w ∈ A then 1 else 0
  have row (y : Y) : (∑ x : X, F (e (y,x))) = (frequencyFiber e A y).card := by
    simp [F,frequencyFiber,Finset.sum_boole]
  calc
    _ = ∑ y, ∑ x : X, F (e (y,x)) := by simp_rw [row]
    _ = ∑ pair : Y × X, F (e pair) := (Fintype.sum_prod_type (fun pair : Y × X => F (e pair))).symm
    _ = ∑ w : Ω, F w := e.sum_comp F
    _ = _ := by simp [F,Finset.sum_boole]

set_option maxHeartbeats 1600000 in
/-- A dense family can be trimmed one coordinate at a time. The selected
domain lies in the old domain, so all previous hereditary line laws survive.
Only fibers containing at least half the average occupancy are modified. -/
theorem trim_dense_coordinate {X Y Ω : Type*} [Fintype X] [Fintype Y] [Fintype Ω]
    (e : Y × X ≃ Ω) (A : Finset Ω) (P : Y → Finset X → Prop)
    {α β : ℝ} (α0 : 0 ≤ α) (β0 : 0 ≤ β) (mass : α*(Fintype.card Ω:ℝ) ≤ A.card)
    (empty : ∀ y, P y ∅)
    (trim : ∀ y, α/2*(Fintype.card X:ℝ) ≤ (frequencyFiber e A y).card →
      ∃ D ⊆ frequencyFiber e A y, P y D ∧ β*(Fintype.card X:ℝ) ≤ D.card) :
    ∃ B ⊆ A, (α/2*β)*(Fintype.card Ω:ℝ) ≤ B.card ∧ ∀ y, P y (frequencyFiber e B y) := by
  classical
  let m : ℝ := Fintype.card Y
  let q : ℝ := Fintype.card X
  have q0 : 0 ≤ q := Nat.cast_nonneg _
  have card : (Fintype.card Ω:ℝ)=m*q := by
    rw [← Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
  let good := univ.filter (fun y => α/2*q ≤ ((frequencyFiber e A y).card:ℝ))
  have bar (y : Y) : ((frequencyFiber e A y).card:ℝ) ≤ α/2*q+(if y∈good then 1 else 0)*q := by
    by_cases hy : y∈good
    · rw [if_pos hy,one_mul]
      have cap : ((frequencyFiber e A y).card:ℝ) ≤ q := by
        dsimp only [q]
        exact_mod_cast Finset.card_le_univ (frequencyFiber e A y)
      exact cap.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) q0))
    · rw [if_neg hy,zero_mul,add_zero]
      exact le_of_lt (lt_of_not_ge (fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have sumA : (∑ y, ((frequencyFiber e A y).card:ℝ))=(A.card:ℝ) := by
    exact_mod_cast sum_frequency_fiber_sizes e A
  have total := Finset.sum_le_sum (s:=univ) (fun y _ => bar y)
  have one : (∑ y : Y, if y∈good then (1:ℝ) else 0)=(good.card:ℝ) := by
    simp
  have marked : (∑ y : Y, (if y∈good then (1:ℝ) else 0)*q)=(good.card:ℝ)*q := by
    rw [← sum_mul,one]
  rw [sumA,sum_add_distrib,marked] at total
  simp only [sum_const,card_univ,nsmul_eq_mul] at total
  rw [card] at mass
  have goodMass : α/2*(m*q) ≤ (good.card:ℝ)*q := by
    change (A.card:ℝ) ≤ m*(α/2*q)+(good.card:ℝ)*q at total
    linarith only [mass,total]
  have chooseRow (y : Y) : ∃ D ⊆ frequencyFiber e A y, P y D ∧
      (if y∈good then 1 else 0)* (β*q) ≤ D.card := by
    by_cases hy : y∈good
    · obtain ⟨D,sub,law,len⟩ := trim y (mem_filter.mp hy).2
      exact ⟨D,sub,law,by simpa only [if_pos hy,one_mul] using len⟩
    · exact ⟨∅,empty_subset _,empty y,by simp [hy]⟩
  choose D sub laws sizes using chooseRow
  let B := packFrequencyFibers e D
  have inside : B ⊆ A := by
    intro w hw
    have mem : (e.symm w).2 ∈ D (e.symm w).1 := (mem_filter.mp hw).2
    have fm := sub (e.symm w).1 mem
    simpa [frequencyFiber] using fm
  have bw (y : Y) : frequencyFiber e B y=D y := fiber_of_pack e D y
  have sumB : (∑ y, ((D y).card:ℝ))=(B.card:ℝ) := by
    have h := sum_frequency_fiber_sizes e B
    simp only [bw] at h
    exact_mod_cast h
  have selected := Finset.sum_le_sum (s:=univ) (fun y _ => sizes y)
  rw [← sum_mul,one,sumB] at selected
  refine ⟨B,inside,?_,fun y => by rw [bw]; exact laws y⟩
  rw [card]
  calc
    _ = β*(α/2*(m*q)) := by ring
    _ ≤ β*((good.card:ℝ)*q) := mul_le_mul_of_nonneg_left goodMass β0
    _ = (good.card:ℝ)*(β*q) := by ring
    _ ≤ _ := selected

end E138Regularity.Higher
