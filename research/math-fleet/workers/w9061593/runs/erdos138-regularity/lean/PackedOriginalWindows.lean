import CubicInverseCore

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- Each possible grid start occurs equally often under translated grids.
Taking the maximizing shift preserves the actual total score on disjoint blocks. -/
theorem some_grid_retains_total_score {G I : Type*} [Fintype G] [Nonempty G]
    (J : Finset I) (shift : I → Equiv.Perm G) (score : G → ℝ) :
    ∃ b : G, (J.card:ℝ)*(∑ x,score x) ≤
      (Fintype.card G:ℝ)*(∑ j ∈ J,score (shift j b)) := by
  classical
  let v : G → ℝ := fun b => ∑ j ∈ J,score (shift j b)
  obtain ⟨b,_,largest⟩ := Finset.exists_max_image (univ : Finset G) v univ_nonempty
  refine ⟨b,?_⟩
  have double : (∑ x:G,v x)=(J.card:ℝ)*(∑ x,score x) := by
    calc
      _ = ∑ j ∈ J, ∑ x:G,score (shift j x) := by unfold v;rw [Finset.sum_comm]
      _ = ∑ _j ∈ J, ∑ x:G,score x :=
        Finset.sum_congr rfl (fun j _ => Equiv.sum_comp (shift j) score)
      _ = _ := by simp
  calc
    _ = ∑ x:G,v x := double.symm
    _ ≤ ∑ _x:G,v b := Finset.sum_le_sum (fun x hx => largest x hx)
    _ = _ := by simp [v]

/-- Ordinary starting indices of different equal length grid blocks cannot
overlap; after restriction to fewer than p indices a cyclic prime orbit is injective. -/
theorem short_grid_index_unique (K i j n m : ℕ) (hn : n<K) (hm : m<K)
    (same : i*K+n=j*K+m) : i=j ∧ n=m := by
  have earlier (a b t u : ℕ) (lt : a<b) (ht : t<K) : a*K+t < b*K+u := by
    calc
      a*K+t < a*K+K := Nat.add_lt_add_left ht _
      _ = (a+1)*K := (Nat.succ_mul _ _).symm
      _ ≤ b*K := Nat.mul_le_mul_right _ lt
      _ ≤ b*K+u := Nat.le_add_right _ _
  have h : i=j := by
    rcases lt_trichotomy i j with small | identical | big
    · exact False.elim ((ne_of_lt (earlier i j n m small hn)) same)
    · exact identical
    · exact False.elim ((ne_of_lt (earlier j i m n big hm)) same.symm)
  subst j
  exact ⟨rfl,Nat.add_left_cancel same⟩

/-- A complete partition of the original empirical balanced indicator has
one half of its total absolute discrepancy on positive discrepancies. -/
theorem positive_half_total_discrepancy {I : Type*} (T : Finset I) (v : I → ℝ)
    (balanced : ∑ i ∈ T,v i=0) :
    ∑ i ∈ T,|v i|=2*∑ i ∈ T,max (v i) 0 := by
  have split (x : ℝ) : |x|=2*max x 0-x := by
    by_cases h : 0≤x
    · rw [abs_of_nonneg h, max_eq_left h];ring
    · have hn : x≤0 := le_of_not_ge h
      rw [abs_of_nonpos hn,max_eq_right hn];ring
  simp_rw [split]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,balanced,sub_zero]

end E138Regularity.Higher
