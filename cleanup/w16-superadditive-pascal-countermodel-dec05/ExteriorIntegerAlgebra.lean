import Mathlib

namespace Erdos77ExteriorInteger

theorem ordered_pair_tangent (x j : ℤ) :
    2*j*x - j*(j+1) ≤ x*(x-1) := by
  by_cases h : x ≤ j
  · have ha : x-j ≤ 0 := by omega
    have hb : x-j-1 ≤ 0 := by omega
    have hp : 0 ≤ (x-j)*(x-j-1) := mul_nonneg_of_nonpos_of_nonpos ha hb
    nlinarith only [hp]
  · have ha : 0 ≤ x-j := by omega
    have hb : 0 ≤ x-j-1 := by omega
    have hp : 0 ≤ (x-j)*(x-j-1) := mul_nonneg ha hb
    nlinarith only [hp]

theorem exterior_discrete_bound (h : ℕ) (x : Fin h → ℤ) (j L C : ℤ)
    (hj : 0 ≤ j) (hX : L ≤ ∑ v, x v)
    (hC : (∑ v, x v*(x v-1)) ≤ C) :
    2*j*L - (h : ℤ)*j*(j+1) ≤ C := by
  classical
  have ht : (∑ v : Fin h, (2*j*x v-j*(j+1))) ≤
      ∑ v : Fin h, x v*(x v-1) :=
    Finset.sum_le_sum fun v _ => ordered_pair_tangent (x v) j
  have hsum : (∑ v : Fin h, (2*j*x v-j*(j+1))) =
      2*j*(∑ v, x v) - (h : ℤ)*j*(j+1) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [mul_assoc]
  rw [hsum] at ht
  have hmul : 2*j*L ≤ 2*j*(∑ v, x v) :=
    mul_le_mul_of_nonneg_left hX (by omega)
  linarith only [hmul, ht, hC]

theorem no_fourteen_vertex_profile (x : Fin 14 → ℤ)
    (hX : 45 ≤ ∑ v, x v)
    (hC : (∑ v, x v*(x v-1)) ≤ 100) : False := by
  have h := exterior_discrete_bound 14 x 3 45 100 (by norm_num) hX hC
  norm_num at h

def PairComplete {V : Type*} (B : V → V → Prop) (T : Finset V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → B x y

theorem common_pin_family {V : Type*} [DecidableEq V]
    (B : V → V → Prop) (S U : Finset V) (k : ℕ)
    (hdis : Disjoint S U)
    (hforbid : ∀ T : Finset V, T.card = k+1 → ¬ PairComplete B T)
    (hpin : ∀ T : Finset V, T ⊆ U → T.card = k →
      ∃ z ∈ S, ∀ w ∈ T, B z w ∧ B w z)
    (T : Finset V) (hTU : T ⊆ U) (hcard : T.card = k) :
    ¬ PairComplete B T := by
  intro hT
  obtain ⟨z,hz,hcross⟩ := hpin T hTU hcard
  have hzT : z ∉ T := fun ht => (Finset.disjoint_left.mp hdis) hz (hTU ht)
  have hcard' : (insert z T).card = k+1 := by simp [hzT, hcard]
  apply hforbid (insert z T) hcard'
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with he | hx
  · subst x
    rcases Finset.mem_insert.mp hy with he | hy
    · exact False.elim (hxy he.symm)
    · exact (hcross y hy).1
  · rcases Finset.mem_insert.mp hy with he | hy
    · subst y
      exact (hcross x hx).2
    · exact hT x hx y hy hxy

#print axioms ordered_pair_tangent
#print axioms exterior_discrete_bound
#print axioms no_fourteen_vertex_profile
#print axioms common_pin_family

end Erdos77ExteriorInteger
