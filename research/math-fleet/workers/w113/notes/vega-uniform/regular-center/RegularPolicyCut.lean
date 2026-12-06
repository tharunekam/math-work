import RegularPolicyData
import RegularEdgeBound
import BoxPolicy

open scoped BigOperators
namespace VegaRegularPacking.Physical
open VegaC00Primitive VegaRegularCenter

noncomputable section

def fullR (F : Finset V) (i : V) : ℝ := selected F i
def point (p : V) (a : ℝ) (i : V) : ℝ := if i = p then a else 0
def degree (p : V) (x : V → ℝ) : ℝ := ∑ j : V, if A p j then x j else 0
abbrev B := VegaTransport.form A

theorem degree_full (F : Finset V) (p : V) :
    degree p (fullR F) = (neighbors F p : ℝ) := by
  unfold degree neighbors
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : A p j <;> simp [h,fullR]

theorem sum_full (F : Finset V) : (∑ i : V, fullR F i) = (total F : ℝ) := by
  simp [total,fullR,Nat.cast_sum]

theorem sum_cap (F : Finset V) : (∑ i ∈ F, (q i : ℝ)) = (total F : ℝ) := by
  rw [← sum_full]
  calc
    (∑ i ∈ F, (q i : ℝ)) = ∑ i ∈ Finset.univ.filter (fun i : V => i ∈ F), (q i : ℝ) := by simp
    _ = ∑ i : V, fullR F i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j ∈ F <;> simp [fullR,selected,h]

theorem B_symm (x y : V → ℝ) : B x y = B y x := by
  unfold B VegaTransport.form
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : A j i
  · calc
      (if A j i then x j * y i else 0) = x j * y i := if_pos h
      _ = y i * x j := mul_comm _ _
      _ = (if A i j then y i * x j else 0) := (if_pos (symmetric h)).symm
  · have other : ¬ A i j := fun v => h (symmetric v)
    calc
      (if A j i then x j * y i else 0) = 0 := if_neg h
      _ = (if A i j then y i * x j else 0) := (if_neg other).symm

theorem B_rows (x y : V → ℝ) : B x y = ∑ i : V, x i * degree i y := by
  unfold B VegaTransport.form degree
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : A i j <;> simp [h]

theorem B_point (p : V) (a : ℝ) (x : V → ℝ) : B (point p a) x = a * degree p x := by
  rw [B_rows,Finset.sum_eq_single p]
  · simp [point]
  · intro j _ h
    simp [point,h]
  · simp

theorem degree_point (p : V) (a : ℝ) : degree p (point p a) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases eq : j=p
  · subst j
    simp [loopless]
  · simp [point,eq]

theorem energy_update (F : Finset V) (p : V) (a : ℝ) :
    B (fullR F + point p a) (fullR F + point p a) =
      B (fullR F) (fullR F) + 2*a*(neighbors F p : ℝ) := by
  have expansion : B (fullR F + point p a) (fullR F + point p a) =
      B (fullR F) (fullR F) + B (fullR F) (point p a) +
      B (point p a) (fullR F) + B (point p a) (point p a) :=
    VegaTransport.form_expand A (fullR F) (point p a)
  rw [expansion, B_symm (fullR F) (point p a)]
  simp only [B_point,degree_point,degree_full]
  ring

theorem full_insert (F : Finset V) (p : V) (hp : p ∉ F) :
    fullR (insert p F) = fullR F + point p (q p) := by
  funext i
  by_cases e : i=p
  · subst i
    simp [fullR,selected,point,hp]
  · simp [fullR,selected,point,e]

theorem sum_insert_cap (F : Finset V) (p : V) (hp : p ∉ F) :
    (total (insert p F) : ℝ) = (total F : ℝ) + (q p : ℝ) := by
  rw [← sum_cap,← sum_cap,Finset.sum_insert hp,add_comm]

theorem neighbor_insert_at (F : Finset V) (p : V) :
    neighbors (insert p F) p = neighbors F p := by
  unfold neighbors
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j=p
  · subst j
    simp [loopless]
  · simp [selected,e]

theorem binary_crossing (F : Finset V) :
    (crossing F : ℝ) = 12*(total F : ℝ) - B (fullR F) (fullR F) := by
  rw [← sum_full,B_rows,Finset.mul_sum,← Finset.sum_sub_distrib]
  unfold crossing
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [degree_full]
  have h := neighbors_le F i
  simp only [Nat.cast_mul,Nat.cast_sub h,Nat.cast_ofNat,fullR]
  ring

def slope (F : Finset V) (p : V) : ℝ := 12 - 2*(neighbors F p : ℝ)
def remMass (F : Finset V) : ℝ := 35/2-(total F : ℝ)

theorem chord (F : Finset V) (p : V) (hp : p ∉ F) :
    (crossing (insert p F) : ℝ) = (crossing F : ℝ)+(q p : ℝ)*slope F p := by
  rw [binary_crossing (insert p F),binary_crossing F,sum_insert_cap F p hp,full_insert F p hp,
      energy_update]
  unfold slope
  ring

theorem continuous_cut (F : Finset V) (p : V) (hp : p ∉ F)
    (h0 : 0 ≤ remMass F) (hq : remMass F ≤ (q p : ℝ)) :
    (crossing F : ℝ) + remMass F*slope F p ≤ 166 := by
  have lower : (crossing F : ℝ) ≤ 166 ∨
      (crossing F = 168 ∧ remMass F = 1/2 ∧ slope F p ≤ -4) := by
    rcases cut_cases F with small | ⟨value,⟨mass,order⟩ | ⟨mass,_⟩⟩
    · exact Or.inl (by exact_mod_cast small)
    · right
      refine ⟨value,by norm_num [remMass,mass],?_⟩
      have h : (16:ℝ) ≤ 2*(neighbors F p : ℝ) := by exact_mod_cast order p hp
      unfold slope
      linarith
    · norm_num [remMass,mass] at h0
  have upper : (crossing (insert p F) : ℝ) ≤ 166 ∨
      (crossing (insert p F) = 168 ∧ (q p : ℝ)-remMass F = 1/2 ∧ 4 ≤ slope F p) := by
    have diff : (q p : ℝ)-remMass F = (total (insert p F) : ℝ)-35/2 := by
      rw [sum_insert_cap F p hp]
      unfold remMass
      ring
    rcases cut_cases (insert p F) with small | ⟨value,⟨mass,_⟩ | ⟨mass,order⟩⟩
    · exact Or.inl (by exact_mod_cast small)
    · have nonneg : 0 ≤ (q p : ℝ)-remMass F := sub_nonneg.mpr hq
      rw [diff,mass] at nonneg
      norm_num at nonneg
    · right
      refine ⟨value,by rw [diff,mass]; norm_num,?_⟩
      have z := order p (Finset.mem_insert_self p F)
      rw [neighbor_insert_at] at z
      have h : 2*(neighbors F p : ℝ) ≤ 8 := by exact_mod_cast z
      unfold slope
      linarith
  apply balanced_edge_bound _ _ _ _ _ h0 hq (chord F p hp)
  · rcases lower with a | ⟨b,c,d⟩
    · exact Or.inl a
    · exact Or.inr ⟨by exact_mod_cast b,c,d⟩
  · rcases upper with a | ⟨b,c,d⟩
    · exact Or.inl a
    · exact Or.inr ⟨by exact_mod_cast b,c,d⟩

theorem policy_vec (F : Finset V) (p : V) (hp : p ∉ F) :
    VegaBox.policy (fun i : V => (q i : ℝ)) (35/2) p F =
      fullR F + point p (remMass F) := by
  funext i
  by_cases e : i=p
  · subst i
    simp [VegaBox.policy,fullR,selected,point,remMass,hp,sum_cap]
  · by_cases hi : i ∈ F <;> simp [VegaBox.policy,fullR,selected,point,e,hi]

theorem flat_units_lower (s : V → ℝ)
    (box : ∀ i, 0 ≤ s i ∧ s i ≤ (q i : ℝ)) (mass : (∑ i,s i) = 35/2) :
    44 ≤ B s s := by
  obtain ⟨p,F,hp,_,h0,hq,_,_,he⟩ :=
    VegaBox.exists_policy_no_larger graph (fun i : V => (q i : ℝ)) s (35/2) box mass
  rw [sum_cap] at h0 hq
  have hc := continuous_cut F p hp h0 hq
  change B (VegaBox.policy _ _ p F) (VegaBox.policy _ _ p F) ≤ B s s at he
  rw [policy_vec F p hp,energy_update] at he
  rw [binary_crossing] at hc
  simp only [remMass,slope] at hc he
  nlinarith only [hc,he]

end
end VegaRegularPacking.Physical
#print axioms VegaRegularPacking.Physical.chord
#print axioms VegaRegularPacking.Physical.continuous_cut
#print axioms VegaRegularPacking.Physical.flat_units_lower
