import OMAReductions.R_Erdos711_erdos_711_parts_i_R3_H2_R1

/-!
Reduce modular arithmetic-progression expansion to expansion for ordinary
integer progressions with the same direction set, length, and density bound.
An empty block in a sufficiently large cyclic interval permits simultaneous
lifting with no increase in the number of occupied sites.

Green and Ruzsa, On the arithmetic Kakeya conjecture of Katz and Tao, §3,
use a related folding argument in the opposite direction.

Credit: @tharunekam.
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1_H2_R1

/-- Ordinary finite progressions of distinct directions expand at the given
power budget. Translating a finite integer configuration allows natural sites. -/
def H1 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ N : ℕ, ∀ n ≥ N, ∃ k b : ℕ,
    0 < k ∧ 0 < b ∧ (n*k*b+1)^j ≤ n^(j+1) ∧
    ∀ (D : Finset (Fin n)) (A : Finset ℕ),
      (∀ i ∈ D, ∃ a : ℕ, ∀ t : ℕ, t < k → a+t*(i.val+1) ∈ A) →
      D.card ≤ b*A.card

/-- Cutting immediately after an empty block of width B gives every occupied
site B−1 free slots before the new right endpoint. -/
private theorem clearance {p B i z : ℕ} (hB : 0 < B)
    (hc : (i+1)*B ≤ p) (hz : z < p) (empty : z/B ≠ i) :
    (z+(p-(i+1)*B))%p + (B-1) < p := by
  have split : (i+1)*B = i*B+B := by simp [Nat.add_mul]
  by_cases before : z < (i+1)*B
  · have hdiv : z/B < i+1 := (Nat.div_lt_iff_lt_mul hB).2 before
    have low : z < i*B := (Nat.div_lt_iff_lt_mul hB).1 (by omega)
    have hsmall : z+(p-(i+1)*B) < p := by omega
    rw [Nat.mod_eq_of_lt hsmall]
    omega
  · have heq : z+(p-(i+1)*B) = (z-(i+1)*B)+p := by omega
    have hsmall : z-(i+1)*B < p := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hsmall]
    omega

private theorem lift_term {p a r u : ℕ} (h : (a%p+r)%p+u < p) :
    ((a+u)%p+r)%p = (a%p+r)%p+u := by
  calc
    ((a+u)%p+r)%p = ((a+u)+r)%p := Nat.mod_add_mod _ _ _
    _ = ((a+r)+u)%p := by rw [Nat.add_right_comm a u r]
    _ = ((a%p+r)%p+u)%p := by simp only [Nat.mod_add_mod]
    _ = (a%p+r)%p+u := Nat.mod_eq_of_lt h

theorem main : H1 → OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1.H2 := by
  classical
  intro integer j hj
  obtain ⟨N, quantitative⟩ := integer j hj
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨k, b, hk, hb, budget, expansion⟩ := quantitative n hn
  let B := n*k+1
  let p := (n+1)*B
  have hB : 0 < B := Nat.succ_pos _
  have hnp : n < p := calc
    n < n+1 := Nat.lt_succ_self _
    _ = (n+1)*1 := by simp
    _ ≤ p := Nat.mul_le_mul_left _ hB
  refine ⟨p, k, b, hnp, hk, hb, budget, ?_⟩
  intro D A bounded progressions
  by_contra bad
  have hD : D.card ≤ n := by simpa using (Finset.card_le_univ D)
  have hA : A.card ≤ b*A.card := by
    simpa only [Nat.one_mul] using (Nat.mul_le_mul_right A.card hb)
  have small : A.card ≤ n := by omega
  let occupied := A.image (fun z => z/B)
  have occCard : occupied.card ≤ A.card := Finset.card_image_le
  have missing : ∃ i ∈ Finset.range (n+1), i ∉ occupied := by
    by_contra none
    have inclusion : Finset.range (n+1) ⊆ occupied := by
      intro i hi
      by_contra absent
      exact none ⟨i, hi, absent⟩
    have h := Finset.card_le_card inclusion
    rw [Finset.card_range] at h
    omega
  obtain ⟨i, hi, empty⟩ := missing
  have hi' := Finset.mem_range.mp hi
  have hc : (i+1)*B ≤ p := Nat.mul_le_mul_right B (by omega : i+1≤n+1)
  let r := p-(i+1)*B
  let lift (z : ℕ) := (z+r)%p
  let U := A.image lift
  have space : ∀ z ∈ A, lift z+n*k < p := by
    intro z hz
    have skip : z/B ≠ i := by
      intro eq
      exact empty (Finset.mem_image.mpr ⟨z, hz, eq⟩)
    have free := clearance hB hc (bounded z hz) skip
    simpa only [lift, r, B, Nat.add_sub_cancel] using free
  have rows : ∀ d ∈ D, ∃ a : ℕ, ∀ t : ℕ, t < k → a+t*(d.val+1) ∈ U := by
    intro d hd
    obtain ⟨a, ha⟩ := progressions d hd
    have first : a%p ∈ A := by simpa only [Nat.zero_mul, Nat.add_zero] using ha 0 hk
    refine ⟨lift (a%p), ?_⟩
    intro t ht
    have off : t*(d.val+1) ≤ n*k := calc
      t*(d.val+1) ≤ k*n := Nat.mul_le_mul (Nat.le_of_lt ht) d.isLt
      _ = n*k := Nat.mul_comm _ _
    have clear := space (a%p) first
    have fits : (a%p+r)%p+t*(d.val+1) < p :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left off _) clear
    exact Finset.mem_image.mpr ⟨(a+t*(d.val+1))%p, ha t ht, lift_term fits⟩
  have size : U.card ≤ A.card := Finset.card_image_le
  exact bad ((expansion D U rows).trans (Nat.mul_le_mul_left b size))

end OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1_H2_R1
