import OMAStatements.S_oeis_a353709
import Mathlib

/-!
# Three disjoint masks from a finite prefix of OEIS A353709

The Greedy-history lemmas through `submask_before` are from Air-crypto's
proposed reduction in lefttosolve2/open-math-agents PR 168358, commit
0face6fe204e7e446f12ecb4f0aab3e62b4b6917, source blob
ca1884528ed3e47a1d355d07bb71e64089987f84. `submask_index_le` strengthens
that reduction's `submask_occurs` by retaining its index bound. The two
finite-prefix cover statements below concern a bounded prefix.
-/

namespace OMA.A353709PrefixCover
open OMA.S_oeis_a353709

private theorem len (n : ℕ) : (terms n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih,Nat.add_assoc]

private theorem at_one (n : ℕ) : a n = (terms n).getD 1 0 := by
  unfold a
  rw [List.getD_reverse n (by rw [len]; omega), len]
  congr 1
  omega

private theorem at_zero (n : ℕ) : a (n+1) = (terms n).getD 0 0 := by
  rw [at_one,terms]
  rfl

private theorem at_next (n : ℕ) : a (n+2) = next (terms n) := by
  rw [at_zero (n+1),terms]
  rfl

private theorem disjoint_low {x y k : ℕ} (hx : x<2^k) (hy : 2^k ∣ y) : x &&& y = 0 := by
  have hm : (2^k - 1) &&& y = 0 := by
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_zero_of_dvd hy]
  calc x &&& y = (x &&& (2^k-1)) &&& y := by rw [Nat.and_two_pow_sub_one_of_lt_two_pow hx]
       _ = 0 := by rw [Nat.and_assoc,hm,Nat.and_zero]

private theorem candidate (l : List ℕ) :
    next l ∉ l ∧ next l &&& l.getD 0 0 = 0 ∧ next l &&& l.getD 1 0 = 0 := by
  let M := l.sum + l.getD 0 0 + l.getD 1 0 + 1
  have upper : M<2^M := Nat.lt_two_pow_self
  apply Nat.sInf_mem (s := {m : ℕ | m ∉ l ∧ m &&& l.getD 0 0 = 0 ∧ m &&& l.getD 1 0 = 0})
  refine ⟨2^M, ?_, ?_, ?_⟩
  · intro h
    have hh := List.single_le_sum (fun v (_ : v ∈ l) => Nat.zero_le v) _ h
    have : l.sum < 2^M := lt_of_le_of_lt (by dsimp [M]; omega) upper
    omega
  · rw [Nat.and_comm]
    apply disjoint_low (k := M) _ (dvd_refl _)
    dsimp [M] at upper ⊢
    omega
  · rw [Nat.and_comm]
    apply disjoint_low (k := M) _ (dvd_refl _)
    dsimp [M] at upper ⊢
    omega

private theorem mem_terms {x n : ℕ} : x ∈ terms n ↔ ∃ i < n+2, a i = x := by
  induction n with
  | zero =>
    have h0 : a 0 = 0 := rfl
    have h1 : a 1 = 1 := rfl
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨1,by decide,h1⟩
      · exact ⟨0,by decide,h0⟩
    · rintro ⟨i,hi,e⟩
      interval_cases i <;> simp_all
  | succ n ih =>
    rw [terms,List.mem_cons,ih,← at_next]
    constructor
    · rintro (rfl|⟨i,hi,rfl⟩)
      · exact ⟨n+2,by omega,rfl⟩
      · exact ⟨i,by omega,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      by_cases H : i=n+2
      · simp [H]
      · exact Or.inr ⟨i,by omega,rfl⟩

private theorem submask_before {n x y : ℕ} (hx : x = a (n+2)) (hy : y &&& x = y)
    (hne : y ≠ x) : ∃ i < n+2, a i = y := by
  apply mem_terms.mp
  by_contra hm
  have he : next (terms n) = x := (at_next n).symm.trans hx.symm
  have h := candidate (terms n)
  rw [he] at h
  have inherit {z : ℕ} (hh : x &&& z = 0) : y &&& z = 0 := by
    calc y &&& z = (y &&& x) &&& z := by rw [hy]
         _ = 0 := by rw [Nat.and_assoc,hh,Nat.and_zero]
  have lexy : x ≤ y := he ▸ (Nat.sInf_le (s := {m : ℕ | m ∉ terms n ∧
    m &&& (terms n).getD 0 0 = 0 ∧ m &&& (terms n).getD 1 0 = 0})
    ⟨hm,inherit h.2.1,inherit h.2.2⟩)
  have leyx : y ≤ x := hy ▸ (Nat.and_le_right (n := y) (m := x))
  exact hne (le_antisymm leyx lexy)

private theorem submask_index_le {i y : ℕ} (hy : y &&& a i = y) :
    ∃ j ≤ i, a j = y := by
  by_cases he : y = a i
  · exact ⟨i, le_rfl, he.symm⟩
  cases i with
  | zero =>
    change y &&& 0 = y at hy
    exact ⟨0, le_rfl, by change 0 = y; simpa using hy⟩
  | succ i =>
    cases i with
    | zero =>
      have h : y ≤ 1 := hy ▸ (Nat.and_le_right (n := y) (m := a 1))
      interval_cases y
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, le_rfl, rfl⟩
    | succ i =>
      obtain ⟨j, hj, hval⟩ := submask_before (n := i) rfl hy he
      exact ⟨j, by omega, hval⟩

/-- Every value smaller than the next choice is a union of three pairwise
bit-disjoint values that have all appeared strictly earlier. -/
theorem three_mask_cover_before {m n : ℕ} (hm : m < a (n+2)) :
    ∃ i j k : ℕ, i < n+2 ∧ j < n+2 ∧ k < n+2 ∧
      a i &&& a j = 0 ∧ a i &&& a k = 0 ∧ a j &&& a k = 0 ∧
      (a i ||| a j) ||| a k = m := by
  let u := m &&& a n
  let v := (m ^^^ u) &&& a (n+1)
  let w := (m ^^^ u) ^^^ v
  have facts : u &&& a n = u ∧ v &&& a (n+1) = v ∧
      w &&& a n = 0 ∧ w &&& a (n+1) = 0 ∧ w &&& m = w ∧
      u &&& v = 0 ∧ u &&& w = 0 ∧ v &&& w = 0 ∧ (u ||| v) ||| w = m := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      apply Nat.eq_of_testBit_eq <;> intro t <;>
      simp only [u, v, w, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
        Nat.zero_testBit] <;>
      cases m.testBit t <;> cases (a n).testBit t <;> cases (a (n+1)).testBit t <;> rfl
  obtain ⟨hu, hv, hw0, hw1, hwm, huv, huw, hvw, hjoin⟩ := facts
  obtain ⟨i, hi, ei⟩ := submask_index_le hu
  obtain ⟨j, hj, ej⟩ := submask_index_le hv
  have hwle : w ≤ m := hwm ▸ (Nat.and_le_right (n := w) (m := m))
  have hwmem : w ∈ terms n := by
    by_contra absent
    have ub : next (terms n) ≤ w := Nat.sInf_le (s := {q : ℕ |
      q ∉ terms n ∧ q &&& (terms n).getD 0 0 = 0 ∧ q &&& (terms n).getD 1 0 = 0})
      ⟨absent, by rwa [← at_zero], by rwa [← at_one]⟩
    rw [← at_next] at ub
    omega
  obtain ⟨k, hk, ek⟩ := mem_terms.mp hwmem
  refine ⟨i, j, k, by omega, by omega, hk, ?_, ?_, ?_, ?_⟩
  · rwa [ei, ej]
  · rwa [ei, ek]
  · rwa [ej, ek]
  · rwa [ei, ej, ek]

/-- The inclusive version also covers the newly chosen term itself. -/
theorem prefix_three_mask_cover {m n : ℕ} (hm : m ≤ a (n+2)) :
    ∃ i j k : ℕ, i ≤ n+2 ∧ j ≤ n+2 ∧ k ≤ n+2 ∧
      a i &&& a j = 0 ∧ a i &&& a k = 0 ∧ a j &&& a k = 0 ∧
      (a i ||| a j) ||| a k = m := by
  rcases lt_or_eq_of_le hm with hlt | heq
  · obtain ⟨i, j, k, hi, hj, hk, huv, huw, hvw, hjoin⟩ := three_mask_cover_before hlt
    exact ⟨i, j, k, hi.le, hj.le, hk.le, huv, huw, hvw, hjoin⟩
  · have hzero : a 0 = 0 := rfl
    exact ⟨n+2, 0, 0, le_rfl, Nat.zero_le _, Nat.zero_le _,
      by simp [hzero], by simp [hzero], by simp [hzero], by simp [hzero, heq]⟩

/-- A value below the next choice is recovered from a triple of earlier indices. -/
theorem cubic_bound_at_choice (n : ℕ) : a (n+2) ≤ (n+2)^3 := by
  classical
  let recover : Fin (n+2) × Fin (n+2) × Fin (n+2) → ℕ :=
    fun t => (a t.1.val ||| a t.2.1.val) ||| a t.2.2.val
  have witness (m : Fin (a (n+2))) :
      ∃ t : Fin (n+2) × Fin (n+2) × Fin (n+2), recover t = m.val := by
    obtain ⟨i, j, k, hi, hj, hk, _, _, _, hjoint⟩ :=
      three_mask_cover_before (n := n) m.isLt
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩), hjoint⟩
  let encode (m : Fin (a (n+2))) := Classical.choose (witness m)
  have decode (m : Fin (a (n+2))) : recover (encode m) = m.val :=
    Classical.choose_spec (witness m)
  have hinj : Function.Injective encode := by
    intro u v h
    exact Fin.ext ((decode u).symm.trans ((congrArg recover h).trans (decode v)))
  simpa [pow_succ, Nat.mul_assoc] using Fintype.card_le_of_injective encode hinj

/-- Every term, including the two prescribed seed values, is at most its index cubed. -/
theorem growth_cubic (n : ℕ) : a n ≤ n^3 := by
  cases n with
  | zero => change 0 ≤ 0^3; decide
  | succ n =>
    cases n with
    | zero => change 1 ≤ 1^3; decide
    | succ n => exact cubic_bound_at_choice n

end OMA.A353709PrefixCover
