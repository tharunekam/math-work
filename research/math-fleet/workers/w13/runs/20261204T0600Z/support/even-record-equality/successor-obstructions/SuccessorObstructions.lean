module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.ModEq

/-! Candidate formalization of new even-record gap obstructions.
This file is NOT yet compiler checked; no root solution is asserted. -/

@[expose] public section
namespace W13SuccessorObstructions

abbrev ShiftPass (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2

abbrev StrictBefore (r : ℕ) : Prop :=
  ∀ m : ℕ, m < r → m+m.divisors.card < r+r.divisors.card

/-- Paired-divisor proof from the previously verified Mod17BranchPrime. -/
theorem divisor_pair_lower {m d : ℕ} (dvd : d ∣ m) (large : d*d < m) :
    2*d.divisors.card ≤ m.divisors.card := by
  classical
  obtain ⟨q,rfl⟩ := dvd
  have hd : 0 < d := by
    by_contra! hz
    have he : d=0 := by omega
    simp [he] at large
  have hq : d < q := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_left d h)) large
  have hqp : 0 < q := by omega
  let B := d.divisors.image (q*·)
  have dis : Disjoint d.divisors B := by
    rw [Finset.disjoint_left]
    intro x hx hb
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    have hu := Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hx)
    have h1 := Nat.pos_of_mem_divisors hy
    have hl : q ≤ q*y := by simpa using Nat.mul_le_mul_left q h1
    omega
  have hsub : d.divisors ∪ B ⊆ (d*q).divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_,Nat.mul_ne_zero hd.ne' hqp.ne'⟩
    rcases Finset.mem_union.mp hx with h | h
    · exact (Nat.dvd_of_mem_divisors h).mul_right q
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      simpa only [Nat.mul_comm d q] using Nat.mul_dvd_mul_left q (Nat.dvd_of_mem_divisors hy)
  have bc : B.card=d.divisors.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hqp h)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint dis,bc] at hc
  omega

theorem no_good_sixteen_zero_and_seventeen_sixteen {n : ℕ}
    (hlarge : 74000<n) (h16 : n%16=0) (h17 : n%17=16)
    (pass : ShiftPass n) : False := by
  have hd16 : 16 ∣ n-16 := by omega
  have hd17 : 17 ∣ n-16 := by omega
  have hd : 272 ∣ n-16 :=
    (show Nat.Coprime 16 17 by decide).mul_dvd_of_dvd_of_dvd hd16 hd17
  have hl := divisor_pair_lower hd (show 272*272 < n-16 by omega)
  have ht : (272:ℕ).divisors.card=10 := by decide
  have hu := pass 16 (by decide) (by omega)
  omega

theorem gap_ge_of_tie {n r j d : ℕ} (hr : r<n) (hj : 0<j) (hjn : j<n)
    (hscore : r+r.divisors.card=n+2) (hstrict : StrictBefore r)
    (hd : d ∣ n-j) (hlarge : d*d<n-j)
    (hm : j+2≤2*d.divisors.card) : j≤n-r := by
  by_contra! hgap
  have hmr : n-j<r := by omega
  have hb := hstrict (n-j) hmr
  have hl := divisor_pair_lower hd hlarge
  omega

theorem branch16_forces_eight_gap {n r : ℕ} (hlarge : 75168930<n)
    (hw : 360360 ∣ n) (h17 : n%17=16) (pass : ShiftPass n)
    (hr : r<n) (heq : r+r.divisors.card=n+2) (hstrict : StrictBefore r) :
    n%16=8 ∧ 8≤n-r := by
  have hn8 : 8 ∣ n := (show 8 ∣ 360360 by decide).trans hw
  have h16 : n%16=8 := by
    by_contra h
    have hz : n%16=0 := by omega
    exact no_good_sixteen_zero_and_seventeen_sixteen (by omega) hz h17 pass
  refine ⟨h16,?_⟩
  apply gap_ge_of_tie (d:=16) hr (by decide) (by omega) heq hstrict
  · omega
  · omega
  · decide

/-- If the equality gap is four modulo eight, its only possible
residue modulo twenty-four is four. -/
theorem four_mod_eight_gap_restriction {n r k : ℕ}
    (hw : 360360 ∣ n) (hgap : n=r+k) (hk : k%8=4)
    (heq : r+r.divisors.card=n+2) : k%24=4 := by
  have hn8 : 8 ∣ n := (show 8 ∣ 360360 by decide).trans hw
  let a := r/4
  have hra : r=4*a := by dsimp [a]; omega
  have ha : Odd a := by
    apply Nat.odd_iff.mpr
    dsimp [a]
    omega
  have hc : Nat.Coprime 4 a := by
    simpa using ha.coprime_two_left.pow_left 2
  have ht : r.divisors.card=3*a.divisors.card := by
    rw [hra,hc.card_divisors_mul]
    rw [show (4:ℕ).divisors.card=3 by decide]
  omega

#print axioms no_good_sixteen_zero_and_seventeen_sixteen
#print axioms gap_ge_of_tie
#print axioms branch16_forces_eight_gap
#print axioms four_mod_eight_gap_restriction

end W13SuccessorObstructions
