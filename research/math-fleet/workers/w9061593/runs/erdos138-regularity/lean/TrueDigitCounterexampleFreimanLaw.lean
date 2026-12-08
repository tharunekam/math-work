import RankTwoFrequencyObstruction

namespace E138Regularity.Higher
open Finset Classical

/-- The physical site and its high digit are expressed using the standard
representative of the original prime field. -/
def originalDigitSites (p n : ℕ) [NeZero p] : Set (ZMod p) :=
  {z | z.val%(6*n)<n ∧ z.val/(6*n)<n}

def originalDigitOutput {p : ℕ} [NeZero p] (n : ℕ) (z : ZMod p) : ZMod p :=
  (z.val/(6*n):ℕ)

/-- Record both integer sums for a multiset of genuine marks before
reducing to the prime. Repetitions are retained with their multiplicity. -/
private theorem original_digit_multiset_coordinates {p n : ℕ} [NeZero p]
    (s : Multiset (ZMod p)) (hs : ∀ ⦃x⦄, x∈s → x∈originalDigitSites p n) :
    ∃ a b : ℕ, a≤s.card*(n-1) ∧ b≤s.card*(n-1) ∧
      s.sum=((a+6*n*b:ℕ):ZMod p) ∧ (s.map (originalDigitOutput n)).sum=(b:ZMod p) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp,by simp,by simp,by simp⟩
  | cons x s ih =>
    obtain ⟨lo,hi⟩ := hs (Multiset.mem_cons_self x s)
    change x.val%(6*n)<n at lo
    change x.val/(6*n)<n at hi
    obtain ⟨a,b,ha,hb,he,hf⟩ := ih (fun _ hx => hs (Multiset.mem_cons_of_mem hx))
    let u := x.val%(6*n)
    let v := x.val/(6*n)
    have source : x=((u+6*n*v:ℕ):ZMod p) := by
      rw [show u+6*n*v=x.val from Nat.mod_add_div x.val (6*n),ZMod.natCast_zmod_val]
    have ul : u≤n-1 := Nat.le_pred_of_lt lo
    have vl : v≤n-1 := Nat.le_pred_of_lt hi
    refine ⟨u+a,v+b,?_,?_,?_,?_⟩
    · rw [Multiset.card_cons,Nat.add_mul,one_mul]
      omega
    · rw [Multiset.card_cons,Nat.add_mul,one_mul]
      omega
    · rw [Multiset.sum_cons,he,source]
      push_cast
      ring
    · rw [Multiset.map_cons,Multiset.sum_cons,hf]
      change (v:ZMod p)+(b:ZMod p)=((v+b:ℕ):ZMod p)
      exact (Nat.cast_add _ _).symm

/-- The digit predictor is a genuine mathlib order-six Freiman map on its
original prime-field domain, at all block sizes simultaneously. -/
theorem original_digit_output_six_freiman {p n : ℕ} [Fact p.Prime]
    (np : 0<n) (room : 36*n*n<p) :
    IsAddFreimanHom 6 (originalDigitSites p n) Set.univ (originalDigitOutput n) := by
  refine ⟨fun _ _ => Set.mem_univ _,?_⟩
  intro s t hs ht cs ct equal
  obtain ⟨a,b,ha,hb,he,hf⟩ := original_digit_multiset_coordinates s hs
  obtain ⟨c,d,hc,hd,ie,jf⟩ := original_digit_multiset_coordinates t ht
  rw [cs] at ha hb
  rw [ct] at hc hd
  have low : 6*(n-1)<6*n := by omega
  have bound (A B : ℕ) (l : A≤6*(n-1)) (h : B≤6*(n-1)) : A+6*n*B<p := by
    have hm := Nat.mul_le_mul_left (6*n) h
    have pred : n-1+1=n := by omega
    nlinarith only [l,hm,room,congrArg (fun z : ℕ => 36*n*z) pred,pred]
  have same := congrArg ZMod.val (he.symm.trans (equal.trans ie))
  simp only [ZMod.val_natCast] at same
  have digits := low_high_digits_unique (by omega : 0<6*n) (ha.trans_lt low) (hc.trans_lt low)
    (bound _ _ ha hb) (bound _ _ hc hd) same
  exact hf.trans ((congrArg (fun z : ℕ => (z:ZMod p)) digits.2).trans jf.symm)

end E138Regularity.Higher
