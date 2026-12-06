import AffineCenter

/-! Weighted capacity for the primes which miss a Jacobsthal center.
The primal test capacity, sparse wheel and prime-count comparison are the
canonical Erdős 687(iii) R3.H2.R2 results. -/

namespace Fleet687.AffineBudget

open Nat Finset Fleet687.AffineCenter
open OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R2

/-- A linear window still works if the small missing primes avoid the wheel
and their total elementary class capacity fits inside one prime count. -/
theorem weighted_near_center (M : ℕ) (hM : 1 ≤ M) :
    ∃ W : ℕ, 0 < W ∧ ∀ x : ℕ, 64 ≤ x → M*W ≤ x → ∀ s : ℕ,
      (∀ p ∈ exceptions M x s, W < p) →
      (∑ p ∈ exceptions M x s, (x/p+1)) ≤ x.primeCounting →
      ∃ q ∈ primesLE (W*x), x < q ∧ (s+q).Coprime (primorial x) := by
  classical
  obtain ⟨W, hW, thin⟩ := thin_wheel (128*(M+3))
  refine ⟨W, hW, ?_⟩
  intro x x64 mx s outside mass
  have wx : W ≤ x :=
    (by simpa only [one_mul] using Nat.mul_le_mul_right W hM : W ≤ M*W).trans mx
  have xh : x ≤ W*x := calc
    x = 1*x := (Nat.one_mul x).symm
    _ ≤ W*x := Nat.mul_le_mul_right x (show 1 ≤ W from hW)
  let late := (primesLE x).filter fun p => x < M*p
  let bad := exceptions M x s
  let E := late ∪ bad
  have dis : Disjoint late bad := by
    refine Finset.disjoint_left.mpr ?_
    intro p hl hb
    exact (not_le_of_gt (mem_filter.mp hl).2) (mem_filter.mp hb).2.1
  have wp (p : ℕ) (hp : p ∈ late) : W < p := by
    have large := (mem_filter.mp hp).2
    by_contra! small
    exact (not_le_of_gt large) ((Nat.mul_le_mul_left M small).trans mx)
  have co (p : ℕ) (hp : p ∈ E) : W.Coprime p := by
    have data : p ∈ primesLE x ∧ W < p := by
      rcases mem_union.mp hp with hl | hb
      · exact ⟨(mem_filter.mp hl).1, wp p hl⟩
      · exact ⟨(mem_filter.mp hb).1, outside p hb⟩
    exact ((mem_primesLE.mp data.1).2.coprime_iff_not_dvd.mpr
      (fun dv => data.2.not_ge (Nat.le_of_dvd hW dv))).symm
  have align (p : ℕ) (hp : p ∈ primesLE x) (out : p ∉ E) : 0 ≡ s [MOD p] := by
    apply Nat.ModEq.symm
    apply Nat.modEq_zero_iff_dvd.mpr
    by_contra miss
    by_cases large : x < M*p
    · exact out (mem_union_left _ (mem_filter.mpr ⟨hp, large⟩))
    · exact out (mem_union_right _ (mem_filter.mpr ⟨hp, Nat.le_of_not_gt large, miss⟩))
  by_contra none
  have hit (q : ℕ) (hq : q ∈ primesLE (W*x) \ primesLE x) :
      ∃ p ≤ x, p.Prime ∧ s+q ≡ 0 [MOD p] := by
    obtain ⟨prime, absent⟩ := mem_sdiff.mp hq
    have high : x < q := by
      by_contra! low
      exact absent (mem_primesLE.mpr ⟨low, (mem_primesLE.mp prime).2⟩)
    have ncp : ¬(s+q).Coprime (primorial x) := fun good => none ⟨q, prime, high, good⟩
    obtain ⟨p, pp, ps, px⟩ := Nat.Prime.not_coprime_iff_dvd.mp ncp
    exact ⟨p, pp.dvd_primorial_iff.mp px, pp, Nat.modEq_zero_iff_dvd.mpr ps⟩
  have need := test_capacity (fun _ => 0) E hit align ⟨hW, wx⟩ co xh
  let weight := fun p => W.totient*((W*x-(x+1))/(W*p)+1)
  have tail (p : ℕ) (hp : p ∈ late) : (W*x-(x+1))/(W*p) ≤ M := by
    apply Nat.div_le_of_le_mul
    calc W*x-(x+1) ≤ W*x := Nat.sub_le ..
         _ ≤ W*(M*p) := Nat.mul_le_mul_left W (mem_filter.mp hp).2.le
         _ = (W*p)*M := by ring
  have upper₁ : (∑ p ∈ late, weight p) ≤ x.primeCounting*(W.totient*(M+1)) := by
    calc _ ≤ ∑ _p ∈ late, W.totient*(M+1) :=
           sum_le_sum fun p hp => Nat.mul_le_mul_left _ (Nat.succ_le_succ (tail p hp))
         _ = late.card*(W.totient*(M+1)) := by simp
         _ ≤ _ := Nat.mul_le_mul_right _ (by
           rw [← Nat.primesLE_card_eq_primeCounting]
           exact card_le_card (filter_subset _ _))
  have upper₂ : (∑ p ∈ bad, weight p) ≤ W.totient*x.primeCounting := by
    calc _ ≤ ∑ p ∈ bad, W.totient*(x/p+1) := by
           apply sum_le_sum
           intro p _
           apply Nat.mul_le_mul_left
           apply Nat.succ_le_succ
           exact (Nat.div_le_div_right (Nat.sub_le (W*x) (x+1))).trans
             (Nat.mul_div_mul_left x p hW).le
         _ = W.totient*(∑ p ∈ bad, (x/p+1)) := (Finset.mul_sum ..).symm
         _ ≤ _ := Nat.mul_le_mul_left _ mass
  have needed : (W*x).primeCounting-x.primeCounting ≤
      x.primeCounting*(W.totient*(M+1)) + W.totient*x.primeCounting := by
    change (W*x).primeCounting-x.primeCounting ≤ ∑ p ∈ late ∪ bad, weight p at need
    rw [sum_union dis] at need
    exact need.trans (Nat.add_le_add upper₁ upper₂)
  have total : (W*x).primeCounting ≤ x.primeCounting*(1+W.totient*(M+2)) := calc
    _ ≤ x.primeCounting+(x.primeCounting*(W.totient*(M+1))+W.totient*x.primeCounting) := by omega
    _ = _ := by ring
  have sq : W*x.primeCounting ≤ (64*(1+W.totient*(M+2)))*x.primeCounting := calc
    _ ≤ 64*(W*x).primeCounting := scale_count W x hW x64 wx
    _ ≤ 64*(x.primeCounting*(1+W.totient*(M+2))) := Nat.mul_le_mul_left 64 total
    _ = _ := by ring
  have xp : 0 < x.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_pos.mpr ⟨2, mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩⟩
  have tpos := Nat.totient_pos.mpr hW
  have impossible := Nat.le_of_mul_le_mul_right sq xp
  nlinarith

/-- At most k exceptions of size exceeding T have total elementary weight
at most k times the capacity of a single T-class. -/
theorem weight_of_card {M x s T k : ℕ} (hT : 0 < T)
    (large : ∀ p ∈ exceptions M x s, T < p) (size : (exceptions M x s).card ≤ k) :
    (∑ p ∈ exceptions M x s, (x/p+1)) ≤ k*(x/T+1) := by
  calc _ ≤ ∑ _p ∈ exceptions M x s, (x/T+1) :=
         sum_le_sum fun p hp => Nat.succ_le_succ (Nat.div_le_div_left (large p hp).le hT)
       _ = (exceptions M x s).card*(x/T+1) := by simp
       _ ≤ _ := Nat.mul_le_mul_right _ size


/-- For an interval with at most k exceptional primes, absorb only its
small exceptional primes into an affine multiplier. The large exceptional
primes are charged by counting residue classes. -/
theorem bounded_exception_window_uniform (M : ℕ) (hM : 1 ≤ M) :
    ∃ W : ℕ, 0 < W ∧ ∀ k x T : ℕ, 64 ≤ x → M*W ≤ x → W ≤ T →
      k*(x/T+1) ≤ x.primeCounting → ∀ s : ℕ, (exceptions M x s).card ≤ k →
      ∃ n : ℕ, 0 < n ∧ n ≤ T^k*(W*x) ∧ (s+n).Coprime (primorial x) := by
  classical
  obtain ⟨W, hW, near⟩ := weighted_near_center M hM
  refine ⟨W, hW, ?_⟩
  intro k x T x64 mx WT budget s count
  let A := exceptions M x s
  let low := A.filter fun p => p ≤ T
  let B := ∏ p ∈ low, p
  have hT : 0 < T := hW.trans_le WT
  have positive : 0 < B := by
    apply Finset.prod_pos
    intro p hp
    exact (mem_primesLE.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.pos
  have cop : B.Coprime s := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    obtain ⟨prime, _, miss⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact (mem_primesLE.mp prime).2.coprime_iff_not_dvd.mpr miss
  have cap : B ≤ T^k := calc
    _ ≤ T^low.card := Finset.prod_le_pow_card low id T fun _ hp => (mem_filter.mp hp).2
    _ ≤ T^k := Nat.pow_le_pow_right hT ((card_le_card (filter_subset _ _)).trans count)
  obtain ⟨t, align, transfer⟩ := affine_lift x s B cop
  have sub : exceptions M x t ⊆ A := by
    intro p hp
    obtain ⟨prime, small, miss⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨prime, small, fun ps => miss (align p (Or.inl ps))⟩
  have large (p : ℕ) (hp : p ∈ exceptions M x t) : T < p := by
    by_contra! pT
    have atLow : p ∈ low := mem_filter.mpr ⟨sub hp, pT⟩
    have divides : p ∣ B := Finset.dvd_prod_of_mem _ atLow
    exact (mem_filter.mp hp).2.2 (align p (Or.inr divides))
  have size : (exceptions M x t).card ≤ k := (card_le_card sub).trans count
  obtain ⟨q, hq, high, safe⟩ := near x x64 mx t (fun p hp => WT.trans_lt (large p hp))
    ((weight_of_card hT large size).trans budget)
  exact ⟨B*q, Nat.mul_pos positive (by omega), Nat.mul_le_mul cap (mem_primesLE.mp hq).1,
    transfer q safe⟩

theorem bounded_exception_window (M k : ℕ) (hM : 1 ≤ M) :
    ∃ W : ℕ, 0 < W ∧ ∀ x T : ℕ, 64 ≤ x → M*W ≤ x → W ≤ T →
      k*(x/T+1) ≤ x.primeCounting → ∀ s : ℕ, (exceptions M x s).card ≤ k →
      ∃ n : ℕ, 0 < n ∧ n ≤ T^k*(W*x) ∧ (s+n).Coprime (primorial x) := by
  obtain ⟨W, hW, all⟩ := bounded_exception_window_uniform M hM
  exact ⟨W, hW, all k⟩

#print axioms bounded_exception_window_uniform
#print axioms bounded_exception_window
#print axioms weighted_near_center
#print axioms weight_of_card

end Fleet687.AffineBudget
