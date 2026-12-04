import GuardedCoinMasks

namespace IndependentCoins489584.RootAssembly

open OMA.S_mo_489584 OMA.CoinMaximum489584
open IndependentCoins489584.Corridor IndependentCoins489584.OneSided

/-- The positive side's true shortest anchor, with precisely the cost used
    by the signed-word certificate. Its ordinary digits lie below 2^d. -/
theorem positive_signed_anchor {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (k d : ℕ) (hd : d≤k) (merged terminal : Bool)
    (hpows : ∀ e≤k, 2^e∈S) (hray : IndependentCoins489584.NoLowDyadicRay R 3)
    (hm : merged=true → d=k ∧ 2^(k+1)∈S)
    (hu' : merged=false → d=k → 2^(k+1)∉S) :
    ∃ U : Multiset ℕ, IsShortest S U.sum U ∧
      U.card=1+topPrice merged terminal ∧
      U.sum=2^k+bitNat terminal*2^d ∧
      (∀ a∈U, 2^d≤a) ∧ (∀ a∈U, a≤2^k ∨ a=2^(k+1)) := by
  let U : Multiset ℕ :=
    if terminal then (if merged then {2^(k+1)} else 2^d ::ₘ {2^k}) else {2^k}
  have hB : 2^k∈S := hpows k le_rfl
  have hD : 2^d∈S := hpows d hd
  have hBshort := singleton_shortest hB (by positivity)
  have hRB : R (2^k)={2^k} := shortest_unique hu (hR _) hBshort
  have hshort : IsShortest S U.sum U := by
    cases terminal with
    | false => simpa [U] using hBshort
    | true =>
      cases merged with
      | true =>
        have hM := singleton_shortest (hm rfl).2 (by positivity)
        simpa [U] using hM
      | false =>
        by_cases heq : d=k
        · have hnot : 2^d+2^k∉S := by
            simpa [heq,pow_succ',two_mul] using hu' rfl heq
          have hM := pair_shortest_of_absent_total hD hB (by positivity) hnot
          simpa [U] using hM
        · have hlt : d<k := by omega
          have hpow : (2:ℕ)^d<2^k := Nat.pow_lt_pow_right (by decide) hlt
          have hnext := IndependentCoins489584.augment_digit hu R hR hray hpows
            (x := 2^k) (q := 1) (e := d) (by rfl) (by decide)
            (by simp [hRB]) (by decide) (by omega) (by simp [hRB,ne_of_lt hpow])
          have hM := hR (2^k+2^d)
          rw [hnext,hRB] at hM
          simpa [U,Nat.add_comm] using hM
  have hDB : (2:ℕ)^d≤2^k := Nat.pow_le_pow_right (by decide) hd
  have hDnext : (2:ℕ)^d≤2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨U,hshort,?_,?_,?_,?_⟩
  · cases terminal <;> cases merged <;> simp [U,topPrice]
  · cases terminal with
    | false => simp [U,bitNat]
    | true =>
      cases merged with
      | false => simp [U,bitNat,Nat.add_comm]
      | true => simp [U,bitNat,(hm rfl).1,pow_succ',two_mul]
  · cases terminal <;> cases merged <;> simp [U,hDB,hDnext]
  · cases terminal <;> cases merged <;> simp [U,hDB]

/-- The signed witness's word width has the correct physical binary scale.
    The comparison with half a binary block determines the terminal policy
    before choosing the witness. -/
theorem signed_width_scale (k r u w : ℕ) (hu : 0<u)
    (hsmall : u*2^r<2^k) (hlead : 2^w≤2*u) (hupper : u<2^w) :
    w+r≤k ∧ (2^k≤2*(u*2^r) → w+r=k) := by
  have hQ : 0<(2:ℕ)^r := by positivity
  have hUp : u*2^r<2^(w+r) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right hupper hQ
  have hDown : (2:ℕ)^(w+r)≤2*(u*2^r) := by
    rw [pow_add]
    calc
      2^w*2^r≤(2*u)*2^r := Nat.mul_le_mul_right _ hlead
      _=2*(u*2^r) := by ring
  have hk : w+r≤k := by
    by_contra! hlarge
    have ht : (2:ℕ)^(k+1)≤2^(w+r) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ'] at ht
    omega
  refine ⟨hk,?_⟩
  intro hlarge
  by_contra hne
  have hle : w+r+1≤k := by omega
  have ht : (2:ℕ)^(w+r+1)≤2^k := Nat.pow_le_pow_right (by decide) hle
  rw [pow_succ'] at ht
  omega

end IndependentCoins489584.RootAssembly

#print axioms IndependentCoins489584.RootAssembly.positive_signed_anchor
#print axioms IndependentCoins489584.RootAssembly.signed_width_scale
