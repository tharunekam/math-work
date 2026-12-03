/- Isolated, uncompiled contingency fragment. Insert in namespace A265733Sieve
   after bound_by_smaller_sieve and before passes, in a separate test copy. -/

private def repMod (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (1 + 10 * repMod m n) % m

private theorem repMod_congr (m n : ℕ) : repMod m n ≡ rep n [MOD m] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (1 + 10 * repMod m n) % m ≡ 1 + 10 * rep n [MOD m]
    exact (Nat.mod_modEq _ _).trans ((ih.mul_left 10).add_left 1)

private theorem hit_congr_residues {m u r p q : ℕ}
    (hu : u ≡ r [MOD m]) (hp : p ≡ q [MOD m]) (d : ℕ) :
    hit m u p d = hit m r q d := by
  have hu' := Int.natCast_modEq_iff.mpr hu
  have hp' := Int.natCast_modEq_iff.mpr hp
  have h := hu'.add ((Int.ModEq.refl ((d : ℤ) - 1)).mul hp')
  have hg :
      ((u : ℤ) + ((d : ℤ) - 1) * (p : ℤ)).gcd (m : ℤ) =
      ((r : ℤ) + ((d : ℤ) - 1) * (q : ℤ)).gcd (m : ℤ) :=
    (Int.gcd_emod _ _).symm.trans
      ((congrArg (fun x : ℤ => x.gcd (m : ℤ)) h.eq).trans (Int.gcd_emod _ _))
  simp only [hit, hg]

private theorem digitCount_congr_residues {m u r p q : ℕ}
    (hu : u ≡ r [MOD m]) (hp : p ≡ q [MOD m]) (k : ℕ) :
    digitCount m u p k = digitCount m r q k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [digitCount, ih, hit_congr_residues hu hp]

private def residueScan (m r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, count => count
  | k + 1, p, count =>
    residueScan m r k ((p * 10) % m) (count + digitCount m r p 10)

private theorem residueScan_eq {m u r : ℕ} (hu : u ≡ r [MOD m]) (k i p : ℕ)
    (hp : p ≡ 10^i [MOD m]) :
    residueScan m u k p (positionCount m r i) = positionCount m r (i + k) := by
  induction k generalizing i p with
  | zero => rfl
  | succ k ih =>
    have hp' : (p * 10) % m ≡ 10^(i + 1) [MOD m] := by
      rw [pow_succ]
      exact (Nat.mod_modEq _ _).trans (hp.mul_right 10)
    change residueScan m u k ((p * 10) % m)
        (positionCount m r i + digitCount m u p 10) = positionCount m r (i + (k + 1))
    rw [digitCount_congr_residues hu hp, show i + (k + 1) = i + 1 + k by omega]
    exact ih (i + 1) ((p * 10) % m) hp'

private theorem residueRow_eq (m n : ℕ) :
    residueScan m (repMod m n) n 1 0 = positionCount m (rep n) n := by
  have hp : 1 ≡ (10 : ℕ)^0 [MOD m] := by rw [pow_zero]
  simpa only [positionCount, Nat.zero_add] using
    (residueScan_eq (repMod_congr m n) n 0 1 hp)

/- In the contingency copy, change just the computed count in passes to
     residueScan m (repMod m n) n 1 0
   In checked_row, after extracting hh, use
     have hb := of_decide_eq_true hh.2
     rw [residueRow_eq] at hb
   and use hb as the final argument of .trans. The 716 row certificates and
   their divisor checks can remain byte-for-byte unchanged. -/
