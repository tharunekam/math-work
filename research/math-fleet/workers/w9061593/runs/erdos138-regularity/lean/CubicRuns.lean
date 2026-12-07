import CubicStraightening

namespace E138Regularity.Straightening

open Finset

private theorem remainder_on_translate {p v n : ℤ} (lo : 0 ≤ v-n*p) (hi : v-n*p < p) :
    v % p = v-n*p := by
  calc
    v % p = ((v-n*p)+n*p) % p := congrArg (fun w : ℤ => w % p) (by ring)
    _ = (v-n*p) % p := by simp [Int.add_emod]
    _ = v-n*p := Int.emod_eq_of_lt lo hi

/-- The three possible lifts partition the index set retained by the cut
to [1,M]. This is uniqueness for actual residue representatives. -/
theorem supported_index_iff {p M x d Q j : ℤ} (hp : 0 < p) (hM : M < p)
    (hx : 0 ≤ x ∧ x < p) (hj : 0 ≤ j ∧ j ≤ Q) (short : |d|*(Q+1) ≤ p) :
    1 ≤ (x+j*d)%p ∧ (x+j*d)%p ≤ M ↔
    ∃! n : ℤ, -1 ≤ n ∧ n ≤ 1 ∧ 1 ≤ x+j*d-n*p ∧ x+j*d-n*p ≤ M := by
  constructor
  · intro h
    obtain ⟨n, hn0, hn1, lo, hi⟩ := three_lifts hp hx hj short
    have rem := remainder_on_translate lo hi
    refine ⟨n,⟨hn0,hn1,rem ▸ h⟩,?_⟩
    rintro n' ⟨_,_,lo',hi'⟩
    have rem' := remainder_on_translate (by omega : 0 ≤ x+j*d-n'*p) (hi'.trans_lt hM)
    have eq : n'*p = n*p := by omega
    exact mul_right_cancel₀ hp.ne' eq
  · rintro ⟨n,⟨_,_,lo,hi⟩,_⟩
    rw [remainder_on_translate (by omega : 0 ≤ x+j*d-n*p) (hi.trans_lt hM)]
    exact ⟨lo,hi⟩

/-- An increasing or decreasing integer run inside [1,M] has an increasing
natural parametrization; for a negative common difference its indices reverse. -/
theorem natural_run {M u v : ℕ} {x d : ℤ} (huv : u ≤ v) (hd : d ≠ 0)
    (fit : ∀ j : ℕ, u ≤ j → j ≤ v → 1 ≤ x+(j:ℤ)*d ∧ x+(j:ℤ)*d ≤ M) :
    ∃ b q : ℕ, 0 < q ∧ ∀ t : ℕ, t ≤ v-u →
      (1 ≤ b+t*q ∧ b+t*q ≤ M) ∧
      ((b+t*q : ℕ) : ℤ) =
        if 0 < d then x+((u+t : ℕ):ℤ)*d else x+((v-t : ℕ):ℤ)*d := by
  by_cases pos : 0 < d
  · let b := (x+(u:ℤ)*d).toNat
    let q := d.toNat
    have hb : (b:ℤ) = x+(u:ℤ)*d := Int.toNat_of_nonneg (by have := (fit u le_rfl huv).1; omega)
    have hq : (q:ℤ) = d := Int.toNat_of_nonneg pos.le
    refine ⟨b,q,Int.toNat_pos.mpr pos,?_⟩
    intro t ht
    have inside := fit (u+t) (by omega) (by omega)
    have eval : ((b+t*q : ℕ):ℤ) = x+((u+t:ℕ):ℤ)*d := by
      push_cast
      rw [hb,hq]
      ring
    rw [if_pos pos]
    have inRange : 1 ≤ ((b+t*q:ℕ):ℤ) ∧ ((b+t*q:ℕ):ℤ) ≤ M := by
      rw [eval]
      exact inside
    exact ⟨by exact_mod_cast inRange, eval⟩
  · have neg : 0 < -d := by omega
    let b := (x+(v:ℤ)*d).toNat
    let q := (-d).toNat
    have hb : (b:ℤ) = x+(v:ℤ)*d := Int.toNat_of_nonneg (by have := (fit v huv le_rfl).1; omega)
    have hq : (q:ℤ) = -d := Int.toNat_of_nonneg neg.le
    refine ⟨b,q,Int.toNat_pos.mpr neg,?_⟩
    intro t ht
    have inside := fit (v-t) (by omega) (by omega)
    have eval : ((b+t*q : ℕ):ℤ) = x+((v-t:ℕ):ℤ)*d := by
      rw [Nat.cast_sub (by omega : t ≤ v)]
      push_cast
      rw [hb,hq]
      ring
    rw [if_neg pos]
    have inRange : 1 ≤ ((b+t*q:ℕ):ℤ) ∧ ((b+t*q:ℕ):ℤ) ≤ M := by
      rw [eval]
      exact inside
    exact ⟨by exact_mod_cast inRange, eval⟩

end E138Regularity.Straightening
