import Cutoff
import Wheel

namespace A257926Finite.Legendre

/-- Count the integers through x surviving the first a cutoffs after the small wheel.
    The small table records inclusive prime counts. -/
def evalPhi (cutoff wheel small : ℕ → ℕ) (cap : ℕ) : ℕ → ℕ → ℕ
  | 0, x => wheel x
  | a + 1, x =>
    let p := cutoff (a+1)
    if x = 0 then 0
    else if x ≤ p then 1
    else if x < cap ∧ x ≤ p ^ 2 then small x + 1 - small p
    else evalPhi cutoff wheel small cap a x - evalPhi cutoff wheel small cap a (x / p)

theorem evalPhi_correct {cutoff wheel small : ℕ → ℕ} {cap length : ℕ}
    (hw : ∀ x, wheel x = phi x (cutoff 0))
    (hc : ∀ a < length, Next (cutoff a) (cutoff (a+1)))
    (hs : ∀ x < cap, small x = x.primeCounting)
    (a x : ℕ) (ha : a ≤ length) :
    evalPhi cutoff wheel small cap a x = phi x (cutoff a) := by
  induction a generalizing x with
  | zero => exact hw x
  | succ a ih =>
    have hn := hc a (by omega)
    rw [evalPhi]
    dsimp only
    split
    · rename_i hx
      subst x
      exact (phi_zero _).symm
    · rename_i hx
      split
      · rename_i hle
        exact (phi_of_le (by omega) hle).symm
      · rename_i hle
        split
        · rename_i h
          rw [hs x h.1, hs (cutoff (a+1)) (by omega)]
          have hcut : ∀ q : ℕ, q.Prime → cutoff (a+1) < q → x < q ^ 2 := by
            intro q _ hpq
            exact lt_of_le_of_lt h.2 (Nat.pow_lt_pow_left hpq (by decide))
          have eqq := phi_cut (x:=x) (d:=cutoff (a+1)) (by omega) (by omega) hcut
          omega
        · rw [ih x (by omega), ih (x / cutoff (a+1)) (by omega)]
          have he := phi_step hn x
          omega

/-- The next prime above the square root is enough to finish a closed prime count. -/
theorem finish {a x d p value : ℕ} (hx : 0 < x) (hd : d ≤ x) (hn : Next d p)
    (hq : x < p ^ 2) (hdpi : d.primeCounting = a) (hv : phi x d = value) :
    x.primeCounting = value + a - 1 := by
  have hcut : ∀ q : ℕ, q.Prime → d < q → x < q ^ 2 := by
    intro q hp hgt
    exact lt_of_lt_of_le hq (Nat.pow_le_pow_left (hn.minimal _ hp hgt) 2)
  have he := phi_cut hx hd hcut
  omega

end A257926Finite.Legendre
