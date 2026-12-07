import AffineFiber

namespace Erdos203Work.StripeCertificate

open PeriodicDiagonal

/-- Bounded square-and-multiply. A twenty-bit exponent covers this certificate. -/
def powRem : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, p => 1 % p
  | n + 1, b, e, p =>
    let z := powRem n ((b*b) % p) (e/2) p
    if e % 2 = 0 then z else z*b % p

theorem powRem_correct (n b e p : ℕ) (he : e < 2^n) :
    powRem n b e p ≡ b^e [MOD p] := by
  induction n generalizing b e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    simp [powRem, Nat.ModEq]
  | succ n ih =>
    have hl : e/2 < 2^n := by
      rw [pow_succ] at he
      omega
    have hsq : (b*b)%p ≡ b*b [MOD p] := Nat.mod_mod _ _
    have hrec := (ih ((b*b)%p) (e/2) hl).trans (hsq.pow (e/2))
    have hpow : (b*b)^(e/2) = b^(e/2 + e/2) := by rw [mul_pow, pow_add]
    rw [hpow] at hrec
    by_cases h : e % 2 = 0
    · rw [powRem, if_pos h]
      simpa only [show e/2+e/2=e by omega] using hrec
    · rw [powRem, if_neg h]
      have hh := hrec.mul_right b
      have ho : e/2+e/2+1=e := by omega
      rw [← pow_succ, ho] at hh
      exact (show (powRem n ((b*b)%p) (e/2) p*b)%p ≡
        powRem n ((b*b)%p) (e/2) p*b [MOD p] from Nat.mod_mod _ _).trans hh

abbrev FastValid (A m : ℕ) (r : AffineFiber) : Prop :=
  1 < r.p ∧ r.p ≤ m ∧ A % r.p = 0 ∧
  r.n < 2^20 ∧ r.a < 2^20 ∧ r.b < 2^20 ∧ r.c < 2^20 ∧
  powRem 20 r.base r.n r.p % r.p = 1 % r.p ∧
  powRem 20 r.base r.a r.p % r.p = 2 % r.p ∧
  powRem 20 r.base r.b r.p % r.p = 3 % r.p ∧
  (powRem 20 r.base r.c r.p * (m % r.p) + 1) % r.p = 0

theorem valid_of_fast {A m : ℕ} {r : AffineFiber} (h : FastValid A m r) : r.Valid A m := by
  obtain ⟨hp, hl, hA, hn, ha, hb, hc, h1, h2, h3, h4⟩ := h
  refine ⟨hp,hl,Nat.dvd_of_mod_eq_zero hA,?_,?_,?_,?_⟩
  · exact (powRem_correct 20 r.base r.n r.p hn).symm.trans h1
  · exact (powRem_correct 20 r.base r.a r.p ha).symm.trans h2
  · exact (powRem_correct 20 r.base r.b r.p hb).symm.trans h3
  · have hm : m ≡ m % r.p [MOD r.p] := (Nat.mod_mod _ _).symm
    have hd : powRem 20 r.base r.c r.p * (m % r.p) + 1 ≡ 0 [MOD r.p] := by
      simpa only [Nat.ModEq, Nat.zero_mod] using h4
    exact Nat.modEq_zero_iff_dvd.mp
      ((((powRem_correct 20 r.base r.c r.p hc).symm.mul hm).add_right 1).trans hd)

abbrev Cell (A m k l H : ℕ) : Prop :=
  ∀ u v : ℕ, Protected A m (2^(k+H*u) * 3^(l+H*v))

abbrev RowCheck (r : AffineFiber) (k l H : ℕ) : Prop :=
  (r.a*k+r.b*l) % r.n = r.c % r.n ∧ (r.a*H)%r.n=0 ∧ (r.b*H)%r.n=0

theorem row_cell {A m k l H : ℕ} {r : AffineFiber} (hv : r.Valid A m)
    (h : RowCheck r k l H) : Cell A m k l H := by
  obtain ⟨hit, ha, hb⟩ := h
  intro u v
  apply r.protected_of_hit hv
  have ax : r.a*H ≡ 0 [MOD r.n] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero ha)
  have bx : r.b*H ≡ 0 [MOD r.n] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hb)
  have z : r.a*k+r.b*l ≡ r.c [MOD r.n] := hit
  change r.a*(k+H*u)+r.b*(l+H*v) ≡ r.c [MOD r.n]
  rw [show r.a*(k+H*u)+r.b*(l+H*v)=(r.a*k+r.b*l)+((r.a*H)*u+(r.b*H)*v) by ring]
  simpa using z.add ((ax.mul_right u).add (bx.mul_right v))

theorem split_cell {A m k l H n : ℕ} (hn : 0 < n)
    (children : ∀ u v : Fin n, Cell A m (k+H*u.val) (l+H*v.val) (H*n)) :
    Cell A m k l H := by
  intro u v
  let i : Fin n := ⟨u%n, Nat.mod_lt _ hn⟩
  let j : Fin n := ⟨v%n, Nat.mod_lt _ hn⟩
  have hh := children i j (u/n) (v/n)
  have lift (a t : ℕ) : a + H*(t%n) + H*n*(t/n) = a+H*t := by
    calc
      _ = a + H*(t%n+n*(t/n)) := by ring
      _ = a + H*t := by rw [Nat.mod_add_div]
  simpa only [i,j,lift] using hh

end Erdos203Work.StripeCertificate
