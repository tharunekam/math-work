import ElementaryWitnesses

/-! # Fermat's little theorem for base two

For p = 2m + 1 the first half of the doubled residues is even, and the
second half reduces to the odd residues. Their product is (p-1)! modulo p.
The elementary primality criterion permits cancellation of the factorial.
-/

namespace E1052Simultaneous

private def prodN (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | j+1 => prodN f j * f j

private theorem prodN_split (f : Nat → Nat) (n m : Nat) :
    prodN f (n+m) = prodN f n * prodN (fun j => f (n+j)) m := by
  induction m with
  | zero => simp [prodN]
  | succ m ih =>
    rw [Nat.add_succ, prodN, ih, prodN, Nat.mul_assoc]

private theorem prodN_scale (f : Nat → Nat) (n a : Nat) :
    prodN (fun j => a * f j) n = a ^ n * prodN f n := by
  induction n with
  | zero => simp [prodN]
  | succ n ih =>
    rw [prodN, ih, Nat.pow_succ, prodN]
    ac_rfl

private theorem prodN_mod_congr {f g : Nat → Nat} (n p : Nat)
    (h : ∀ i, i < n → f i % p = g i % p) : prodN f n % p = prodN g n % p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prodN, prodN, Nat.mul_mod, (ih (fun i hi => h i (by omega))), h n (by omega),
      ← Nat.mul_mod]

private theorem even_odd_prod (m : Nat) :
    prodN (fun i => 2 * (i+1)) m * prodN (fun i => 2*i+1) m =
      prodN (fun i => i+1) (2*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hs : 2 * (m+1) = 2*m+2 := by omega
    rw [hs, prodN, prodN, prodN, prodN, ← ih]
    have hh : 2 * (m+1) = 2*m+2 := by omega
    rw [hh]
    change (prodN _ m * (2*m+2)) * (prodN _ m * (2*m+1)) =
      ((prodN _ m * prodN _ m) * (2*m+1)) * (2*m+2)
    ac_rfl

private theorem doubling (m : Nat) :
    (2 ^ (2*m) * prodN (fun i => i+1) (2*m)) % (2*m+1) =
      prodN (fun i => i+1) (2*m) % (2*m+1) := by
  rw [← prodN_scale, show 2*m = m+m from by omega, prodN_split]
  have hshift : prodN (fun j => 2 * (m+j+1)) m % (m+m+1) =
      prodN (fun j => 2*j+1) m % (m+m+1) := by
    apply prodN_mod_congr
    intro j _
    rw [show 2 * (m+j+1) = (2*j+1) + (m+m+1) from by omega, Nat.add_mod_right]
  calc
    _ = (prodN (fun i => 2*(i+1)) m * prodN (fun j => 2*j+1) m) % (m+m+1) := by
      rw [Nat.mul_mod, hshift, ← Nat.mul_mod]
    _ = _ := by rw [even_odd_prod, show 2*m = m+m from by omega]

private theorem coprime_below {p : Nat} (hp : IsPrimeDivisor p) {k : Nat}
    (hk : 0 < k) (hlt : k < p) : p.Coprime k := by
  rcases hp.2 _ (Nat.gcd_dvd_left p k) with h | h
  · exact h
  · have hd := Nat.gcd_dvd_right p k
    rw [h] at hd
    have := Nat.le_of_dvd hk hd
    omega

private theorem coprime_prod {p : Nat} (hp : IsPrimeDivisor p) (n : Nat) (hn : n < p) :
    p.Coprime (prodN (fun i => i+1) n) := by
  induction n with
  | zero => exact Nat.coprime_one_right p
  | succ n ih =>
    exact (ih (by omega)).mul_right (coprime_below (k := n+1) hp (Nat.succ_pos n) hn)

theorem fermat_two {p : Nat} (hp : IsPrimeDivisor p) (h2 : 2 < p) :
    2 ^ (p-1) % p = 1 := by
  let m := p / 2
  have odd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with hz | ho
    · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero hz) with h | h <;> omega
    · exact ho
  have he : p = 2*m+1 := by dsimp [m]; omega
  have hs : p-1 = 2*m := by omega
  have hprod := doubling m
  rw [← he, ← hs] at hprod
  have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hprod)
  have heq : 2 ^ (p-1) * prodN (fun i => i+1) (p-1) - prodN (fun i => i+1) (p-1) =
      (2 ^ (p-1)-1) * prodN (fun i => i+1) (p-1) := by rw [Nat.sub_mul, Nat.one_mul]
  rw [heq] at hd
  have hdiv := (coprime_prod hp (p-1) (by omega)).dvd_of_dvd_mul_right hd
  obtain ⟨k, hk⟩ := hdiv
  have hpw : 0 < 2 ^ (p-1) := Nat.pow_pos (by decide)
  have hz : 2 ^ (p-1) = 1 + p*k := by omega
  rw [hz, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

#print axioms fermat_two

end E1052Simultaneous
