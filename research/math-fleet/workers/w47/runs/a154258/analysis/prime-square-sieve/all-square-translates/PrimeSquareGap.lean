module
prelude
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Omega
public import Init.ByCases
public import Init.RCases

@[expose] public section
namespace SunA154258.PrimeSquareGap

/-- The elementary characterization of a natural prime by its divisors. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- The product skips the center, which would share a factor with the prescribed residue. -/
def modulus (a : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => modulus a k * (a*a-(k+1)) * (a*a+(k+1))

private theorem local_coprime {a d : Nat} (ha : Prime a) (hd : 0<d) (small : d<a) :
    a.Coprime (a*a-d) ∧ a.Coprime (a*a+d) := by
  have sq : a ≤ a*a := Nat.le_mul_of_pos_right a (by omega)
  have divides : a ∣ a*a := Nat.dvd_mul_right _ _
  have impossible : ¬a∣d := fun h => Nat.not_le_of_gt small (Nat.le_of_dvd hd h)
  have co (n : Nat) (miss : ¬a∣n) : a.Coprime n := by
    apply Nat.gcd_eq_one_iff.mpr
    intro x xa xn
    rcases ha.2 x xa with one | same
    · exact one
    · exact False.elim (miss (same ▸ xn))
  constructor
  · exact co _ (fun h => impossible ((Nat.dvd_sub_iff_right (by omega) divides).mp h))
  · exact co _ (fun h => impossible ((Nat.dvd_add_iff_right divides).mpr h))

theorem modulus_spec (a B : Nat) (ha : Prime a) (small : B+2<a) :
    0<modulus a B ∧ a.Coprime (modulus a B) ∧
      ∀ d, 0<d → d≤B → (a*a-d)∣modulus a B ∧ (a*a+d)∣modulus a B := by
  induction B with
  | zero =>
    exact ⟨Nat.zero_lt_one, Nat.gcd_one_right _, fun d h j => by omega⟩
  | succ k ih =>
    obtain ⟨pos,co,factors⟩ := ih (by omega)
    obtain ⟨left,right⟩ := local_coprime (d:=k+1) ha (by omega) (by omega)
    have sq := Nat.le_mul_of_pos_right a (show 0<a by omega)
    refine ⟨Nat.mul_pos (Nat.mul_pos pos (by omega)) (by omega), (co.mul_right left).mul_right right, ?_⟩
    intro d hd hb
    by_cases eq : d=k+1
    · subst d
      exact ⟨Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _, Nat.dvd_mul_left _ _⟩
    · obtain ⟨l,r⟩ := factors d hd (by omega)
      exact ⟨Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd l _) _,
             Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd r _) _⟩

private theorem composite_of_factor {x n : Nat} (lo : 1<x) (hi : x<n) (dvd : x∣n) :
    ¬Prime n := by
  intro hp
  rcases hp.2 x dvd with one | same <;> omega

/-- Every sufficiently large root in the reduced residue class has a prime-free square neighborhood. -/
theorem progression_gap (a B m : Nat) (ha : Prime a) (small : B+2<a) (large : a<m)
    (cong : m % modulus a B = a % modulus a B) :
    ∀ n, m*m-B≤n → n≤m*m+B → ¬Prime n := by
  obtain ⟨_,_,fac⟩ := modulus_spec a B ha small
  have lb := Nat.le_mul_of_pos_right a (show 0<a by omega)
  have grow := Nat.mul_self_lt_mul_self large
  have sqmod : (m*m) % modulus a B = (a*a) % modulus a B := by
    rw [Nat.mul_mod m m, Nat.mul_mod a a, cong]
  have all : modulus a B ∣ m*m-a*a := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq sqmod)
  intro n low high
  by_cases eq : n=m*m
  · subst n
    apply composite_of_factor (x:=m) (by omega) _ (Nat.dvd_mul_right _ _)
    have g := Nat.mul_lt_mul_of_pos_right (show 1<m by omega) (show 0<m by omega)
    simpa using g
  by_cases before : n<m*m
  · let d := m*m-n
    have hd : 0<d := by dsimp [d]; omega
    have bd : d≤B := by dsimp [d]; omega
    have dv := Nat.dvd_trans (fac d hd bd).1 all
    have value : n=(a*a-d)+(m*m-a*a) := by dsimp [d]; omega
    exact composite_of_factor (x:=a*a-d) (by omega) (by omega) (value ▸ Nat.dvd_add (Nat.dvd_refl _) dv)
  · let d := n-m*m
    have hd : 0<d := by dsimp [d]; omega
    have bd : d≤B := by dsimp [d]; omega
    have dv := Nat.dvd_trans (fac d hd bd).2 all
    have value : n=(a*a+d)+(m*m-a*a) := by dsimp [d]; omega
    exact composite_of_factor (x:=a*a+d) (by omega) (by omega) (value ▸ Nat.dvd_add (Nat.dvd_refl _) dv)

/-- Dirichlet's theorem on primes in reduced residue classes supplies arbitrarily large prime roots. -/
theorem unbounded (ap : ∀ (q a L : Nat), q≠0 → a.Coprime q →
    ∃ p, L<p ∧ Prime p ∧ p%q=a%q) (B L : Nat) :
    ∃ m, L<m ∧ Prime m ∧ ∀ n, m*m-B≤n → n≤m*m+B → ¬Prime n := by
  obtain ⟨a,small,ha,_⟩ := ap 1 1 (B+2) (by decide) (by decide)
  obtain ⟨pos,co,_⟩ := modulus_spec a B ha small
  obtain ⟨m,large,hm,cong⟩ := ap (modulus a B) a (L+a) (by omega) co
  exact ⟨m,by omega,hm,progression_gap a B m ha small (by omega) cong⟩

#print axioms modulus_spec
#print axioms progression_gap
#print axioms unbounded
end SunA154258.PrimeSquareGap
