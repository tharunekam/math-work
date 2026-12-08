import lemmas.PrimitiveFermat

/-! Successors for the base-nine covering of the second-root-250 channel.
The same prime gives the exact return order, odd valuation and size bound. -/
namespace SunBaseNine

open PrimitiveSelector

structure Edge (p q : Nat) : Prop where
  prime : PrimeByDivisors q
  inert : q % 4 = 3
  growth : 2*p+1 ≤ q
  plus : q ∣ 3^p+1
  unit : q.Coprime 9
  order : ∀ d : Nat, 9^d % q = 1 ↔ p ∣ d
  valuation : ∃ k u : Nat, q.Coprime u ∧ 9^p = 1+q^(2*k+1)*u ∧ q^(2*k+2) ≤ 3^(2*p)

private theorem primeUnit {q a : Nat} (hq : PrimeByDivisors q) (hn : ¬ q ∣ a) :
    q.Coprime a := by
  rcases hq.2 (q.gcd a) (Nat.gcd_dvd_left q a) with h | h
  · exact h
  · exact False.elim (hn (h ▸ Nat.gcd_dvd_right q a))

/-- Returns are closed under taking the greatest common divisor of exponents.
Euclidean division subtracts a whole number of copies of a return. -/
private theorem gcdReturn {q : Nat} (hq : 1 < q) (a b : Nat)
    (ha : 9^a % q = 1) (hb : 9^b % q = 1) : 9^(a.gcd b) % q = 1 := by
  induction a, b using Nat.gcd.induction with
  | H0 b => simpa using hb
  | H1 a b _ ih =>
    have period : (9^a)^(b/a) % q = 1 := by
      rw [Nat.pow_mod, ha, Nat.one_pow, Nat.mod_eq_of_lt hq]
    have remn : 9^(b%a) % q = 1 := by
      calc
        _ = ((9^a)^(b/a)*9^(b%a))%q := by
          rw [Nat.mul_mod, period, Nat.one_mul, Nat.mod_mod]
        _ = 9^b%q := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
        _ = 1 := hb
    rw [Nat.gcd_rec]
    exact ih remn ha

private theorem threePowResidue (j : Nat) : 3^(4*j+3)%16 = 11 := by
  rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (3^4)]
  simp

/-- Every prime p congruent to 3 modulo 4 has a larger inert successor.
We extract an odd-valuation prime of (3^p+1)/4, whose residue is 3 modulo 4. -/
theorem existsEdge {p : Nat} (pr : PrimeByDivisors p) (inert : p % 4 = 3) :
    ∃ q, Edge p q := by
  have powpos : 0 < 3^p := Nat.pow_pos (by decide)
  have r16 := threePowResidue (p/4)
  rw [show 4*(p/4)+3=p by omega] at r16
  let F := (3^p+1)/4
  have hF : 4*F = 3^p+1 := by dsimp [F]; omega
  have f4 : F%4=3 := by dsimp [F]; omega
  obtain ⟨q,hq,h4,k,u,fac,indiv⟩ := existsOddInertFactor F f4
  have qpos := hq.1
  have qF : q ∣ F := by
    rw [fac, Nat.pow_succ]
    exact Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
  have plus : q ∣ 3^p+1 := hF ▸ Nat.dvd_trans qF (Nat.dvd_mul_left _ _)
  have noTwo : ¬ q ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have coTwo := primeUnit hq noTwo
  have coFour : q.Coprime 4 := Nat.coprime_mul_iff_right.mpr ⟨coTwo,coTwo⟩
  have noPred : ¬ q ∣ 3^p-1 := by
    intro h
    have add : 3^p+1 = (3^p-1)+2 := by omega
    exact noTwo ((Nat.dvd_add_iff_right h).mpr (add ▸ plus))
  have noThree : ¬ q ∣ 3 := by
    intro h
    have hp : p = (p-1)+1 := by omega
    have hd : q ∣ 3^p := by rw [hp,Nat.pow_succ]; exact Nat.dvd_trans h (Nat.dvd_mul_left _ _)
    have bad := (Nat.dvd_add_iff_right hd).mpr plus
    have := Nat.le_of_dvd (by decide : 0<1) bad
    omega
  have unit3 := primeUnit hq noThree
  have unit9 : q.Coprime 9 := Nat.coprime_mul_iff_right.mpr ⟨unit3,unit3⟩
  let v := (4*u)*(3^p-1)
  have vunit : q.Coprime v := Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_mul_iff_right.mpr ⟨coFour,primeUnit hq indiv⟩,primeUnit hq noPred⟩
  have identity : 9^p = 1+q^(2*k+1)*v := by
    have zz : 9^p = (3^p)*(3^p) := Nat.mul_pow 3 3 p
    have hh : (3^p)*(3^p) = 1+(3^p+1)*(3^p-1) := by
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le powpos
      rw [ht]
      simp [Nat.add_mul,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega
    rw [zz,hh,← hF,fac]
    dsimp [v]
    congr 1
    ac_rfl
  have size : q^(2*k+2) ≤ 3^(2*p) := by
    have fpos : 0 < F := by omega
    have a := Nat.le_of_dvd fpos qF
    have b := Nat.le_of_dvd fpos (show q^(2*k+1) ∣ F from ⟨u,fac⟩)
    have z : F ≤ 3^p := by omega
    calc
      _ = q^(2*k+1)*q := Nat.pow_succ _ _
      _ ≤ 3^p*3^p := Nat.mul_le_mul (Nat.le_trans b z) (Nat.le_trans a z)
      _ = _ := by rw [← Nat.pow_add]; congr 1; omega
  have ret : 9^p % q = 1 := by
    rw [identity,Nat.pow_succ]
    have hd : q ∣ (q^(2*k)*q)*v := Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt qpos]
  have noOne : 9%q ≠ 1 := by
    intro h
    have eq := Nat.div_add_mod 9 q
    have dv : q ∣ 8 := ⟨9/q,by omega⟩
    have co8 : q.Coprime 8 := Nat.coprime_mul_iff_right.mpr ⟨coFour,coTwo⟩
    have bad := Nat.dvd_gcd (Nat.dvd_refl q) dv
    change q.gcd 8 = 1 at co8
    rw [co8] at bad
    have := Nat.le_of_dvd (by decide : 0<1) bad
    omega
  have order (d : Nat) : 9^d % q = 1 ↔ p ∣ d := by
    constructor
    · intro h
      have hg := gcdReturn qpos p d ret h
      rcases pr.2 (p.gcd d) (Nat.gcd_dvd_left p d) with one | eq
      · exact False.elim (noOne (by simpa [one] using hg))
      · exact eq ▸ Nat.gcd_dvd_right p d
    · rintro ⟨t,rfl⟩
      rw [Nat.pow_mul,Nat.pow_mod,ret,Nat.one_pow,Nat.mod_eq_of_lt qpos]
  have noNine : ¬ q ∣ 9 := fun h => noThree (unit3.dvd_of_dvd_mul_left (show q ∣ 3*3 from h))
  obtain ⟨j,hj⟩ := (order (q-1)).mp (fermatPrimeByDivisors hq 9 noNine)
  have two : 2 ≤ j := by
    by_cases h : j=0
    · simp [h] at hj; omega
    by_cases h : j=1
    · simp [h] at hj; omega
    omega
  have := Nat.mul_le_mul_left p two
  exact ⟨q, hq, h4, by omega, plus, unit9, order, k, v, vunit, identity, size⟩

/-- Iterating one choice of successor fixes a chain independently of any
later cutoff or choice of exponent digits. -/
abbrev Seed := {p : Nat // PrimeByDivisors p ∧ p % 4 = 3}

private noncomputable def nextSeed (s : Seed) : Seed :=
  let h := existsEdge s.property.1 s.property.2
  ⟨Classical.choose h, (Classical.choose_spec h).prime, (Classical.choose_spec h).inert⟩

noncomputable def chain (s : Seed) : Nat → Seed
  | 0 => s
  | j+1 => nextSeed (chain s j)

theorem chain_edge (s : Seed) (j : Nat) : Edge (chain s j).val (chain s (j+1)).val :=
  Classical.choose_spec (existsEdge (chain s j).property.1 (chain s j).property.2)

theorem chain_increases (s : Seed) (j : Nat) : (chain s j).val < (chain s (j+1)).val := by
  have h := (chain_edge s j).growth
  omega

theorem seed_le (s : Seed) (j : Nat) : s.val ≤ (chain s j).val := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => exact Nat.le_trans ih (Nat.le_of_lt (chain_increases s j))

#print axioms existsEdge
#print axioms chain_edge
#print axioms chain_increases
#print axioms seed_le
end SunBaseNine
