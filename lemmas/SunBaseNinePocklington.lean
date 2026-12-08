import lemmas.PrimitiveInertFactor

/-! The full-factorization form of Pocklington's criterion, over natural numbers. -/
namespace SunBaseNinePocklington
open PrimitiveSelector

private theorem least (P : Nat → Prop) (n : Nat) (hn : P n) :
    ∃ d, P d ∧ ∀ k, P k → d ≤ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ k, k < n ∧ P k
    · obtain ⟨k,hk,h⟩ := smaller
      exact ih k hk h
    · exact ⟨n,hn,fun k hk => Nat.le_of_not_gt (fun h => smaller ⟨k,h,hk⟩)⟩

private theorem primeFactor {n : Nat} (hn : 1 < n) : ∃ r, PrimeByDivisors r ∧ r ∣ n := by
  obtain ⟨r,⟨hr,hrn⟩,hmin⟩ := least (fun d => 1 < d ∧ d ∣ n) n ⟨hn,Nat.dvd_refl n⟩
  refine ⟨r,⟨hr,?_⟩,hrn⟩
  intro d hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  · have dn : d ≠ 0 := by intro e; subst d; simp at hd; omega
    exact Or.inr (Nat.le_antisymm (Nat.le_of_dvd (by omega) hd)
      (hmin d ⟨by omega, Nat.dvd_trans hd hrn⟩))

private theorem primeDvdMul {q x y : Nat} (hq : PrimeByDivisors q) (hd : q ∣ x*y) :
    q ∣ x ∨ q ∣ y := by
  obtain ⟨r,s,hr,hs,hrs⟩ := Nat.dvd_mul.mp hd
  rcases hq.2 r ⟨s, hrs.symm⟩ with h | h
  · subst r; simp at hrs; exact Or.inr (hrs ▸ hs)
  · exact Or.inl (h ▸ hr)

private theorem primeDvdPow {q a : Nat} (hq : PrimeByDivisors q) (e : Nat) (hd : q ∣ a^e) :
    q ∣ a := by
  induction e with
  | zero =>
    have h := Nat.le_of_dvd (by decide : 0 < 1) (by simpa using hd : q ∣ 1)
    have := hq.1
    omega
  | succ e ih =>
    rw [Nat.pow_succ] at hd
    exact (primeDvdMul hq hd).elim ih id

private theorem primeInList (fs : List (Nat × Nat)) {q : Nat} (hq : PrimeByDivisors q)
    (hfs : ∀ f ∈ fs, PrimeByDivisors f.1)
    (hd : q ∣ (fs.map (fun f => f.1^f.2)).prod) : ∃ f ∈ fs, f.1 = q := by
  induction fs with
  | nil =>
    have h := Nat.le_of_dvd (by decide : 0 < 1) (by simpa using hd : q ∣ 1)
    have := hq.1
    omega
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases primeDvdMul hq hd with first | rest
    · have h := (hfs f List.mem_cons_self).2 q (primeDvdPow hq f.2 first)
      exact ⟨f,List.mem_cons_self,(h.resolve_left (Nat.ne_of_gt hq.1)).symm⟩
    · obtain ⟨g,hg,eq⟩ := ih (fun f hf => hfs f (List.mem_cons_of_mem _ hf)) rest
      exact ⟨g,List.mem_cons_of_mem _ hg,eq⟩

private theorem dividesPeriod {r a o e : Nat} (hr : 1 < r) (ho : 0 < o)
    (hit : a^o%r = 1) (minimal : ∀ k, (0 < k ∧ a^k%r = 1) → o ≤ k)
    (he : a^e%r = 1) : o ∣ e := by
  have power : (a^o)^(e/o)%r = 1 := by
    rw [Nat.pow_mod,hit,Nat.one_pow,Nat.mod_eq_of_lt hr]
  have rem : a^(e%o)%r = a^e%r := by
    conv => rhs; rw [← Nat.mod_add_div e o,Nat.pow_add,Nat.pow_mul]
    rw [Nat.mul_mod,power,Nat.mul_one,Nat.mod_mod]
  by_cases zero : e%o = 0
  · exact Nat.dvd_of_mod_eq_zero zero
  · have lo := minimal (e%o) ⟨by omega,rem.trans he⟩
    have hi := Nat.mod_lt e ho
    omega

/-- A Lucas witness of full order at every prime divisor forces `n` to be prime. -/
theorem primality {n a : Nat} (fs : List (Nat × Nat))
    (fermatAt : ∀ r, PrimeByDivisors r → r ∣ n → ¬ r ∣ a → a^(r-1)%r = 1)
    (hn : 1 < n)
    (hunit : n.gcd a = 1) (hfac : (fs.map (fun f => f.1^f.2)).prod = n-1)
    (hprimes : ∀ f ∈ fs, PrimeByDivisors f.1) (hit : a^(n-1)%n = 1)
    (hsteps : ∀ f ∈ fs, n.gcd ((a^((n-1)/f.1)%n) + n - 1) = 1) : PrimeByDivisors n := by
  have factorEq (r : Nat) (hr : PrimeByDivisors r) (hrn : r ∣ n) : r = n := by
    have hr1 := hr.1
    have hu : ¬r ∣ a := by
      intro hd
      have h := Nat.dvd_gcd hrn hd
      rw [hunit] at h
      have := Nat.le_of_dvd (by decide : 0 < 1) h
      omega
    have fermat := fermatAt r hr hrn hu
    have big : a^(n-1)%r = 1 := by
      rw [← Nat.mod_mod_of_dvd _ hrn,hit,Nat.mod_eq_of_lt hr1]
    obtain ⟨o,⟨opos,ohit⟩,omin⟩ := least (fun d => 0 < d ∧ a^d%r=1) (n-1) ⟨by omega,big⟩
    have ⟨k,hk⟩ := dividesPeriod hr1 opos ohit omin big
    have other := dividesPeriod hr1 opos ohit omin fermat
    have keq : k = 1 := by
      apply Decidable.byContradiction
      intro bad
      have knz : k ≠ 0 := by intro z; rw [z,Nat.mul_zero] at hk; omega
      obtain ⟨q,hq,u,hqu⟩ := primeFactor (show 1 < k by omega)
      have rearrange : n-1 = q*(o*u) := by rw [hk,hqu]; ac_rfl
      have qdiv : q ∣ n-1 := ⟨o*u,rearrange⟩
      rw [← hfac] at qdiv
      obtain ⟨f,hf,feq⟩ := primeInList fs hq hprimes qdiv
      have qpos : 0 < q := Nat.lt_trans (by decide) hq.1
      have exp : (n-1)/f.1 = o*u := by rw [feq,rearrange,Nat.mul_div_cancel_left _ qpos]
      have one : (a^((n-1)/f.1)%n)%r = 1 := by
        rw [Nat.mod_mod_of_dvd _ hrn,exp,Nat.pow_mul,Nat.pow_mod,ohit,Nat.one_pow,
          Nat.mod_eq_of_lt hr1]
      let v := a^((n-1)/f.1)%n
      have shape : v = 1 + r*(v/r) := by
        have h := Nat.mod_add_div v r
        change v%r=1 at one
        omega
      have relation : v + n - 1 = r*(v/r) + n := by omega
      have rd : r ∣ v+n-1 := by
        rw [relation]
        exact Nat.dvd_add (Nat.dvd_mul_right _ _) hrn
      have both := Nat.dvd_gcd hrn rd
      change r ∣ n.gcd ((a^((n-1)/f.1)%n)+n-1) at both
      rw [hsteps f hf] at both
      have := Nat.le_of_dvd (by decide : 0 < 1) both
      omega
    rw [keq,Nat.mul_one] at hk
    have lo := Nat.le_of_dvd (by omega : 0 < r-1) other
    have hi := Nat.le_of_dvd (by omega : 0 < n) hrn
    omega
  refine ⟨hn,?_⟩
  intro d hd
  by_cases one : d = 1
  · exact Or.inl one
  · have dn : d ≠ 0 := by intro e; subst d; simp at hd; omega
    obtain ⟨r,hr,hrd⟩ := primeFactor (show 1 < d by omega)
    have eq := factorEq r hr (Nat.dvd_trans hrd hd)
    exact Or.inr (Nat.dvd_antisymm hd (eq ▸ hrd))

end SunBaseNinePocklington

#print axioms SunBaseNinePocklington.primality
