import lemmas.SquareDenominatorBound

namespace SquareAdditiveSearch

private theorem coprimeTwoOfOdd {a : Nat} (odd : a%2=1) : Nat.Coprime 2 a := by
  change Nat.gcd 2 a = 1
  rw [Nat.gcd_rec 2 a, odd]
  decide

private theorem oneFactor {a b n : Nat} (small : a%4≠0)
    (h : 2^(n+1) ∣ a*b) : 2^n ∣ b := by
  by_cases odd : a%2=1
  · have prev : 2^n ∣ 2^(n+1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ _
    exact ((coprimeTwoOfOdd odd).pow_left n).dvd_of_dvd_mul_left (Nat.dvd_trans prev h)
  · let t := a/2
    have eq : a=2*t := by dsimp [t]; omega
    have ot : t%2=1 := by dsimp [t]; omega
    have reduced : 2^n ∣ t*b := by
      rw [Nat.pow_succ, Nat.mul_comm (2^n) 2, eq, Nat.mul_assoc] at h
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) h
    exact ((coprimeTwoOfOdd ot).pow_left n).dvd_of_dvd_mul_left reduced

/-- If the anchor is odd, the two signed factors together can lose at most one
power of two when locating the entire remaining power in a single factor. -/
theorem twoPowerSigned {u v n : Nat} (odd : u%2=1) (le : u≤v)
    (h : 2^(n+1) ∣ (v-u)*(v+u)) : 2^n ∣ v-u ∨ 2^n ∣ v+u := by
  by_cases a : (v-u)%4=0
  · have b : (v+u)%4≠0 := by omega
    exact Or.inl (oneFactor b (by rwa [Nat.mul_comm]))
  · exact Or.inr (oneFactor a h)

/-- A power-of-two denominator block at an odd common root is bounded by four
times the column span times the complementary squared cofactor. -/
theorem even_denominator_bound {k h D E u v w : Nat} (odd : u%2=1)
    (hh : 0<h) (hd : 0<D) (de : D<E)
    (first : v^2=u^2+D*(2^k*h)^2) (second : w^2=u^2+E*(2^k*h)^2) :
    (2^k)^2 ≤ 4*(E*h^2) := by
  cases k with
  | zero =>
    have pos := Nat.mul_pos (show 0<E by omega) (Nat.pow_pos hh (n:=2))
    simp only [Nat.pow_zero,Nat.one_pow]
    omega
  | succ j =>
    let n := 2*j+1
    have high : 2*(j+1)=n+1 := by dsimp [n]; omega
    have scale : 2^(2*(j+1)) = 2*2^n := by rw [high,Nat.pow_succ,Nat.mul_comm]
    have uv := clearedGapFactors (by decide : 0<2) hh hd first
    have uw := clearedGapFactors (by decide : 0<2) hh (show 0<E by omega) second
    have assign {t L : Nat} (lt : u<t) (f : (t-u)*(t+u)=2^(2*(j+1))*L) :
        2^n ∣ t-u ∨ 2^n ∣ t+u :=
      twoPowerSigned odd (Nat.le_of_lt lt) ⟨L,by rwa [← high]⟩
    have reorder (L : Nat) : 2^(2*(j+1))*L = 2^n*(2*L) := by rw [scale]; ac_rfl
    have strict := Nat.mul_lt_mul_of_pos_right de (Nat.pow_pos hh (n:=2))
    have twice := Nat.mul_lt_mul_of_pos_left strict (by decide : 0<2)
    have bound := common_root_block_bound (Nat.two_pow_pos n) uv.1 uw.1 (Nat.ne_of_lt twice)
      (uv.2.trans (reorder _)) (uw.2.trans (reorder _)) (assign uv.1 uv.2) (assign uw.1 uw.2)
    rw [Nat.max_eq_right (Nat.le_of_lt twice)] at bound
    rw [← Nat.pow_mul,Nat.mul_comm (j+1) 2,scale]
    omega

private theorem oddCannotMultiplyEven {r s : Nat} (par : r%2=s%2) (even : 2∣r*s) :
    r%2=0 ∧ s%2=0 := by
  have e := Nat.mod_eq_zero_of_dvd even
  rw [Nat.mul_mod,par] at e
  by_cases hs : s%2=0
  · exact ⟨par.trans hs,hs⟩
  · have hs' : s%2=1 := by omega
    simp [hs'] at e

/-- With denominator twice an odd prime power, the halved signed factors have
product exactly D times that prime power squared. The entire odd power is
carried by one half-factor and the half-factors differ by the common root. -/
theorem halfFactorAllocation {p k u v D : Nat}
    (prime : 1<p ∧ ∀ d : Nat, d∣p → d=1 ∨ d=p) (odd : p%2=1)
    (unit : p.Coprime u) (hd : 0<D) (eqn : v^2=u^2+D*(2*p^k)^2) :
    ((v-u)/2)*((v+u)/2) = D*(p^k)^2 ∧
    (v+u)/2-(v-u)/2 = u ∧
    (p^(2*k) ∣ (v-u)/2 ∨ p^(2*k) ∣ (v+u)/2) := by
  have pos : 0 < p^k := Nat.pow_pos (by have := prime.1; omega)
  have src : v^2=u^2+D*(2^1*p^k)^2 := by simpa using eqn
  obtain ⟨lt,f⟩ := clearedGapFactors (by decide : 0<2) pos hd src
  have prod : (v-u)*(v+u)=4*(D*(p^k)^2) := f
  have ev : 2 ∣ (v-u)*(v+u) := ⟨2*(D*(p^k)^2), by rw [prod]; omega⟩
  obtain ⟨e1,e2⟩ := oddCannotMultiplyEven (show (v-u)%2=(v+u)%2 by omega) ev
  let r := (v-u)/2
  let s := (v+u)/2
  have er : v-u = 2*r := by dsimp [r]; omega
  have es : v+u = 2*s := by dsimp [s]; omega
  have cancel : 4*(r*s)=4*(D*(p^k)^2) := by
    calc 4*(r*s) = (2*r)*(2*s) := by
          change (2*2)*(r*s) = _
          ac_rfl
         _ = _ := by rwa [← er, ← es]
  have full : r*s=D*(p^k)^2 := Nat.eq_of_mul_eq_mul_left (by decide : 0<4) cancel
  refine ⟨full,by omega,?_⟩
  have alt : (v-u)*(v+u)=p^(2*k)*(4*D) := by
    rw [prod, ← Nat.pow_mul, Nat.mul_comm k 2]
    ac_rfl
  have sides := primePowerSigned (k:=k) prime odd unit (Nat.le_of_lt lt) ⟨_,alt⟩
  have cp := ((coprimeTwoOfOdd odd).symm).pow_left (2*k)
  rcases sides with x|x
  · exact Or.inl (cp.dvd_of_dvd_mul_left (er ▸ x))
  · exact Or.inr (cp.dvd_of_dvd_mul_left (es ▸ x))

#print axioms twoPowerSigned
#print axioms even_denominator_bound
#print axioms halfFactorAllocation

end SquareAdditiveSearch
