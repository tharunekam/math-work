import SunRayInert

/-! Simultaneous inert-prime obstructions in a 3-by-3 grid of Sun offsets.
The powers of two stay fixed while the powers of 3 and 5 each advance twice. -/
namespace SunOddGrid
open SunRayInert

private theorem unit_of_prime {p m : Nat} (prime : PrimeByDivisors p) (h : ¬p∣m) :
    p.Coprime m := by
  rcases prime.2 (p.gcd m) (Nat.gcd_dvd_left p m) with a | a
  · exact a
  · exact False.elim (h (a ▸ Nat.gcd_dvd_right p m))

private theorem units {p : Nat} (prime : PrimeByDivisors p) (hp : p%4=3) (ne : p≠3)
    (a b c d : Nat) : p.Coprime (46800*(4^a*9^b)) ∧ p.Coprime (46800*(4^c*25^d)) := by
  have small (z) (mem : z=2 ∨ z=3 ∨ z=5 ∨ z=13) : p.Coprime z := by
    apply unit_of_prime prime
    intro h
    have pos : 0<z := by omega
    have bound := Nat.le_of_dvd pos h
    have table : ∀ x : Fin 14, x.val%4=3 → x.val≠3 →
        ¬(x.val∣2 ∨ x.val∣3 ∨ x.val∣5 ∨ x.val∣13) := by decide +kernel
    apply table ⟨p,by omega⟩ hp ne
    rcases mem with rfl|rfl|rfl|rfl <;> simp_all
  have u₂ := small 2 (Or.inl rfl)
  have u₃ := small 3 (by decide)
  have u₅ := small 5 (by decide)
  have u₁₃ := small 13 (by decide)
  have K : p.Coprime 46800 :=
    (((u₂.pow_right 4).mul_right (u₃.pow_right 2)).mul_right (u₅.pow_right 2)).mul_right u₁₃
  have u₄ : p.Coprime 4 := u₂.pow_right 2
  have u₉ : p.Coprime 9 := u₃.pow_right 2
  have u₂₅ : p.Coprime 25 := u₅.pow_right 2
  exact ⟨K.mul_right ((u₄.pow_right a).mul_right (u₉.pow_right b)),
    K.mul_right ((u₄.pow_right c).mul_right (u₂₅.pow_right d))⟩

def AtMostOne (p r s t : Nat) : Prop :=
  (p∣r → ¬p∣s) ∧ (p∣r → ¬p∣t) ∧ (p∣s → ¬p∣t)

def hitCount (p r s t : Nat) : Nat :=
  (if p∣r then 1 else 0)+(if p∣s then 1 else 0)+(if p∣t then 1 else 0)

private theorem count_le {p r s t : Nat} (one : AtMostOne p r s t) : hitCount p r s t ≤ 1 := by
  rcases one with ⟨rs,rt,st⟩
  by_cases a : p∣r <;> by_cases b : p∣s <;> by_cases c : p∣t <;> simp_all [hitCount]

private theorem at_most_one {p T r s t k l : Nat} (hp : 1<p) (unit : p.Coprime (46800*T))
    (e : r=s+k*T) (f : s=t+l*T) (du : k∣46800) (dv : l∣46800)
    (dw : k+l∣46800) : AtMostOne p r s t := by
  have separate (x y z : Nat) (rel : x=y+z*T) (div : z∣46800) (hx : p∣x) (hy : p∣y) : False := by
    have d := (Nat.dvd_add_iff_right hy).mpr (rel ▸ hx)
    have forbidden := Nat.dvd_trans d (Nat.mul_dvd_mul_right div T)
    have one : p∣1 := unit.dvd_of_dvd_mul_left (by simpa using forbidden)
    have le := Nat.le_of_dvd (by decide : 0<1) one
    omega
  exact ⟨separate r s k e du,
    separate r t (k+l) (by rw [e,f,Nat.add_mul]; omega) dw,
    separate s t l f dv⟩

/-- In any row of the odd-exponent grid, an inert prime other than 3 hits
at most one cell. The same is true in every column. -/
theorem row_and_column {p n : Nat} (prime : PrimeByDivisors p) (inert : p%4=3)
    (ne : p≠3) (a b c d : Nat) :
    (∀ X, X+625*(4^c*25^d)≤n →
      AtMostOne p (n-(X+4^c*25^d)) (n-(X+25*(4^c*25^d))) (n-(X+625*(4^c*25^d)))) ∧
    (∀ Y, 81*(4^a*9^b)+Y≤n →
      AtMostOne p (n-(4^a*9^b+Y)) (n-(9*(4^a*9^b)+Y)) (n-(81*(4^a*9^b)+Y))) := by
  have unit := units prime inert ne a b c d
  constructor
  · intro X fit
    exact at_most_one (k:=24) (l:=600) prime.1 unit.2 (by omega) (by omega)
      (by decide) (by decide) (by decide)
  · intro Y fit
    exact at_most_one (k:=8) (l:=72) prime.1 unit.1 (by omega) (by omega)
      (by decide) (by decide) (by decide)

def rowHits (p n X T : Nat) :=
  hitCount p (n-(X+T)) (n-(X+25*T)) (n-(X+625*T))

/-- No inert prime other than 3 can divide more than three of the nine residuals. -/
theorem grid_capacity {p n : Nat} (prime : PrimeByDivisors p) (inert : p%4=3)
    (ne : p≠3) (a b c d : Nat) (fit : 81*(4^a*9^b)+625*(4^c*25^d)≤n) :
    rowHits p n (4^a*9^b) (4^c*25^d) + rowHits p n (9*(4^a*9^b)) (4^c*25^d) +
      rowHits p n (81*(4^a*9^b)) (4^c*25^d) ≤ 3 := by
  have rows := (row_and_column (n:=n) prime inert ne a b c d).1
  have x := count_le (rows (4^a*9^b) (by omega))
  have y := count_le (rows (9*(4^a*9^b)) (by omega))
  have z := count_le (rows (81*(4^a*9^b)) fit)
  unfold rowHits
  omega

/-- For the three odd second roots on a fixed row, clearing their product
certifies all their residuals, including in the seven-mod-eight input class. -/
theorem row_product {n X c d : Nat} (fit : X+625*(4^c*25^d)≤n) (h3 : ¬3∣n-(X+4^c*25^d)) :
    let r := n-(X+4^c*25^d)
    let s := n-(X+25*(4^c*25^d))
    let t := n-(X+625*(4^c*25^d))
    Clear (r*s*t) ↔ Clear r ∧ Clear s ∧ Clear t := by
  dsimp only
  have h3s : ¬3∣n-(X+25*(4^c*25^d)) := by
    intro div
    apply h3
    rw [show n-(X+4^c*25^d) = (n-(X+25*(4^c*25^d)))+3*(8*(4^c*25^d)) by omega]
    exact Nat.dvd_add div (Nat.dvd_mul_right ..)
  apply separated_product_criterion
  · rintro p ⟨prime,hp,hr⟩ hs
    by_cases e : p=3
    · exact h3 (e ▸ hr)
    · exact ((row_and_column prime hp e 0 0 c d).1 X fit).1 hr hs
  · rintro p ⟨prime,hp,hr⟩ ht
    by_cases e : p=3
    · exact h3 (e ▸ hr)
    · exact ((row_and_column prime hp e 0 0 c d).1 X fit).2.1 hr ht
  · rintro p ⟨prime,hp,hs⟩ ht
    by_cases e : p=3
    · exact h3s (e ▸ hs)
    · exact ((row_and_column prime hp e 0 0 c d).1 X fit).2.2 hs ht

/-- On this seven-mod-eight stratum the three odd-exponent residuals are all
5 modulo 8, and 3 is automatically absent. -/
theorem seven_mod_eight {n b d : Nat} (hb : 0<b) (hn : n%8=7) (h3 : n%3≠1)
    (fit : 9^b+625*25^d ≤ n) :
    let r := n-(9^b+25^d)
    let s := n-(9^b+25*25^d)
    let t := n-(9^b+625*25^d)
    r%8=5 ∧ s%8=5 ∧ t%8=5 ∧ (Clear (r*s*t) ↔ Clear r ∧ Clear s ∧ Clear t) := by
  dsimp only
  have b8 : 9^b%8=1 := by rw [Nat.pow_mod]; simp
  have d8 : 25^d%8=1 := by rw [Nat.pow_mod]; simp
  have d3 : 25^d%3=1 := by rw [Nat.pow_mod]; simp
  have b3 : 9^b%3=0 := by
    obtain ⟨k,rfl⟩ : ∃ k, b=k+1 := ⟨b-1,by omega⟩
    rw [Nat.pow_succ, Nat.mul_mod]
    simp
  have no3 : ¬3∣n-(9^b+25^d) := by omega
  refine ⟨by omega,by omega,by omega,?_⟩
  simpa only [Nat.pow_zero,Nat.one_mul] using
    (row_product (n:=n) (X:=9^b) (c:=0) (d:=d) (by simpa using fit) (by simpa using no3))

/-- Count, with multiplicities in the supplied list, divisors hitting r. -/
def factorCount (ps : List Nat) (r : Nat) : Nat :=
  (ps.filter (fun p => decide (p∣r))).length

def rowScore (ps : List Nat) (n X T : Nat) : Nat :=
  factorCount ps (n-(X+T)) + factorCount ps (n-(X+25*T)) + factorCount ps (n-(X+625*T))

private theorem score_cons (p : Nat) (ps : List Nat) (n X T : Nat) :
    rowScore (p::ps) n X T = rowHits p n X T + rowScore ps n X T := by
  unfold rowScore rowHits hitCount factorCount
  by_cases x : p∣n-(X+T) <;> by_cases y : p∣n-(X+25*T) <;>
    by_cases z : p∣n-(X+625*T) <;> simp_all <;> omega

/-- Count all incidences, not just the primes from one row. A list of k inert
primes other than 3 can cover at most 3k of the nine residuals with multiplicity. -/
theorem incident_bound (ps : List Nat) {n a b c d : Nat}
    (primes : ∀ p ∈ ps, PrimeByDivisors p ∧ p%4=3 ∧ p≠3)
    (fit : 81*(4^a*9^b)+625*(4^c*25^d)≤n) :
    rowScore ps n (4^a*9^b) (4^c*25^d) + rowScore ps n (9*(4^a*9^b)) (4^c*25^d) +
      rowScore ps n (81*(4^a*9^b)) (4^c*25^d) ≤ 3*ps.length := by
  induction ps with
  | nil => simp [rowScore,factorCount]
  | cons p ps ih =>
    obtain ⟨prime,hp,ne⟩ := primes p (List.mem_cons_self ..)
    have head := grid_capacity prime hp ne a b c d fit
    have tail := ih (fun q hq => primes q (List.mem_cons_of_mem _ hq))
    simp only [score_cons,List.length_cons]
    omega

/-- Six distinct inert primes are necessary to obstruct all nine cells with
two distinct prime factors per cell, when the supplying list is duplicate-free.
The inequality itself also holds for lists counted with multiplicity. -/
theorem six_needed (ps : List Nat) {n a b c d : Nat}
    (primes : ∀ p ∈ ps, PrimeByDivisors p ∧ p%4=3 ∧ p≠3)
    (fit : 81*(4^a*9^b)+625*(4^c*25^d)≤n)
    (two : ∀ X ∈ [4^a*9^b, 9*(4^a*9^b), 81*(4^a*9^b)],
      ∀ Y ∈ [4^c*25^d, 25*(4^c*25^d), 625*(4^c*25^d)], 2 ≤ factorCount ps (n-(X+Y))) :
    6 ≤ ps.length := by
  have each (X) (hx : X∈[4^a*9^b, 9*(4^a*9^b), 81*(4^a*9^b)]) :
      6 ≤ rowScore ps n X (4^c*25^d) := by
    have x := two X hx (4^c*25^d) (by simp)
    have y := two X hx (25*(4^c*25^d)) (by simp)
    have z := two X hx (625*(4^c*25^d)) (by simp)
    unfold rowScore
    omega
  have x := each (4^a*9^b) (by simp)
  have y := each (9*(4^a*9^b)) (by simp)
  have z := each (81*(4^a*9^b)) (by simp)
  have bound := incident_bound ps primes fit
  omega

end SunOddGrid
