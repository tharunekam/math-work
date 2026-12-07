import Mathlib

/-! Isolated W13 support: q=17, degree four, ell dividing r.
Finite arithmetic bridges and actual shift exclusions. The ordinary proof
of the factorization and exponent reduction is in README.md.
The two generic divisor lemmas below are copied from the previously
checked Mod17BranchPrime.lean (blob faababefd931b07356121171ba35e2b14d48e19e).
This source has not been kernel checked. -/
namespace W13Q17EllDivides

theorem divisor_pair_lower {m d : ℕ} (dvd : d ∣ m) (large : d*d < m) :
    2*d.divisors.card ≤ m.divisors.card := by
  classical
  obtain ⟨q,rfl⟩ := dvd
  have hd : 0 < d := by
    by_contra! hz
    have he : d=0 := by omega
    simp [he] at large
  have hq : d < q := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_left d h)) large
  have hqp : 0 < q := by omega
  let B := d.divisors.image (q*·)
  have dis : Disjoint d.divisors B := by
    rw [Finset.disjoint_left]
    intro x hx hb
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    have hu := Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hx)
    have h1 := Nat.pos_of_mem_divisors hy
    have hl : q ≤ q*y := by simpa using Nat.mul_le_mul_left q h1
    omega
  have hsub : d.divisors ∪ B ⊆ (d*q).divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_,Nat.mul_ne_zero hd.ne' hqp.ne'⟩
    rcases Finset.mem_union.mp hx with h | h
    · exact (Nat.dvd_of_mem_divisors h).mul_right q
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      simpa only [Nat.mul_comm d q] using Nat.mul_dvd_mul_left q (Nat.dvd_of_mem_divisors hy)
  have bc : B.card=d.divisors.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hqp h)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint dis,bc] at hc
  omega

/-- If a large predecessor has a known divisor a, no prime shared by a and its
quotient can survive the indicated repeated-factor margins. After coprimality,
a composite quotient would contribute at least three divisors. -/
theorem prime_cofactor_of_margins {m a budget : ℕ}
    (ha : 0 < a) (had : a ∣ m) (hl : a < m) (hu : m.divisors.card ≤ budget)
    (hm : budget < 3*a.divisors.card)
    (hrepeat : ∀ p ∈ a.primeFactors,
      (a*p)*(a*p) < m ∧ budget < 2*(a*p).divisors.card) :
    a.Coprime (m/a) ∧ (m/a).Prime := by
  let q := m/a
  have heq : a*q=m := Nat.mul_div_cancel' had
  have hq : 2 ≤ q := by
    by_contra! hb
    have hh := Nat.mul_le_mul_left a (show q ≤ 1 by omega)
    simp only [Nat.mul_one] at hh
    omega
  have hc : a.Coprime q := by
    by_contra bad
    obtain ⟨p,hp,hpa,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpa,ha.ne'⟩
    obtain ⟨hsq,hex⟩ := hrepeat p hmem
    have hd : a*p ∣ m := heq ▸ Nat.mul_dvd_mul_left a hpq
    have lower := divisor_pair_lower hd hsq
    omega
  refine ⟨hc, Nat.prime_def_lt'.mpr ⟨hq, ?_⟩⟩
  intro d hd hlt hdiv
  have hq0 : q≠0 := by omega
  have subset : ({1,d,q} : Finset ℕ) ⊆ q.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,hq0⟩
    · exact Nat.mem_divisors.mpr ⟨hdiv,hq0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,hq0⟩
  have hcount := Finset.card_le_card subset
  have hd1 : (1:ℕ)≠d := by omega
  have hq1 : (1:ℕ)≠q := by omega
  have hdq : d≠q := by omega
  have hthree : 3 ≤ q.divisors.card := by simpa [hd1,hq1,hdq] using hcount
  have hbig := Nat.mul_le_mul_left a.divisors.card hthree
  have hmul : m.divisors.card=a.divisors.card*q.divisors.card := heq ▸ hc.card_divisors_mul
  omega


abbrev Good (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem mod9_table : ∀ a : Fin 9, a.val^4%9=1 →
    a.val=1 ∨ a.val=8 := by decide

theorem mod7_table : ∀ e : Fin 6, ∀ b : Fin 7,
    (e.val=0 ∨ e.val=4) → b.val≠0 →
    (17*(30*b.val)^e.val+2*b.val^4+5)%7=0 →
    e.val=4 ∧ (b.val=2 ∨ b.val=5) := by decide

theorem mod11_table : ∀ a : Fin 5, ∀ e : Fin 10, ∀ b : Fin 11,
    a.val≠0 → b.val≠0 → e.val%2=0 → (e.val+1)%5=a.val →
    (17*(30*b.val)^e.val+2*b.val^4+9)%11=0 →
    a.val=1 ∧ (b.val=5 ∨ b.val=6) := by decide

theorem mod13_table : ∀ e : Fin 12, ∀ b : Fin 13,
    (e.val=4 ∨ e.val=10) → b.val≠0 →
    (17*(30*b.val)^e.val+2*b.val^4+11)%13=0 →
    e.val=10 ∧ (b.val=2 ∨ b.val=11) := by decide

theorem odd_fourth_mod16 : ∀ a : Fin 16,
    a.val%2=1 → a.val^4%16=1 := by decide

theorem mod17_survivors : ∀ a : Fin 17, a.val≠0 →
    (2*a.val^4+15)%17 ∈ ([0,11,13,14,15,16] : List ℕ) →
    (2*a.val^4+15)%17=0 ∨ (2*a.val^4+15)%17=13 := by decide

def residue31 (a : ℕ) : ℕ := (17*(30*a)^10+2*a^4+29)%31

theorem mod31_bad : ∀ a : Fin 31, a.val≠0 →
    (a.val ∈ ([2,6,11,13,14,17,18,20,25,29] : List ℕ) ↔
     residue31 a.val ∈ ([3,8,10,16] : List ℕ)) := by decide

theorem mod31_ties : ∀ a : Fin 31, a.val≠0 →
    (residue31 a.val=30 ↔ a.val=9 ∨ a.val=22) ∧
    (residue31 a.val=14 ↔ a.val=12 ∨ a.val=19) := by decide

theorem lift25 : ∀ a : Fin 25, a.val%5=1 →
    ((a.val^4+9)%25=0 ↔ a.val=11) := by decide

theorem lift289_e2 : ∀ a : Fin 289,
    a.val%17 ∈ ([2,8,9,15] : List ℕ) →
    ((17*(30*a.val)^2+2*a.val^4+257)%289=0 ↔
      a.val ∈ ([15,144,145,274] : List ℕ)) := by decide

theorem lift289_e6 : ∀ a : Fin 289,
    a.val%17 ∈ ([2,8,9,15] : List ℕ) →
    ((17*(30*a.val)^6+2*a.val^4+257)%289=0 ↔
      a.val ∈ ([8,19,270,281] : List ℕ)) := by decide

private theorem reject_at {n k : ℕ} (hlarge : 10000000000<n)
    (hw : 1441440 ∣ n) (pass : Good n) (hres : n%31=k%31)
    (hk : 0<k) (hd : k ∣ 1441440) (hc : k.Coprime 31)
    (hsize : (k*31)*(k*31)+k ≤ 10000000000)
    (hm : k+2 < 2*(k*31).divisors.card) : False := by
  have h31 : n ≡ k [MOD 31] := hres
  have hdv : k*31 ∣ n-k :=
    hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub (hd.trans hw) (dvd_refl k)) h31.symm.dvd'
  have lower := divisor_pair_lower hdv (show (k*31)*(k*31)<n-k by omega)
  have upper := pass k hk (by omega)
  omega

theorem reject_bad31 {n : ℕ} (hlarge : 10000000000<n)
    (hw : 1441440 ∣ n) (pass : Good n)
    (h : n%31 ∈ ([3,8,10,16] : List ℕ)) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h
  · exact reject_at (k:=3) hlarge hw pass h (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact reject_at (k:=8) hlarge hw pass h (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact reject_at (k:=10) hlarge hw pass h (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact reject_at (k:=16) hlarge hw pass h (by decide) (by decide) (by decide) (by decide) (by decide)

theorem joint_17_31_reject {n : ℕ} (hlarge : 10000000000<n)
    (hw : 360360 ∣ n) (pass : Good n)
    (h17 : n%17=13) (h31 : n%31=30) : False := by
  have h30 : 30 ∣ n-30 := Nat.dvd_sub ((by decide : 30 ∣ 360360).trans hw) (dvd_refl _)
  have hm17 : n ≡ 30 [MOD 17] := h17
  have hm31 : n ≡ 30 [MOD 31] := h31
  have hdiv1 : 30*17 ∣ n-30 :=
    (by decide : Nat.Coprime 30 17).mul_dvd_of_dvd_of_dvd h30 hm17.symm.dvd'
  have hdiv2 : (30*17)*31 ∣ n-30 :=
    (by decide : Nat.Coprime (30*17) 31).mul_dvd_of_dvd_of_dvd hdiv1 hm31.symm.dvd'
  have lower := divisor_pair_lower hdiv2 (show ((30*17)*31)*((30*17)*31)<n-30 by omega)
  have hcard : 2*((30*17)*31 : ℕ).divisors.card=64 := by decide
  have upper := pass 30 (by decide) (by omega)
  omega

private theorem cofactor_at {n k : ℕ} (hlarge : 10000000000<n)
    (hw : 360360 ∣ n) (pass : Good n) (hres : n%31=k%31)
    (hk : 0<k) (hd : k ∣ 360360) (hc : k.Coprime 31)
    (ha : 0<k*31) (hbase : k*31+k≤10000000000)
    (hm : k+2<3*(k*31).divisors.card)
    (hrep : ∀ p ∈ (k*31).primeFactors,
      ((k*31)*p)*((k*31)*p)+k≤10000000000 ∧ k+2<2*((k*31)*p).divisors.card) :
    (k*31).Coprime ((n-k)/(k*31)) ∧ ((n-k)/(k*31)).Prime := by
  have h31 : n ≡ k [MOD 31] := hres
  have hdv : k*31 ∣ n-k :=
    hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub (hd.trans hw) (dvd_refl k)) h31.symm.dvd'
  apply prime_cofactor_of_margins ha hdv (by omega) (pass k hk (by omega)) hm
  intro p hp
  obtain ⟨hs,hh⟩ := hrep p hp
  exact ⟨by omega,hh⟩

theorem tie14_prime {n : ℕ} (hlarge : 10000000000<n)
    (hw : 360360 ∣ n) (pass : Good n) (hres : n%31=14) :
    Nat.Coprime 434 ((n-14)/434) ∧ ((n-14)/434).Prime := by
  apply cofactor_at (k:=14) hlarge hw pass hres (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  intro p hp
  have hpP := Nat.prime_of_mem_primeFactors hp
  have hdiv := Nat.dvd_of_mem_primeFactors hp
  change p ∣ 2*(7*31) at hdiv
  simp only [hpP.dvd_mul, Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 31)] at hdiv
  rcases hdiv with rfl|rfl|rfl <;> decide

theorem tie30_prime {n : ℕ} (hlarge : 10000000000<n)
    (hw : 360360 ∣ n) (pass : Good n) (hres : n%31=30) :
    Nat.Coprime 930 ((n-30)/930) ∧ ((n-30)/930).Prime := by
  apply cofactor_at (k:=30) hlarge hw pass hres (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  intro p hp
  have hpP := Nat.prime_of_mem_primeFactors hp
  have hdiv := Nat.dvd_of_mem_primeFactors hp
  change p ∣ 2*(3*(5*31)) at hdiv
  simp only [hpP.dvd_mul, Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 31)] at hdiv
  rcases hdiv with rfl|rfl|rfl|rfl <;> decide

#print axioms mod9_table
#print axioms mod7_table
#print axioms mod11_table
#print axioms mod13_table
#print axioms odd_fourth_mod16
#print axioms mod17_survivors
#print axioms mod31_bad
#print axioms mod31_ties
#print axioms lift25
#print axioms lift289_e2
#print axioms lift289_e6
#print axioms reject_bad31
#print axioms joint_17_31_reject
#print axioms tie14_prime
#print axioms tie30_prime
end W13Q17EllDivides
