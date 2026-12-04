module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.IntervalCases

/-! Conditional prime cofactors in the five nonzero surviving residue classes modulo 17.
This is local research, not a solution of the unrestricted Erdős 647 problem.
The wheel and thirteen unconditioned exclusions are prior results in upstream R3.
The divisor_pair_lower proof below is copied verbatim from R3 at Git blob
619f34e412ed0e90e4150fc5df614430fd672e63, file SHA-256
d5a016c04f67f782e9238c1a52cd329847bd9daa86cd8a2eb7854ed8d08e8ae5. -/

@[expose] public section
namespace W13Mod17

abbrev ShiftPass (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2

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

/-- A baseline factor g of the wheel remains in n-k, and residue k modulo 17
adds an independent factor 17. -/
private theorem baseline {n k g : ℕ} (hn : 360360 ∣ n)
    (hgW : g ∣ 360360) (hgk : g ∣ k) (hcop : g.Coprime 17)
    (hres : n%17=k%17) : g*17 ∣ n-k := by
  have h17 : n ≡ k [MOD 17] := hres
  exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub (hgW.trans hn) hgk) h17.symm.dvd'

private theorem reject_at_17 {n k : ℕ} (hlarge : 75168930<n) (hw : 360360 ∣ n)
    (pass : ShiftPass n) (hres : n%17=k%17) (hk : 0<k) (hd : k ∣ 360360)
    (hc : k.Coprime 17) (hsize : (k*17)*(k*17)+k ≤ 75168930)
    (hm : k+2 < 2*(k*17).divisors.card) : False := by
  have hdv := baseline hw hd (dvd_refl k) hc hres
  have lower := divisor_pair_lower hdv (show (k*17)*(k*17)<n-k by omega)
  have upper := pass k hk (by omega)
  omega

/-- Prior thirteen-shift filters specialized to 17, with duplicate residues collapsed. -/
theorem surviving_residues {n : ℕ} (hlarge : 75168930<n) (hw : 360360 ∣ n)
    (pass : ShiftPass n) : n%17 ∈ ([0,11,13,14,15,16] : List ℕ) := by
  have hh := Nat.mod_lt n (by decide : 0<17)
  interval_cases h : n%17
  · decide
  · exfalso
    apply reject_at_17 (k:=1) hlarge hw pass h <;> decide
  · exfalso
    apply reject_at_17 (k:=2) hlarge hw pass h <;> decide
  · exfalso
    apply reject_at_17 (k:=3) hlarge hw pass h <;> decide
  · exfalso
    apply reject_at_17 (k:=4) hlarge hw pass h <;> decide
  · exfalso
    apply reject_at_17 (k:=5) hlarge hw pass h <;> decide
  · exfalso
    apply reject_at_17 (k:=6) hlarge hw pass h <;> decide
  · exfalso
    apply reject_at_17 (k:=24) hlarge hw pass h <;> decide
  · exfalso
    apply reject_at_17 (k:=8) hlarge hw pass h <;> decide
  · exfalso
    apply reject_at_17 (k:=9) hlarge hw pass h <;> decide
  · exfalso
    apply reject_at_17 (k:=10) hlarge hw pass h <;> decide
  · decide
  · exfalso
    apply reject_at_17 (k:=12) hlarge hw pass h <;> decide
  · decide
  · decide
  · decide
  · decide

/- Each row certifies every possible repeated prime by the finite set a.primeFactors.
The numerical size checks imply strict (a*p)^2 < n-k whenever threshold<n. -/
private theorem branch {n k g a : ℕ} (hlarge : 75168930<n) (hw : 360360 ∣ n)
    (pass : ShiftPass n) (hres : n%17=k%17) (hk : 0<k) (he : a=g*17)
    (hgW : g ∣ 360360) (hgk : g ∣ k) (hc : g.Coprime 17)
    (ha : 0<a) (hbase : a+k≤75168930) (hm : k+2<3*a.divisors.card)
    (hrep : ∀ p ∈ a.primeFactors, (a*p)*(a*p)+k≤75168930 ∧ k+2<2*(a*p).divisors.card) :
    a.Coprime ((n-k)/a) ∧ ((n-k)/a).Prime := by
  have hd : a ∣ n-k := he ▸ baseline hw hgW hgk hc hres
  apply prime_cofactor_of_margins ha hd (by omega) (pass k hk (by omega)) hm
  intro p hp
  obtain ⟨hs,hh⟩ := hrep p hp
  exact ⟨by omega,hh⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Every nonzero surviving branch forces one actual new coprime prime cofactor.
There is deliberately no prime conclusion in the residue-zero branch. -/
theorem surviving_branch_prime {n : ℕ} (hlarge : 75168930<n) (hw : 360360 ∣ n)
    (pass : ShiftPass n) :
    n%17=0 ∨
    (n%17=11 ∧ Nat.Coprime 476 ((n-28)/476) ∧ ((n-28)/476).Prime) ∨
    (n%17=13 ∧ Nat.Coprime 510 ((n-30)/510) ∧ ((n-30)/510).Prime) ∨
    (n%17=14 ∧ Nat.Coprime 238 ((n-14)/238) ∧ ((n-14)/238).Prime) ∨
    (n%17=15 ∧ Nat.Coprime 255 ((n-15)/255) ∧ ((n-15)/255).Prime) ∨
    (n%17=16 ∧ Nat.Coprime 136 ((n-16)/136) ∧ ((n-16)/136).Prime) := by
  have hs := surviving_residues hlarge hw pass
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with h|h|h|h|h|h
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h, ?_⟩)
    apply branch (g:=28) hlarge hw pass h (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    change p ∣ 2*(2*(7*(17))) at hdiv
    simp only [hpP.dvd_mul, Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 17)] at hdiv
    rcases hdiv with rfl | rfl | rfl | rfl <;> decide
  · refine Or.inr (Or.inr (Or.inl ⟨h, ?_⟩))
    apply branch (g:=30) hlarge hw pass h (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    change p ∣ 2*(3*(5*(17))) at hdiv
    simp only [hpP.dvd_mul, Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 17)] at hdiv
    rcases hdiv with rfl | rfl | rfl | rfl <;> decide
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_⟩)))
    apply branch (g:=14) hlarge hw pass h (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    change p ∣ 2*(7*(17)) at hdiv
    simp only [hpP.dvd_mul, Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 7), Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 17)] at hdiv
    rcases hdiv with rfl | rfl | rfl <;> decide
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ?_⟩))))
    apply branch (g:=15) hlarge hw pass h (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    change p ∣ 3*(5*(17)) at hdiv
    simp only [hpP.dvd_mul, Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 5), Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 17)] at hdiv
    rcases hdiv with rfl | rfl | rfl <;> decide
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h, ?_⟩)))))
    apply branch (g:=8) hlarge hw pass h (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    change p ∣ 2*(2*(2*(17))) at hdiv
    simp only [hpP.dvd_mul, Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 17)] at hdiv
    rcases hdiv with rfl | rfl | rfl | rfl <;> decide

#print axioms prime_cofactor_of_margins
#print axioms surviving_residues
#print axioms surviving_branch_prime

end W13Mod17
