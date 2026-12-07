module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.IntervalCases

/-! Elevated-13 branch: copied verified divisor and prime-cofactor lemmas from Mod17BranchPrime. New declarations below are uncompiled drafts. -/

@[expose] public section
namespace W13Elevated13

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


/-- Finite residue image. The two arguments are the exponent-prime residues
modulo 18 and 19, respectively. Fermat reduction is a separate bridge. -/
def image19 (e a : ℕ) : ℕ :=
  (2 * (((5460 % 19) * (13^e % 19)) % 19)^(e-1) + 2*a^6 + 17) % 19

set_option maxHeartbeats 0 in
theorem image19_table :
    ∀ e : Fin 18, ∀ a : Fin 19, a.val ≠ 0 →
      (e.val = 1 ∨ e.val = 5 ∨ e.val = 7 ∨ e.val = 11 ∨
        e.val = 13 ∨ e.val = 17) →
      image19 e.val a.val ∈ ([2,3,4,7,10,11,14,15] : List ℕ) := by decide

private theorem baseline19 {n j : ℕ} (hw : 360360 ∣ n)
    (hjW : j ∣ 360360) (hc : j.Coprime 19) (hres : n%19=j%19) :
    j*19 ∣ n-j := by
  have hm : n ≡ j [MOD 19] := hres
  exact hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub (hjW.trans hw) (dvd_refl j))
    hm.symm.dvd'

private theorem reject19 {n j : ℕ} (hl : 200000000<n)
    (hw : 360360 ∣ n) (pass : ShiftPass n)
    (hj : 0<j) (hjW : j ∣ 360360) (hc : j.Coprime 19)
    (hres : n%19=j%19) (hsq : (j*19)*(j*19)+j≤200000000)
    (hmargin : j+2<2*(j*19).divisors.card) : False := by
  have hd := baseline19 hw hjW hc hres
  have hlow := divisor_pair_lower hd (show (j*19)*(j*19)<n-j by omega)
  have hup := pass j hj (by omega)
  omega

theorem necessary19 {n : ℕ} (hl : 200000000<n) (hw : 360360 ∣ n)
    (pass : ShiftPass n)
    (him : n%19 ∈ ([2,3,4,7,10,11,14,15] : List ℕ)) :
    n%19=7 ∨ n%19=11 ∨ n%19=14 ∨ n%19=15 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at him
  rcases him with h|h|h|h|h|h|h|h
  · exfalso; apply reject19 (j:=2) hl hw pass (by decide) (by decide) (by decide) h <;> decide
  · exfalso; apply reject19 (j:=3) hl hw pass (by decide) (by decide) (by decide) h <;> decide
  · exfalso; apply reject19 (j:=4) hl hw pass (by decide) (by decide) (by decide) h <;> decide
  · exact Or.inl h
  · exfalso; apply reject19 (j:=10) hl hw pass (by decide) (by decide) (by decide) h <;> decide
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private theorem prime_branch19 {n j : ℕ} (hl : 200000000<n)
    (hw : 360360 ∣ n) (pass : ShiftPass n)
    (hj : 0<j) (hjW : j ∣ 360360) (hc : j.Coprime 19)
    (hres : n%19=j%19) (hsize : j*19+j≤200000000)
    (hm : j+2<3*(j*19).divisors.card)
    (hr : ∀ p ∈ (j*19).primeFactors,
        ((j*19)*p)*((j*19)*p)+j≤200000000 ∧
        j+2<2*((j*19)*p).divisors.card) :
    j*19 ∣ n-j ∧ (j*19).Coprime ((n-j)/(j*19)) ∧ ((n-j)/(j*19)).Prime := by
  have hd := baseline19 hw hjW hc hres
  refine ⟨hd, prime_cofactor_of_margins (by omega) hd (by omega)
    (pass j hj (by omega)) hm ?_⟩
  intro p hp
  obtain ⟨hs,hb⟩ := hr p hp
  exact ⟨by omega,hb⟩

theorem prime_branches19 {n : ℕ} (hl : 200000000<n)
    (hw : 360360 ∣ n) (pass : ShiftPass n)
    (him : n%19 ∈ ([2,3,4,7,10,11,14,15] : List ℕ)) :
    ∃ j ∈ ([7,14,15,30] : List ℕ),
      n%19=j%19 ∧ j*19 ∣ n-j ∧
      (j*19).Coprime ((n-j)/(j*19)) ∧ ((n-j)/(j*19)).Prime := by
  rcases necessary19 hl hw pass him with h|h|h|h
  · refine ⟨7,by decide,h,?_⟩
    apply prime_branch19 hl hw pass (by decide) (by decide) (by decide) h (by decide) (by decide)
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    change p ∣ 7*19 at hdiv
    simp only [hpP.dvd_mul, Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 19)] at hdiv
    rcases hdiv with rfl|rfl <;> decide
  · refine ⟨30,by decide,h,?_⟩
    apply prime_branch19 hl hw pass (by decide) (by decide) (by decide) h (by decide) (by decide)
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    change p ∣ 2*(3*(5*19)) at hdiv
    simp only [hpP.dvd_mul, Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 19)] at hdiv
    rcases hdiv with rfl|rfl|rfl|rfl <;> decide
  · refine ⟨14,by decide,h,?_⟩
    apply prime_branch19 hl hw pass (by decide) (by decide) (by decide) h (by decide) (by decide)
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    change p ∣ 2*(7*19) at hdiv
    simp only [hpP.dvd_mul, Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 19)] at hdiv
    rcases hdiv with rfl|rfl|rfl <;> decide
  · refine ⟨15,by decide,h,?_⟩
    apply prime_branch19 hl hw pass (by decide) (by decide) (by decide) h (by decide) (by decide)
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    change p ∣ 3*(5*19) at hdiv
    simp only [hpP.dvd_mul, Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 19)] at hdiv
    rcases hdiv with rfl|rfl|rfl <;> decide

theorem tie19 {n j : ℕ} (hl : 200000000<n) (hw : 360360 ∣ n)
    (pass : ShiftPass n) (hres : n%19=j%19) (hj : j=14 ∨ j=30) :
    (n-j).divisors.card=j+2 := by
  rcases hj with rfl|rfl
  · have hd := baseline19 hw (by decide : 14 ∣ 360360) (by decide) hres
    have hb := divisor_pair_lower hd (by omega : (14*19)*(14*19)<n-14)
    have he : (14*19 : ℕ).divisors.card=8 := by decide
    have hu := pass 14 (by decide) (by omega)
    omega
  · have hd := baseline19 hw (by decide : 30 ∣ 360360) (by decide) hres
    have hb := divisor_pair_lower hd (by omega : (30*19)*(30*19)<n-30)
    have he : (30*19 : ℕ).divisors.card=16 := by decide
    have hu := pass 30 (by decide) (by omega)
    omega

/-- Any packed divisor certificate before the endpoint proves an actual successor
score excess, without assuming the attaining index is a strict record. -/
theorem successor_of_pack {r n j a : ℕ} (heq : r+r.divisors.card=n+2)
    (hj : 0<j) (hafter : r+j<n) (hdiv : a ∣ n-j)
    (hsq : a*a<n-j) (hmargin : j+2<2*a.divisors.card) :
    r<n-j ∧ n-j<n ∧ r+r.divisors.card < (n-j)+(n-j).divisors.card := by
  have hlow := divisor_pair_lower hdiv hsq
  omega

#print axioms image19_table
#print axioms necessary19
#print axioms prime_branches19
#print axioms tie19
#print axioms successor_of_pack

end W13Elevated13
