import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-! Isolated support for Erdos647; this is a research draft, not OMA.solution.
The full-support decomposition is abstracted as a coprime product. The list
lemmas formalize the elementary exponent argument; applying them to Nat.factorization
and the finite wheel-core table remains an integration obligation. -/

namespace W13AdaptiveFullSupport

theorem sum_exponents_le_prod_succ (xs : List ℕ) :
    xs.sum + 1 ≤ (xs.map (fun e => e+1)).prod := by
  induction xs with
  | nil => simp
  | cons e es ih =>
    simp only [List.sum_cons,List.map_cons,List.prod_cons]
    let P := (es.map (fun e => e+1)).prod
    have hp : 1 ≤ P := by dsimp [P]; omega
    have hm := Nat.mul_le_mul_left e hp
    simp only [mul_one] at hm
    calc
      e + es.sum + 1 ≤ e + P := by dsimp [P]; omega
      _ ≤ e*P + P := Nat.add_le_add_right hm P
      _ = (e+1)*P := by simp [Nat.add_mul]

theorem bounded_factors (xs : List (ℕ × ℕ)) (z : ℕ)
    (h : ∀ x ∈ xs, x.1 ≤ z) :
    (xs.map (fun x => x.1 ^ x.2)).prod ≤ z ^ (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, y.1 ≤ z := by
      intro y hy
      exact h y (by simp [hy])
    simp only [List.map_cons,List.prod_cons,List.sum_cons,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (ih ht)

theorem exists_large_factor (xs : List (ℕ × ℕ)) (z b : ℕ)
    (hz : 0 < z)
    (hb : (xs.map (fun x => x.2+1)).prod ≤ b)
    (hl : z^(b-1) < (xs.map (fun x => x.1^x.2)).prod) :
    ∃ x ∈ xs, z < x.1 := by
  by_contra! h
  have hp := bounded_factors xs z h
  have hs := sum_exponents_le_prod_succ (xs.map Prod.snd)
  simp only [List.map_map, Function.comp_def] at hs
  have he : (xs.map Prod.snd).sum ≤ b-1 := by omega
  have hh : z ^ (xs.map Prod.snd).sum ≤ z^(b-1) := by
    gcongr
  omega

theorem two_divisors_le {b : ℕ} (hb : 1 < b) : 2 ≤ b.divisors.card := by
  have hsub : ({1,b} : Finset ℕ) ⊆ b.divisors := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
  have hc := Finset.card_le_card hsub
  simpa [show (1:ℕ)≠b by omega] using hc

theorem full_support_budget {D A B j : ℕ}
    (hB : 1 < B) (hAB : A.Coprime B) (hD : D.Coprime (A*B))
    (hbudget : (D*(A*B)).divisors.card ≤ j+2) :
    2*D.divisors.card*A.divisors.card ≤ j+2 := by
  rw [hD.card_divisors_mul,hAB.card_divisors_mul] at hbudget
  calc
    2*D.divisors.card*A.divisors.card =
        D.divisors.card*(A.divisors.card*2) := by ac_rfl
    _ ≤ D.divisors.card*(A.divisors.card*B.divisors.card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (two_divisors_le hB))
    _ ≤ j+2 := hbudget

theorem three_divisors_of_square_dvd {A p : ℕ}
    (hA : 0 < A) (hp : 1 < p) (hd : p*p ∣ A) :
    3 ≤ A.divisors.card := by
  have hpp : p < p*p := by
    simpa using Nat.mul_lt_mul_of_pos_left hp (show 0<p by omega)
  have hpd : p ∣ A := dvd_trans (show p ∣ p*p from ⟨p,rfl⟩) hd
  have hsub : ({1,p,p*p} : Finset ℕ) ⊆ A.divisors := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,hA.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨hpd,hA.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨hd,hA.ne'⟩
  have hc := Finset.card_le_card hsub
  simpa [show (1:ℕ)≠p by omega,show (1:ℕ)≠p*p by omega,hpp.ne] using hc

/-- Prior verified divisor-pair lemma from W13Mod17, copied for standalone checking. -/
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

theorem shift_seven_cancel {n p : ℕ} (hw : 7 ∣ n) (hp : 1<p)
    (hc : Nat.Coprime 7 (p*p)) (hpd : p*p ∣ n-7)
    (hlarge : (7*(p*p))*(7*(p*p)) < n-7) :
    12 ≤ (n-7).divisors.card := by
  have h7 : 7 ∣ n-7 := Nat.dvd_sub hw (dvd_refl 7)
  have hd := hc.mul_dvd_of_dvd_of_dvd h7 hpd
  have hl := divisor_pair_lower hd hlarge
  have ht : (7*(p*p)).divisors.card = (7:ℕ).divisors.card*(p*p).divisors.card :=
    hc.card_divisors_mul
  have htwo : (7:ℕ).divisors.card=2 := by decide
  have hp3 := three_divisors_of_square_dvd (show 0<p*p by positivity) hp (dvd_refl (p*p))
  rw [ht,htwo] at hl
  omega

#print axioms sum_exponents_le_prod_succ
#print axioms bounded_factors
#print axioms exists_large_factor
#print axioms full_support_budget
#print axioms shift_seven_cancel
end W13AdaptiveFullSupport
