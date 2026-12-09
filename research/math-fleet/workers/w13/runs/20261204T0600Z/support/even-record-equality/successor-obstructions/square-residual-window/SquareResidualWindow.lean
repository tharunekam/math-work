import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

namespace W13SquareResidualWindow

def endpoint (P : ℕ) : ℕ := 452 * (504 * P^2 + 1)^2 + 52

theorem factor165 (P : ℤ) :
    452*(504*P^2+1)^2+52-165 = 339*(336*P^2+1)*(1008*P^2+1) := by ring

theorem factor504 (P : ℤ) :
    452*(504*P^2+1)^2+52-504 = 455616*P^2*(252*P^2+1) := by ring

theorem factor1069 (P : ℤ) :
    452*(504*P^2+1)^2+52-1069 = 113*(1008*P^2-1)*(1008*P^2+5) := by ring

theorem endpoint_mono : Monotone endpoint := by
  intro a b hab
  unfold endpoint
  gcongr

-- Copied paired-divisor argument from the prior checked W13Mod17 module.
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

abbrev D13 : ℕ := 128*9*5*361*139*619
abbrev D15 : ℕ := 8*729*5*241*367*487*1459

theorem D13_card : D13.divisors.card = 576 := by
  have h1 : Nat.Coprime 128 9 := by decide
  have h2 : Nat.Coprime (128*9) 5 := by decide
  have h3 : Nat.Coprime (128*9*5) 361 := by decide
  have h4 : Nat.Coprime (128*9*5*361) 139 := by decide
  have h5 : Nat.Coprime (128*9*5*361*139) 619 := by decide
  unfold D13
  rw [h5.card_divisors_mul,h4.card_divisors_mul,h3.card_divisors_mul,h2.card_divisors_mul,h1.card_divisors_mul]
  decide

theorem D15_card : D15.divisors.card = 896 := by
  have h1 : Nat.Coprime 8 729 := by decide
  have h2 : Nat.Coprime (8*729) 5 := by decide
  have h3 : Nat.Coprime (8*729*5) 241 := by decide
  have h4 : Nat.Coprime (8*729*5*241) 367 := by decide
  have h5 : Nat.Coprime (8*729*5*241*367) 487 := by decide
  have h6 : Nat.Coprime (8*729*5*241*367*487) 1459 := by decide
  unfold D15
  rw [h6.card_divisors_mul,h5.card_divisors_mul,h4.card_divisors_mul,h3.card_divisors_mul,h2.card_divisors_mul,h1.card_divisors_mul]
  decide

-- Finite residue table; ordinary proof also combines the pairwise coprime moduli.
theorem residue13 :
    ([(128,1),(9,2),(5,3),(361,21),(139,8),(619,12)] : List (ℕ × ℕ)).all
      (fun z => decide (endpoint z.2 % z.1 = 1080 % z.1)) = true := by decide

theorem residue15 :
    ([(8,1),(729,20),(5,3),(241,76),(367,48),(487,180),(1459,2)] : List (ℕ × ℕ)).all
      (fun z => decide (endpoint z.2 % z.1 = 1440 % z.1)) = true := by decide

theorem failure13 {P : ℕ} (hP : 4087 ≤ P) (hd : D13 ∣ endpoint P - 1080) :
    1082 < (endpoint P - 1080).divisors.card := by
  have hm := endpoint_mono hP
  have hsmall : D13*D13 + 1080 < endpoint 4087 := by decide
  have hlarge : D13*D13 < endpoint P - 1080 := by omega
  have h := divisor_pair_lower hd hlarge
  rw [D13_card] at h
  omega

theorem failure15 {P : ℕ} (hP : 413550 ≤ P) (hd : D15 ∣ endpoint P - 1440) :
    1442 < (endpoint P - 1440).divisors.card := by
  have hm := endpoint_mono hP
  have hsmall : D15*D15 + 1440 < endpoint 413550 := by decide
  have hlarge : D15*D15 < endpoint P - 1440 := by omega
  have h := divisor_pair_lower hd hlarge
  rw [D15_card] at h
  omega

#print axioms factor165
#print axioms factor504
#print axioms factor1069
#print axioms residue13
#print axioms residue15
#print axioms failure13
#print axioms failure15
end W13SquareResidualWindow
