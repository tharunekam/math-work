import Level24SeedArithmetic
import ModThreeElementary

/-! The second odd successor of the common level-24 factor in the
unitary-perfect case with 53 as the unique repeated odd prime. -/

namespace CompositeSuccessor

open ModThreeElementary (IsPrime)

private theorem prime_of_trial {p b : Nat} (hp : 2 ≤ p) (hb : p < b*b)
    (scan : (List.range b).all (fun d => decide (d < 2 ∨ p % d ≠ 0)) = true) :
    IsPrime p := by
  have exclude (d : Nat) (hd : d < b) (hd' : 2 ≤ d) (divides : d ∣ p) : False := by
    have chk := List.all_eq_true.mp scan d (List.mem_range.mpr hd)
    have alt : d < 2 ∨ p % d ≠ 0 := of_decide_eq_true chk
    exact alt.elim (by omega) (fun hn => hn (Nat.mod_eq_zero_of_dvd divides))
  refine ⟨hp, ?_⟩
  intro a c fac
  by_cases ha1 : a = 1
  · exact Or.inl ha1
  by_cases hc1 : c = 1
  · exact Or.inr hc1
  have ha0 : a ≠ 0 := by intro h; simp [h] at fac; omega
  have hc0 : c ≠ 0 := by intro h; simp [h] at fac; omega
  by_cases ham : a < b
  · exact False.elim (exclude a ham (by omega) ⟨c, fac⟩)
  · have hcm : c < b := by
      by_cases h : b ≤ c
      · have bound := Nat.mul_le_mul (show b ≤ a by omega) h
        omega
      · omega
    exact False.elim (exclude c hcm (by omega) ⟨a, fac.trans (Nat.mul_comm a c)⟩)

set_option maxRecDepth 4096 in
private theorem prime82507 : IsPrime 82507 :=
  prime_of_trial (b := 288) (by decide) (by decide) (by decide)
private theorem prime20627 : IsPrime 20627 :=
  prime_of_trial (b := 144) (by decide) (by decide) (by decide)

private theorem cancel_two {p n : Nat} (odd : p % 2 = 1) (h : p ∣ 2*n) : p ∣ n := by
  obtain ⟨k, hk⟩ := h
  have even : k % 2 = 0 := by
    calc
      k % 2 = (p*k) % 2 := by rw [Nat.mul_mod, odd]; simp
      _ = (2*n) % 2 := congrArg (fun z : Nat => z % 2) hk.symm
      _ = 0 := by omega
  have hhalf := Nat.mod_add_div k 2
  have half : 2*(k/2) = k := by omega
  refine ⟨k/2, ?_⟩
  have double : 2*(p*(k/2)) = 2*n := by
    calc
      _ = p*(2*(k/2)) := by ac_rfl
      _ = p*k := by rw [half]
      _ = 2*n := hk.symm
  omega

/-- The unitary component of an ordinary prime divisor p is p + 1. -/
def OrdinaryComponents (n : Nat) : Prop :=
  ∀ p : Nat, IsPrime p → p ≠ 2 → p ≠ 53 → p ∣ n → p + 1 ∣ 2*n

private theorem residue_facts (x : Nat) (hx : x % 2310196 = 2310165) :
    (x+1)/2 + 1 = 14*((x+3)/28) ∧
    82507 ∣ (x+3)/28 + 1 ∧ 53 < (x+3)/28 := by
  have heq := Nat.mod_add_div x 2310196
  rw [hx] at heq
  refine ⟨by omega, ⟨x/2310196 + 1, by omega⟩, by omega⟩

private theorem successor_obstruction {n x : Nat} (hx : x % 2310196 = 2310165)
    (ordinary : OrdinaryComponents n) (three_simple : ¬9 ∣ n)
    (hF : (x+1)/2 + 1 ∣ 2*n) : ¬ IsPrime ((x+3)/28) := by
  obtain ⟨fac, seed, large⟩ := residue_facts x hx
  obtain ⟨k, hk⟩ := hF
  rw [fac, Nat.mul_assoc] at hk
  have divides : (x+3)/28 ∣ n := by
    refine ⟨7*k, ?_⟩
    calc
      n = 7*(((x+3)/28)*k) := by omega
      _ = (x+3)/28*(7*k) := by ac_rfl
  intro hp
  have comp := ordinary _ hp (by omega) (by omega) divides
  have ha := cancel_two (by decide : 82507%2=1) (Nat.dvd_trans seed comp)
  have hA := ordinary 82507 prime82507 (by decide) (by decide) ha
  have hb := cancel_two (by decide : 20627%2=1)
    (Nat.dvd_trans (by decide : 20627 ∣ 82507+1) hA)
  have hB := ordinary 20627 prime20627 (by decide) (by decide) hb
  exact three_simple (cancel_two (by decide : 9%2=1)
    (Nat.dvd_trans (by decide : 9 ∣ 20627+1) hB))

private theorem level24_residue : (53^(2^24)) % 2310196 = 2310165 :=
  (Level24SeedArithmetic.squareResidue_eq 53 2310196 24).symm.trans (by decide)

/-- When F=(53^(2^24)+1)/2 supplies its prime component F+1, the
remaining cofactor (F+1)/14 after removing 2 and 7 cannot be prime. -/
theorem cofactor_not_prime {n : Nat} (ordinary : OrdinaryComponents n)
    (three_simple : ¬9 ∣ n) (hF : (53^(2^24)+1)/2 + 1 ∣ 2*n) :
    ¬ IsPrime ((53^(2^24)+3)/28) := by
  apply successor_obstruction _ ordinary three_simple hF
  exact level24_residue

private theorem factor_large (x : Nat) (hx : x % 2310196 = 2310165) :
    53 < (x+1)/2 := by omega

/-- If the common factor F is a prime divisor of n, its odd successor after
removing 7 is composite. Three cannot repeat in n. -/
theorem cofactor_not_prime_of_prime_factor {n : Nat} (ordinary : OrdinaryComponents n)
    (three_simple : ¬9 ∣ n) (primeF : IsPrime ((53^(2^24)+1)/2))
    (dividesF : (53^(2^24)+1)/2 ∣ n) : ¬ IsPrime ((53^(2^24)+3)/28) := by
  have large := factor_large _ level24_residue
  exact cofactor_not_prime ordinary three_simple (ordinary _ primeF
    (Nat.ne_of_gt (Nat.lt_trans (by decide : 2 < 53) large)) (Nat.ne_of_gt large) dividesF)

end CompositeSuccessor
