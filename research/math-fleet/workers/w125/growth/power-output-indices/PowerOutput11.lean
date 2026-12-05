import Init

namespace A087597.PowerOutput11

def tri (n : Nat) : Nat := n*(n+1)/2

def gap (a b : Nat) : Nat := (a-b)+(b-a)

/-- The k adjacent differences of the lowest k+1 decimal digits, with padding. -/
def transform : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => gap (x%10) ((x/10)%10) + 10*transform k (x/10)

/-- The k least significant digits of the output are all zero or five. -/
def sparse : Nat → Nat → Prop
  | 0, _ => True
  | k+1, d => (d%10=0 ∨ d%10=5) ∧ sparse k (d/10)

private instance sparse_decidable (k d : Nat) : Decidable (sparse k d) := by
  induction k generalizing d with
  | zero => exact isTrue trivial
  | succ k ih =>
    change Decidable ((d%10=0 ∨ d%10=5) ∧ sparse k (d/10))
    letI : Decidable (sparse k (d/10)) := ih _
    infer_instance

/-- Decode from the units digit. A five toggles the next digit by five modulo ten. -/
def decode : Nat → Nat → Nat → Nat
  | 0, _, b => b
  | k+1, d, b => b+10*decode k (d/10) (if d%10=0 then b else (b+5)%10)

private theorem next_digit (a b : Nat) (ha : a<10) (hb : b<10)
    (h : gap a b=0 ∨ gap a b=5) :
    (if gap a b=0 then a else (a+5)%10)=b := by
  unfold gap at *
  split <;> omega

/-- On zero/five output words the transform and the units digit determine the input. -/
theorem inverse_sparse (k x : Nat) (bound : x<10^(k+1))
    (allowed : sparse k (transform k x)) :
    decode k (transform k x) (x%10) = x := by
  induction k generalizing x with
  | zero =>
    have h : x<10 := by simpa using bound
    exact Nat.mod_eq_of_lt h
  | succ k ih =>
    have ha : x%10<10 := Nat.mod_lt _ (by decide)
    have hb : (x/10)%10<10 := Nat.mod_lt _ (by decide)
    have he : gap (x%10) ((x/10)%10)<10 := by unfold gap; omega
    have low : transform (k+1) x % 10 = gap (x%10) ((x/10)%10) := by
      rw [transform]; omega
    have high : transform (k+1) x / 10 = transform k (x/10) := by
      rw [transform]; omega
    change (_ ∨ _) ∧ _ at allowed
    rw [low, high] at allowed
    have smaller : x/10<10^(k+1) := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0<10)).2
      simpa only [Nat.pow_succ] using bound
    rw [decode, low, high, next_digit _ _ ha hb allowed.1, ih _ smaller allowed.2]
    omega

def target : Nat := 5000000000050000000000

def candidates : List Nat := [
  116666666666611111111111, 227777777777722222222222, 338888888888833333333333,
  449999999999944444444444, 550000000000055555555555, 661111111111166666666666,
  772222222222277777777777, 883333333333388888888888, 994444444444499999999999]

private theorem all_units (b : Nat) (hb : b<10) (lower : 10^23≤decode 23 target b) :
    decode 23 target b ∈ candidates := by
  have h : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h <;> subst b
  · have h : decode 23 target 0 < 10^23 := by decide
    omega
  all_goals decide

theorem nine_preimages (x : Nat) (lower : 10^23≤x) (upper : x<10^24)
    (h : transform 23 x=target) : x ∈ candidates := by
  have ok : sparse 23 target := by decide
  have ok' : sparse 23 (transform 23 x) := by rw [h]; exact ok
  have inv := inverse_sparse 23 x upper ok'
  rw [h] at inv
  have lo := Nat.le_trans lower (Nat.le_of_eq inv.symm)
  have mem := all_units (x%10) (Nat.mod_lt _ (by decide)) lo
  rwa [inv] at mem

theorem preimages_iff (x : Nat) (lower : 10^23≤x) (upper : x<10^24) :
    transform 23 x=target ↔ x ∈ candidates := by
  constructor
  · exact nine_preimages x lower upper
  · intro h
    simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h <;> subst x <;> decide

private theorem mono (i j : Nat) (order : i≤j) : tri i≤tri j := by
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul order (Nat.add_le_add_right order 1)

private theorem between (n a x : Nat) (lo : tri a < x) (hi : x < tri (a+1)) : tri n ≠ x := by
  by_cases h : n≤a
  · have := mono n a h
    omega
  · have := mono (a+1) n (by omega)
    omega

theorem excludes_power_output (n : Nat) (lower : 10^23≤tri n) (upper : tri n<10^24) :
    transform 23 (tri n) ≠ tri (10^11) := by
  intro eq
  have val : tri (10^11)=target := by decide
  have h := nine_preimages (tri n) lower upper (eq.trans val)
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h
  · exact between n 483045891539 _ (by decide) (by decide) h
  · exact between n 674948557709 _ (by decide) (by decide) h
  · exact between n 823272602347 _ (by decide) (by decide) h
  · exact between n 948683298049 _ (by decide) (by decide) h
  · exact between n 1048808848169 _ (by decide) (by decide) h
  · exact between n 1149879220710 _ (by decide) (by decide) h
  · exact between n 1242756792153 _ (by decide) (by decide) h
  · exact between n 1329160135824 _ (by decide) (by decide) h
  · exact between n 1410279720086 _ (by decide) (by decide) h

theorem output_threshold (j : Nat) (lower : 5*10^21≤tri j) (unequal : tri j ≠ target) :
    100000000001≤j ∧ 5000000000150000000001≤tri j := by
  have jj : 100000000001≤j := by
    by_cases h : j≤99999999999
    · have h1 := mono _ _ h
      have h2 : tri 99999999999<5*10^21 := by decide
      omega
    · have h2 : tri 100000000000=target := by decide
      have ne : j≠100000000000 := by
        intro hj
        exact unequal (hj ▸ h2)
      omega
  have prod : tri 100000000001=5000000000150000000001 := by decide
  exact ⟨jj, Nat.le_trans (Nat.le_of_eq prod.symm) (mono _ _ jj)⟩

/-- Combine the mathematical exclusion with the numerical five-band lower bound. -/
theorem threshold_of_band_coverage (n j : Nat) (lower : 10^23≤tri n)
    (upper : tri n<10^24) (member : transform 23 (tri n)=tri j)
    (bands : 5*10^21≤transform 23 (tri n)) :
    100000000001≤j ∧ 5000000000150000000001≤tri j := by
  rw [member] at bands
  apply output_threshold j bands
  intro hj
  have ht : target=tri (10^11) := by decide
  exact excludes_power_output n lower upper ((member.trans hj).trans ht)

#print axioms inverse_sparse
#print axioms nine_preimages
#print axioms preimages_iff
#print axioms excludes_power_output
#print axioms output_threshold
#print axioms threshold_of_band_coverage

end A087597.PowerOutput11
