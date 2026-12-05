import AffineCover

namespace FourTermInterval.AffineCover

/-- Constant-size arithmetic test for membership in a positive-step window. -/
def containsFast (r : Window) (i : Nat) : Bool :=
  if r.step = 0 then (points r).contains i else
    decide (r.start ≤ i ∧ (i-r.start)/r.step < r.width ∧ (i-r.start)%r.step = 0)

theorem containsFast_eq (r : Window) (i : Nat) : containsFast r i = (points r).contains i := by
  by_cases hz : r.step = 0
  · simp [containsFast, hz]
  have hp : 0 < r.step := by omega
  rw [Bool.eq_iff_iff]
  simp only [containsFast, hz, if_false, decide_eq_true_eq, List.contains_iff_mem,
    points, List.mem_map, List.mem_range'_1, Nat.zero_le, true_and, Nat.zero_add]
  constructor
  · rintro ⟨hle, hw, hm⟩
    refine ⟨(i-r.start)/r.step, hw, ?_⟩
    have e := Nat.div_add_mod' (i-r.start) r.step
    rw [hm, Nat.add_zero] at e
    omega
  · rintro ⟨j, hj, rfl⟩
    simp [Nat.mul_div_cancel _ hp, hj]

def coeffFast (rs : List Window) (i : Nat) : Nat :=
  (rs.map (fun r => if containsFast r i then r.weight else 0)).sum

private theorem coeffFast_eq (rs : List Window) (i : Nat) : coeffFast rs i = coefficient rs i := by
  simp [coeffFast, coefficient, containsFast_eq]

/-- Sort-independent affine dual replay with constant-size window membership tests. -/
def fastCheck (n b : Nat) (bank : List (Nat × Nat)) : Certificate → List Nat → List Nat → Bool
  | .split i on off, yes, no =>
    fastCheck n b bank on (i::yes) no && fastCheck n b bank off yes (i::no)
  | .dual d rs, yes, no =>
    rs.all (admissible n bank) && decide
      (cost rs + mass (List.range' 0 n) (fun i => if no.contains i then 0 else d-coeffFast rs i) <
        d*(b+1) + mass (List.range' 0 n) (fun i => if yes.contains i then coeffFast rs i-d else 0))

theorem fastCheck_eq (n b : Nat) (bank : List (Nat × Nat)) (t : Certificate)
    (yes no : List Nat) : fastCheck n b bank t yes no = check n b bank t yes no := by
  induction t generalizing yes no with
  | split i on off ihon ihoff => simp only [fastCheck, check, ihon, ihoff]
  | dual d rs =>
    simp only [fastCheck, check, coeffFast_eq]
    rfl

theorem fastUpper {n b : Nat} {bank : List (Nat × Nat)} (bs : BankSound bank)
    (t : Certificate) (verified : fastCheck n b bank t [] [] = true)
    {s : Nat → Bool} (free : Free s n) : count s 0 n ≤ b :=
  upper bs t ((fastCheck_eq _ _ _ _ _ _).symm.trans verified) free

end FourTermInterval.AffineCover
