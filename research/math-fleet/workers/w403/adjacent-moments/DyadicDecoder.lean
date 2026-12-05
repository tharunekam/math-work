import Init

namespace AdjacentMoments

abbrev State := Nat → Nat

/-- Insert a dyadic weight of exponent k into every rising-factorial moment. -/
def insertWeight (q : State) (k : Nat) : State :=
  fun b => q b + b * 2^k * q (b+1)

/-- A finite extension by strictly increasing eligible weight exponents. -/
inductive Extends : State → Nat → Nat → Prop
  | done (q : State) (k : Nat) : Extends q k (q 1)
  | skip {q k y} : Extends q (k+1) y → Extends q k y
  | take {q k y} : Extends (insertWeight q k) (k+1) y → Extends q k y

/-- Every completion has the displayed exact low binary digits. -/
theorem extension_residue {q k y} (h : Extends q k y) :
    ∃ n, y = q 1 + 2^k*n := by
  induction h with
  | done => exact ⟨0, by simp⟩
  | @skip q k y _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨2*n, by simpa [Nat.pow_succ, Nat.mul_assoc] using hn⟩
  | @take q k y _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨q 2 + 2*n, by simpa [insertWeight, Nat.pow_succ, Nat.mul_add,
      Nat.mul_assoc, Nat.add_assoc] using hn⟩

/-- A conservative finite rejection.  At zero remaining fuel the unresolved node is kept. -/
def possible : Nat → State → Nat → Nat → Bool
  | 0, _, _, _ => true
  | fuel+1, q, k, y =>
    if y = q 1 then true
    else if y < q 1 ∨ (y-q 1) % 2^k ≠ 0 then false
    else possible fuel q (k+1) y || possible fuel (insertWeight q k) (k+1) y

theorem possible_of_extension (fuel : Nat) {q k y} (h : Extends q k y) :
    possible fuel q k y = true := by
  induction fuel generalizing q k y with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨n, hn⟩ := extension_residue h
    have hlow : q 1 ≤ y := by omega
    have heq : y-q 1 = 2^k*n := by omega
    have hmod : (y-q 1) % 2^k = 0 := by simp [heq]
    simp only [possible]
    split
    · rfl
    · next he =>
      rw [if_neg (by simp [Nat.not_lt_of_ge hlow, hmod])]
      cases h with
      | done => exact (he rfl).elim
      | skip h' => simp [ih h']
      | take h' => simp [ih h']

theorem rejected_no_extension (fuel : Nat) (q : State) (k y : Nat)
    (hr : possible fuel q k y = false) : ¬ Extends q k y := by
  intro h
  have := possible_of_extension fuel h
  simp [hr] at this

/-- Every finite list of ascending exponent choices is admitted by Extends. -/
def applyBits : State → Nat → List Bool → State
  | q, _, [] => q
  | q, k, false :: t => applyBits q (k+1) t
  | q, k, true :: t => applyBits (insertWeight q k) (k+1) t

theorem ordinary_list_extends (bs : List Bool) (q : State) (k : Nat) :
    Extends q k (applyBits q k bs 1) := by
  induction bs generalizing q k with
  | nil => exact .done _ _
  | cons b bs ih =>
    cases b with
    | false => exact .skip (ih q (k+1))
    | true => exact .take (ih (insertWeight q k) (k+1))

#eval applyBits (fun _ => 1) 1 [true,true,true] 3
example : ¬ Extends (fun _ => 1) 1 (applyBits (fun _ => 1) 1 [true,true,true] 3) := by
  apply rejected_no_extension 23
  decide

#print axioms extension_residue
#print axioms possible_of_extension
#print axioms rejected_no_extension
#print axioms ordinary_list_extends
end AdjacentMoments
