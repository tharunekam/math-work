import Init.Data.Nat.Mod
import Init.Data.List.Lemmas
import Init.Omega

namespace Rule30AgreementDigits

def phases : List Nat := [0, 4, 30643585028, 68719476740, 120259084288, 120259084292, 137438953476, 202926718980, 257698037764, 305521491972, 343597383680, 377957122052, 395136991232, 395136991236, 515396075524, 532575944708, 618475290624, 652835028996, 721554505728, 790273982468, 807453851648, 824633720832, 824633720836, 893353197572, 962072674308, 996432412672, 1027560439812, 1082331758592]

def digit (m r : Nat) : Nat := m / 2^r % 2

def six (m : Nat) : List Nat :=
  [digit m 2, digit m 34, digit m 35, digit m 36, digit m 37, digit m 38]

def futureFree : List Nat := [41,43,44,45,47,48,50,51,52,54]
def futureOdd : List Nat := [40,42,46,49,53,55,56,57]

private theorem six_check :
    phases.all (fun a => phases.all (fun b => decide (six a = six b → a = b))) = true := by
  decide +kernel

/-- The six stated digits distinguish all 28 finite rank-40 residues. -/
theorem finite_six_injective {a b : Nat} (ha : a ∈ phases) (hb : b ∈ phases)
    (hs : six a = six b) : a = b := by
  have row := (List.all_eq_true.mp six_check) a ha
  have bitCheck := (List.all_eq_true.mp row) b hb
  exact (of_decide_eq_true bitCheck) hs

private theorem digit_before (m i k : Nat) :
    digit (m % 2^(i+(k+1))) i = digit m i := by
  unfold digit
  rw [Nat.pow_add, Nat.mod_mul_right_div_self, Nat.pow_succ, Nat.mod_mul_left_mod]

private theorem six_mod (m : Nat) : six (m % 2^40) = six m := by
  have a : digit (m%2^40) 2=digit m 2 := digit_before m 2 37
  have b : digit (m%2^40) 34=digit m 34 := digit_before m 34 5
  have c : digit (m%2^40) 35=digit m 35 := digit_before m 35 4
  have d : digit (m%2^40) 36=digit m 36 := digit_before m 36 3
  have e : digit (m%2^40) 37=digit m 37 := digit_before m 37 2
  have f : digit (m%2^40) 38=digit m 38 := digit_before m 38 1
  simp only [six,a,b,c,d,e,f]

private theorem lift_mod (m n r : Nat) (hp : m%2^r=n%2^r)
    (hd : digit m r=digit n r) : m%2^(r+1)=n%2^(r+1) := by
  calc
    m%2^(r+1) = m%2^r+2^r*digit m r := by simp only [Nat.pow_succ, Nat.mod_mul, digit]
    _ = n%2^r+2^r*digit n r := by rw [hp,hd]
    _ = n%2^(r+1) := by simp only [Nat.pow_succ, Nat.mod_mul, digit]

/-- The physical input to this arithmetic statement consists of membership in
the rank-40 phase list and the usual single allowed daughter at each odd
frontier record. No assumption is made about the choice of those daughters. -/
theorem sixteen_digits_determine_rank58 (m n : Nat)
    (hm : m%2^40 ∈ phases) (hn : n%2^40 ∈ phases)
    (hs : six m = six n)
    (hf : ∀ r ∈ futureFree, digit m r = digit n r)
    (ho : ∀ r ∈ futureOdd, m%2^r=n%2^r → digit m r = digit n r) :
    m%2^58=n%2^58 := by
  have base : m%2^40=n%2^40 :=
    finite_six_injective hm hn (by rw [six_mod,six_mod,hs])
  have up (k : Nat) (h : k ≤ 18) : m%2^(40+k)=n%2^(40+k) := by
    induction k with
    | zero => exact base
    | succ k ih =>
      have low := ih (by omega)
      have split : 40+k ∈ futureFree ∨ 40+k ∈ futureOdd := by
        simp [futureFree,futureOdd]
        omega
      apply lift_mod m n (40+k) low
      rcases split with hfree | hrec
      · exact hf _ hfree
      · exact ho _ hrec low
  exact up 18 (by decide)

#print axioms finite_six_injective
#print axioms sixteen_digits_determine_rank58

end Rule30AgreementDigits
