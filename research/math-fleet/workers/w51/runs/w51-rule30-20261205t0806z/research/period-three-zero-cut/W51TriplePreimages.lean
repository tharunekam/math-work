import W51TripleEscape

namespace W51.TriplePreimages
open W51.ForcedPacked (tick physical)

private def back (n : Nat) : Nat → Bool
  | 0 => false
  | j+1 => n.testBit j

private theorem inverse_bit (x y j : Nat) (image : tick false x=y) :
    x.testBit (j+1)=xor (y.testBit j) (x.testBit j || back x j) := by
  have undo (a b : Bool) : a=xor (xor a b) b := by cases a <;> cases b <;> rfl
  rw [←image]
  cases j with
  | zero =>
    have wall := (physical (fun _ => false) x).1 0
    change (tick false x).testBit 0=xor (x.testBit 1) (x.testBit 0 || false) at wall
    rw [wall]
    exact undo _ _
  | succ j =>
    have inside := (physical (fun _ => false) x).2 0 j
    change (tick false x).testBit (j+1)=xor (x.testBit (j+2)) (x.testBit (j+1) || x.testBit j) at inside
    rw [inside]
    exact undo _ _

/-- Reconstruct a predecessor from its first bit, proceeding from the
white wall toward increasing western indices. -/
def rewind (y : Nat) (a : Bool) : Nat → Bool × Bool
  | 0 => (false,a)
  | j+1 =>
    let previous := rewind y a j
    (previous.2,xor (y.testBit j) (previous.2 || previous.1))

theorem rewind_value (x y j : Nat) (image : tick false x=y) :
    rewind y (x.testBit 0) j=(back x j,x.testBit j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [rewind,ih]
    exact congrArg (fun b => (x.testBit j,b)) (inverse_bit x y j image).symm

def blocked (y h : Nat) : Bool := (rewind y false h).2 && (rewind y true h).2

/-- Beyond the highest possible one in the target, a remaining black
predecessor bit propagates forever. If both initial choices do this, the
integer has no finite predecessor. -/
theorem no_predecessor (y h : Nat) (width : y<2^h) (reject : blocked y h=true) :
    ∀ x,tick false x≠y := by
  intro x image
  obtain ⟨off,on⟩ := Bool.and_eq_true_iff.mp reject
  have first : (rewind y (x.testBit 0) h).2=true := by
    cases bit : x.testBit 0
    · exact off
    · exact on
  have permanent (k : Nat) : (rewind y (x.testBit 0) (h+k)).2=true := by
    induction k with
    | zero => exact first
    | succ k ih =>
      have beyond : y.testBit (h+k)=false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le width (Nat.pow_le_pow_of_le (by decide) (by omega)))
      change xor (y.testBit (h+k)) ((rewind y (x.testBit 0) (h+k)).2 ||
        (rewind y (x.testBit 0) (h+k)).1)=true
      rw [beyond,ih] <;> rfl
  have stuck := permanent x
  rw [rewind_value x y (h+x) image] at stuck
  have endAt : x.testBit (h+x)=false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=x)) (Nat.pow_le_pow_of_le (by decide) (by omega)))
  change x.testBit (h+x)=true at stuck
  rw [endAt] at stuck
  contradiction

/-- The aligned exceptional quotients observed after 27 surviving triples
in the sixty-bit computation. Their individual nonimage claims are
independent of the separate completeness certificate. -/
def exceptional : List Nat := [
  497341173776539772, 497341173795783721, 507846255462063420,
  507846255462794209, 507846255462856884, 507846255463082985,
  507846258472228468, 507846258472229025, 691510332268168161,
  691510332268230836, 691515397738310633, 691515397740436796,
  713032962994673268, 713032962994673825, 713033033240721588,
  713033033240724449, 713033038771035452, 713033038833724393,
  713552483537628476, 713552483537656809, 726064863373405161,
  726064863377310689, 726064863377373364, 726064863523380540,
  774144590216900073, 774144590217202356, 774144590217220577,
  774144590217344828, 788650757913075836, 788650757915542569,
  788660809610794612, 788660809610795169, 1030736143479712745,
  1030736143483618273, 1030736143483680948, 1030736143629688124]

private def cert (n : Nat) := decide (2^58≤n ∧ 4*n<2^66) && blocked (4*n) 66

theorem all_certified : exceptional.all cert=true := by decide +kernel

private theorem valid_at {rows : List Nat} {n : Nat} (inside : n∈rows) (pass : rows.all cert=true) :
    cert n=true := by
  induction rows with
  | nil => simp at inside
  | cons head rest ih =>
    change (cert head && rest.all cert)=true at pass
    obtain ⟨first,later⟩ := Bool.and_eq_true_iff.mp pass
    rcases List.mem_cons.mp inside with equal|there
    · simpa only [equal] using first
    · exact ih there later

theorem all_impossible (n : Nat) (list : n∈exceptional) :
    2^58≤n ∧ ∀ x,tick false x≠4*n := by
  obtain ⟨dim,reject⟩ := Bool.and_eq_true_iff.mp (valid_at list all_certified)
  have bounds : 2^58≤n ∧ 4*n<2^66 := of_decide_eq_true dim
  exact ⟨bounds.1,no_predecessor _ _ bounds.2 reject⟩

#print axioms rewind_value
#print axioms no_predecessor
#print axioms all_certified
#print axioms all_impossible
end W51.TriplePreimages
