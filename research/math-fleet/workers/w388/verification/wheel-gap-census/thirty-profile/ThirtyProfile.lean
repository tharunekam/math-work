import Std.Tactic

/-! Exact normalized 30-tuples in [0,136] and their two-ended equality test. -/
namespace WheelThirty

def a : List Nat := [0,4,6,10,16,18,28,30,34,36,48,58,60,64,66,70,76,78,84,88,94,100,106,108,114,118,120,126,130,136]
def b : List Nat := [0,6,10,16,18,22,28,30,36,42,48,52,58,60,66,70,72,76,78,88,100,102,106,108,118,120,126,130,132,136]
def rows : List Nat := [3,5,7,11,13,17]
def primes23 : List Nat := [2,3,5,7,11,13,17,19,23]
def evens : List Nat := (List.range 69).map (fun n => 2*n)

def sieve (f : Nat → Nat) : List Nat → List Nat → List Nat
  | [], xs => xs
  | p :: ps, xs => sieve f ps (xs.filter (fun i => i % p != f p))

def candidates : List Nat → List Nat → List (List Nat)
  | [], xs => if 30 ≤ xs.length then [xs] else []
  | p :: ps, xs =>
    if xs.length < 30 then [] else
      (List.range p).flatMap (fun r =>
        if r = 0 then [] else candidates ps (xs.filter (fun i => i % p != r)))

theorem sieve_length_le (f : Nat → Nat) (ps xs : List Nat) :
    (sieve f ps xs).length ≤ xs.length := by
  induction ps generalizing xs with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    exact Nat.le_trans (ih _) (by apply List.length_filter_le)

theorem mem_candidates (f : Nat → Nat) (ps xs : List Nat)
    (row : ∀ p ∈ ps, 0 < f p ∧ f p < p)
    (sz : 30 ≤ (sieve f ps xs).length) : sieve f ps xs ∈ candidates ps xs := by
  induction ps generalizing xs with
  | nil =>
    change 30 ≤ xs.length at sz
    simp [candidates, sieve, sz]
  | cons p ps ih =>
    have bound := row p (List.mem_cons_self ..)
    have oldSize := Nat.le_trans sz (sieve_length_le f (p :: ps) xs)
    simp only [candidates, if_neg (by omega : ¬ xs.length < 30)]
    apply List.mem_flatMap.mpr
    refine ⟨f p, List.mem_range.mpr bound.2, ?_⟩
    rw [if_neg (by omega : f p ≠ 0)]
    exact ih _ (fun q hq => row q (List.mem_cons_of_mem p hq)) sz

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem exact_table : candidates rows evens = [a,b] := by decide +kernel

theorem only_two (f : Nat → Nat) (row : ∀ p ∈ rows, 0 < f p ∧ f p < p)
    (sz : 30 ≤ (sieve f rows evens).length) :
    sieve f rows evens = a ∨ sieve f rows evens = b := by
  have mem := mem_candidates f rows evens row sz
  rw [exact_table] at mem
  simpa using mem

def antiBound (l r : List Nat) : Bool :=
  (List.zipWith (fun x y => decide (x+y ≤ 136)) l r.reverse).all id

theorem opposite_of_bound {l r : List Nat} (hl : l=a ∨ l=b) (hr : r=a ∨ r=b)
    (good : antiBound l r = true) : (l=a ∧ r=b) ∨ (l=b ∧ r=a) := by
  have aa : antiBound a a = false := by decide
  have bb : antiBound b b = false := by decide
  rcases hl with rfl | rfl <;> rcases hr with rfl | rfl <;> simp_all

def misses (xs : List Nat) (p t : Nat) : Bool := xs.all (fun n => n % p != t)

private theorem residues_table :
    (primes23.all (fun p => (List.range p).all (fun u => (List.range p).all (fun v =>
      (!misses a p u) || (!misses b p v) || ((u+v)%p == 136%p))))) = true := by
  decide +kernel

theorem profile_sum {l r : List Nat} (opp : (l=a ∧ r=b) ∨ (l=b ∧ r=a))
    {p u v : Nat} (hp : p ∈ primes23) (hu : u<p) (hv : v<p)
    (hl : misses l p u = true) (hr : misses r p v = true) : (u+v)%p=136%p := by
  have top := List.all_eq_true.mp residues_table p hp
  rcases opp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have h1 := List.all_eq_true.mp top u (List.mem_range.mpr hu)
    have h2 := List.all_eq_true.mp h1 v (List.mem_range.mpr hv)
    simpa [hl,hr] using h2
  · have h1 := List.all_eq_true.mp top v (List.mem_range.mpr hv)
    have h2 := List.all_eq_true.mp h1 u (List.mem_range.mpr hu)
    simpa [hl,hr,Nat.add_comm v u] using h2

theorem finite_thirty_equality (f g : Nat → Nat)
    (fr : ∀ p ∈ rows, 0 < f p ∧ f p < p) (gr : ∀ p ∈ rows, 0 < g p ∧ g p < p)
    (fs : 30 ≤ (sieve f rows evens).length) (gs : 30 ≤ (sieve g rows evens).length)
    (good : antiBound (sieve f rows evens) (sieve g rows evens) = true)
    {p u v : Nat} (hp : p ∈ primes23) (hu : u<p) (hv : v<p)
    (hl : misses (sieve f rows evens) p u = true)
    (hr : misses (sieve g rows evens) p v = true) : (u+v)%p=136%p :=
  profile_sum (opposite_of_bound (only_two f fr fs) (only_two g gr gs) good) hp hu hv hl hr

def wheelPrimes : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]

/-- A pair of translated copies misses a common residue iff the classes missed by
a single normalized tuple contain two elements at the requested separation. -/
def allowedDiff (p s : Nat) : Bool :=
  (List.range p).any (fun r => misses a p r && misses a p ((r+s)%p))

def residueRule (p s : Nat) : Bool :=
  if primes23.contains p then s%p == 0 else
  if p = 31 then !([6,7,24,25] : List Nat).contains (s%p) else
  if p = 37 then !([6,31] : List Nat).contains (s%p) else true

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem all_differences :
    (wheelPrimes.all (fun p => (List.range p).all (fun s =>
      allowedDiff p s == residueRule p s))) = true := by decide +kernel

theorem exact_pair_spacing {p s : Nat} (hp : p ∈ wheelPrimes) (hs : s < p) :
    allowedDiff p s = residueRule p s := by
  have one := List.all_eq_true.mp all_differences p hp
  have two := List.all_eq_true.mp one s (List.mem_range.mpr hs)
  simpa using two

theorem first_multiple_excluded :
    primes23.prod = 223092870 ∧ 223092870%31 = 6 ∧
    446185740%31 = 12 ∧ 446185740%37 = 2 := by decide

#print axioms sieve_length_le
#print axioms mem_candidates
#print axioms only_two
#print axioms opposite_of_bound
#print axioms profile_sum
#print axioms finite_thirty_equality
#print axioms exact_pair_spacing
#print axioms first_multiple_excluded

end WheelThirty
