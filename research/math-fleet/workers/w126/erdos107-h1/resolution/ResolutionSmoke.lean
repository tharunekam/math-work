import Mathlib

namespace W134Resolution

abbrev Clause := Nat × Nat
abbrev Valuation := Nat → Bool

def Sat (v : Valuation) (c : Clause) : Prop :=
  (∃ i, c.1.testBit i = true ∧ v i = true) ∨
  (∃ i, c.2.testBit i = true ∧ v i = false)

def taut : Clause := (1, 1)

theorem taut_sat (v : Valuation) : Sat v taut := by
  cases h : v 0 with
  | false => exact Or.inr ⟨0, by decide, h⟩
  | true => exact Or.inl ⟨0, by decide, h⟩

theorem empty_unsat (v : Valuation) : ¬ Sat v (0, 0) := by
  rintro (⟨i, hi, _⟩ | ⟨i, hi, _⟩) <;> simp at hi

def mergeAt (i : Nat) (a b : Clause) : Clause :=
  ((a.1 ^^^ (2 ^ i)) ||| b.1, a.2 ||| (b.2 ^^^ (2 ^ i)))

theorem mergeAt_sat (v : Valuation) (i : Nat) {a b : Clause}
    (ha : Sat v a) (hb : Sat v b) : Sat v (mergeAt i a b) := by
  cases h : v i with
  | false =>
    rcases ha with ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩
    · have hne : i ≠ j := by rintro rfl; simp_all
      exact Or.inl ⟨j, by simp [mergeAt, hne, hj], hv⟩
    · exact Or.inr ⟨j, by simp [mergeAt, hj], hv⟩
  | true =>
    rcases hb with ⟨j, hj, hv⟩ | ⟨j, hj, hv⟩
    · exact Or.inl ⟨j, by simp [mergeAt, hj], hv⟩
    · have hne : i ≠ j := by rintro rfl; simp_all
      exact Or.inr ⟨j, by simp [mergeAt, hne, hj], hv⟩

/-- Halving preserves the one-bit test for even numbers. For an odd input,
halving the input and its predecessor gives the same number, which must be zero. -/
private theorem oneBitPow (n : Nat) (hn : n ≠ 0) (hm : n &&& (n-1) = 0) :
    ∃ i : Nat, n = 2^i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hd : n / 2 &&& ((n - 1) / 2) = 0 := by
      rw [← Nat.and_div_two, hm] <;> rfl
    by_cases odd : n % 2 = 1
    · have e : (n-1)/2 = n/2 := by omega
      rw [e] at hd
      have hzero : n / 2 = 0 := by simpa using hd
      exact ⟨0, by simp; omega⟩
    · have hhalf : n / 2 ≠ 0 := by omega
      have e : (n-1)/2 = n/2-1 := by omega
      rw [e] at hd
      obtain ⟨i, hi⟩ := ih (n/2) (by omega) hhalf hd
      refine ⟨i+1, ?_⟩
      rw [pow_succ, ← hi]
      omega

/-- Resolve using the opposing bit directly. Invalid or ambiguous masks
return the universally satisfied clause. The executable path uses no logarithm. -/
def mergeBit (p : Nat) (a b : Clause) : Clause :=
  if p = 0 then taut else if p &&& (p - 1) = 0 then
    ((a.1 ^^^ p) ||| b.1, a.2 ||| (b.2 ^^^ p))
  else taut

theorem mergeBit_sat {v : Valuation} {a b : Clause}
    (ha : Sat v a) (hb : Sat v b) (p : Nat) : Sat v (mergeBit p a b) := by
  by_cases hp : p = 0
  · simp only [mergeBit, if_pos hp]
    exact taut_sat v
  · by_cases hm : p &&& (p-1) = 0
    · rw [mergeBit, if_neg hp, if_pos hm]
      obtain ⟨i, rfl⟩ := oneBitPow p hp hm
      exact mergeAt_sat v i ha hb
    · simpa only [mergeBit, if_neg hp, if_neg hm] using taut_sat v

def resolve (a b : Clause) : Clause :=
  let pos := a.1 &&& b.2
  if pos = 0 then mergeBit (b.1 &&& a.2) b a else mergeBit pos a b

theorem resolve_sat {v : Valuation} {a b : Clause}
    (ha : Sat v a) (hb : Sat v b) : Sat v (resolve a b) := by
  by_cases hz : (a.1 &&& b.2) = 0
  · simpa [resolve, hz] using mergeBit_sat hb ha (b.1 &&& a.2)
  · simpa [resolve, hz] using mergeBit_sat ha hb (a.1 &&& b.2)

def encode : List Nat → Clause
  | [] => (0, 0)
  | l :: ls =>
    let c := encode ls
    let bit := 2 ^ (l / 2)
    if l % 2 = 1 then (c.1 ||| bit, c.2) else (c.1, c.2 ||| bit)

theorem encode_sat (v : Valuation) {ls : List Nat} {l : Nat}
    (hm : l ∈ ls) (hv : v (l / 2) = decide (l % 2 = 1)) : Sat v (encode ls) := by
  induction ls with
  | nil => simp at hm
  | cons a as ih =>
    rcases List.mem_cons.mp hm with he | ht
    · subst a
      by_cases h : l % 2 = 1
      · exact Or.inl ⟨l / 2, by simp [encode, h], by simpa [h] using hv⟩
      · exact Or.inr ⟨l / 2, by simp [encode, h], by simpa [h] using hv⟩
    · rcases ih ht with ⟨i, hi, huv⟩ | ⟨i, hi, huv⟩
      · exact Or.inl ⟨i, by by_cases h : a % 2 = 1 <;> simp [encode, h, hi], huv⟩
      · exact Or.inr ⟨i, by by_cases h : a % 2 = 1 <;> simp [encode, h, hi], huv⟩

def lookup (count : Nat) (source : Nat → Clause) (cache : Array Clause) (j : Nat) : Clause :=
  if j < count then source j
  else if h : j - count < cache.size then cache[j-count] else taut

def Good (v : Valuation) (cache : Array Clause) : Prop := ∀ c ∈ cache, Sat v c

theorem lookup_sat {v : Valuation} {n : Nat} {source : Nat → Clause} {cache : Array Clause}
    (hs : ∀ i, i < n → Sat v (source i)) (hc : Good v cache) (j : Nat) :
    Sat v (lookup n source cache j) := by
  unfold lookup
  split
  · exact hs _ ‹_›
  · split
    · exact hc _ (Array.getElem_mem _)
    · exact taut_sat _

def collect (get : Nat → Clause) : Clause → List Nat → Clause
  | c, [] => c
  | c, i :: tail => collect get (resolve c (get i)) tail

theorem collect_sat {v : Valuation} {get : Nat → Clause}
    (hg : ∀ j, Sat v (get j)) (tail : List Nat) (c : Clause) (hc : Sat v c) :
    Sat v (collect get c tail) := by
  induction tail generalizing c with
  | nil => exact hc
  | cons x xs ih => exact ih _ (resolve_sat hc (hg x))

def derive (get : Nat → Clause) : List Nat → Clause
  | [] => taut
  | i :: tail => collect get (get i) tail

theorem derive_sat {v : Valuation} {get : Nat → Clause} (hg : ∀ j, Sat v (get j))
    (row : List Nat) : Sat v (derive get row) := by
  cases row with
  | nil => exact taut_sat _
  | cons i tail => exact collect_sat hg tail _ (hg i)

def build (count : Nat) (source : Nat → Clause) (parents : Nat → List Nat) : Nat → Array Clause
  | 0 => #[]
  | k+1 =>
    let cache := build count source parents k
    cache.push (derive (lookup count source cache) (parents k))

theorem build_good {v : Valuation} {count : Nat} {source : Nat → Clause}
    (hs : ∀ i, i < count → Sat v (source i)) (parents : Nat → List Nat) (k : Nat) :
    Good v (build count source parents k) := by
  induction k with
  | zero => simp [Good, build]
  | succ k ih =>
    intro c hc
    rcases Array.mem_push.mp hc with hp | rfl
    · exact ih c hp
    · exact derive_sat (lookup_sat hs ih) _

theorem contradiction {v : Valuation} {n : Nat} {source : Nat → Clause}
    {parents : Nat → List Nat} {k j : Nat}
    (hs : ∀ i, i < n → Sat v (source i))
    (he : lookup n source (build n source parents k) j = (0, 0)) : False := by
  have h := lookup_sat hs (build_good hs parents k) j
  rw [he] at h
  exact empty_unsat _ h

end W134Resolution

namespace W140PureReplay

open W134Resolution

/-- Add literals to a sound resolvent. -/
def weaken (a b : Clause) : Clause := (a.1 ||| b.1, a.2 ||| b.2)

theorem weaken_sat {v : Valuation} {a : Clause} (b : Clause) (h : Sat v a) :
    Sat v (weaken a b) := by
  rcases h with ⟨i,hi,hv⟩ | ⟨i,hi,hv⟩
  · exact Or.inl ⟨i, by simp [weaken, hi], hv⟩
  · exact Or.inr ⟨i, by simp [weaken, hi], hv⟩

/-- Inspect only unresolved clauses in subsequent sweeps. An empty result means
that propagation did not derive a conflict. Returned row numbers are untrusted. -/
def sweep (p n : Nat) (used : List Nat) (remain : List (Nat × Clause)) :
    List (Nat × Clause) → Nat × Nat × List Nat × List (Nat × Clause) × Bool
  | [] => (p,n,used,remain.reverse,false)
  | (j,(a,b)) :: rows =>
    let x := a - (a &&& p)
    let y := b - (b &&& n)
    if x = 0 ∧ y = 0 then (p,n,j::used,[],true)
    else if y = 0 ∧ x &&& (x-1) = 0 then
      if n &&& x = 0 then sweep p (n ||| x) (j::used) remain rows
      else sweep p n used remain rows
    else if x = 0 ∧ y &&& (y-1) = 0 then
      if p &&& y = 0 then sweep (p ||| y) n (j::used) remain rows
      else sweep p n used remain rows
    else sweep p n used ((j,(a,b))::remain) rows

def close : Nat → Nat → Nat → List Nat → List (Nat × Clause) → List Nat
  | 0, _, _, _, _ => []
  | f+1, p, n, used, rows =>
    let (p',n',refs,remaining,done) := sweep p n used [] rows
    if done then refs
    else if p' = p ∧ n' = n then [] else close f p' n' refs remaining

def consequence (get : Nat → Clause) (row : List Nat) : Clause :=
  let terms := row.map fun j => (j, get j)
  let total := terms.foldl (fun x e => weaken x e.2) (0,0)
  let both := total.1 &&& total.2
  let bound := (total.1 ^^^ both, total.2 ^^^ both)
  let chain := close (row.length + 1) bound.1 bound.2 [] terms
  weaken (derive get chain) bound

theorem consequence_sat {v : Valuation} {get : Nat → Clause}
    (hg : ∀ j, Sat v (get j)) (ids : List Nat) : Sat v (consequence get ids) := by
  exact weaken_sat _ (derive_sat hg _)

/-- Bound-checked prior-row access. An invalid index returns a tautology. -/
def entry (cache : Array Clause) (i : Nat) : Clause :=
  if h : i < cache.size then cache[i] else taut

theorem entry_sat {v : Valuation} {cache : Array Clause} (h : Good v cache) (i : Nat) :
    Sat v (entry cache i) := by
  unfold entry
  split
  · exact h _ (Array.getElem_mem _)
  · exact taut_sat _

def build (count : Nat) (source : Nat → Clause) (parents : Nat → List Nat) :
    Nat → Array Clause
  | 0 => #[]
  | j+1 =>
    let old := build count source parents j
    old.push (if j < count then source j else consequence (entry old) (parents j))

theorem build_good {v : Valuation} {count : Nat} {source : Nat → Clause}
    (hs : ∀ i, i < count → Sat v (source i)) (parents : Nat → List Nat) (k : Nat) :
    Good v (build count source parents k) := by
  induction k with
  | zero => simp [Good, build]
  | succ k ih =>
    intro c hc
    rw [build] at hc
    rcases Array.mem_push.mp hc with hp | he
    · exact ih _ hp
    · subst c
      by_cases hk : k < count
      · simpa only [if_pos hk] using hs k hk
      · simpa only [if_neg hk] using consequence_sat (entry_sat ih) (parents k)

theorem contradiction {v : Valuation} {count : Nat} {source : Nat → Clause}
    {parents : Nat → List Nat} {k j : Nat} (hs : ∀ i, i < count → Sat v (source i))
    (he : entry (build count source parents k) j = (0,0)) : False := by
  have h := entry_sat (build_good hs parents k) j
  rw [he] at h
  exact empty_unsat _ h

end W140PureReplay
namespace W126Blocks
open W134Resolution

def entry (a : Array Clause) (j : Nat) : Clause :=
  if h : j < a.size then a[j] else taut

theorem entry_sat {v : Valuation} {a : Array Clause} (h : Good v a) (j : Nat) :
    Sat v (entry a j) := by
  unfold entry
  split
  · exact h _ (Array.getElem_mem _)
  · exact taut_sat _

def PrefixGood (v : Valuation) (expected : Nat → Clause) (stop : Nat) :=
  ∀ j, j < stop → Sat v (expected j)

def readPrior (start : Nat) (expected : Nat → Clause) (localRows : Array Clause) (j : Nat) :=
  if j < start then expected j else entry localRows (j-start)

theorem readPrior_sat {v : Valuation} {start : Nat} {expected : Nat → Clause}
    {localRows : Array Clause} (hp : PrefixGood v expected start) (hl : Good v localRows) (j : Nat) :
    Sat v (readPrior start expected localRows j) := by
  unfold readPrior
  split
  · exact hp _ ‹_›
  · exact entry_sat hl _

def runBlock (start : Nat) (expected : Nat → Clause) (parents : Nat → List Nat) :
    Nat → Array Clause
  | 0 => #[]
  | k+1 =>
    let a := runBlock start expected parents k
    a.push (derive (readPrior start expected a) (parents (start+k)).reverse)

theorem block_good {v : Valuation} {start : Nat} {expected : Nat → Clause}
    (parents : Nat → List Nat) (hp : PrefixGood v expected start) (n : Nat) :
    Good v (runBlock start expected parents n) := by
  induction n with
  | zero => simp [Good, runBlock]
  | succ k ih =>
    intro c hc
    rw [runBlock] at hc
    rcases Array.mem_push.mp hc with h | rfl
    · exact ih _ h
    · exact derive_sat (readPrior_sat hp ih) _

def checked (start n : Nat) (expected : Nat → Clause) (parents : Nat → List Nat) : Bool :=
  let a := runBlock start expected parents n
  (List.range n).all fun k =>
    let want := expected (start+k)
    decide (want = taut ∨ entry a k = want)

theorem extend {v : Valuation} {start n : Nat} {expected : Nat → Clause}
    {parents : Nat → List Nat} (hp : PrefixGood v expected start)
    (ok : checked start n expected parents = true) : PrefixGood v expected (start+n) := by
  intro j hj
  by_cases h : j < start
  · exact hp j h
  have hm : j-start ∈ List.range n := List.mem_range.mpr (by omega)
  have hz := List.all_eq_true.mp ok (j-start) hm
  have e : expected (start+(j-start)) = taut ∨
      entry (runBlock start expected parents n) (j-start) = expected (start+(j-start)) :=
    of_decide_eq_true hz
  have hj' : start+(j-start) = j := by omega
  rw [hj'] at e
  rcases e with ht | he
  · rw [ht]
    exact taut_sat _
  · rw [← he]
    exact entry_sat (block_good parents hp n) _

end W126Blocks

namespace FleetSmoke
open W134Resolution

def positives (j : Nat) : Clause :=
  if j = 0 then (3,0) else if j = 1 then (0,1) else if j = 2 then (0,2) else (0,0)

def incoming (j : Nat) := if j = 3 then [1,2,0] else []

example : W126Blocks.checked 3 1 positives incoming = true := by decide +kernel
example : W140PureReplay.entry (W140PureReplay.build 3 positives incoming 4) 3 = (0,0) := by decide +kernel
example : W140PureReplay.consequence (fun i => if i = 0 then (1,2) else (2,1)) [0,1] = taut := by decide +kernel

def cycle (j : Nat) : Clause :=
  if j = 0 then (1,2) else if j = 1 then (2,1) else (0,0)

example : W126Blocks.checked 2 1 cycle (fun _ => [0,1]) = false := by decide +kernel
example : W126Blocks.checked 3 1 positives (fun _ => [0,99]) = false := by decide +kernel

end FleetSmoke
