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
  induction n using Nat.strongRecOn
  rename_i n ih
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
    rw [Nat.pow_succ, ← hi]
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
namespace W126Blocks
open W134Resolution

/-- The head is the most recently derived clause. A missing entry gives a tautology. -/
def entry : List Clause → Nat → Clause
  | [], _ => taut
  | c :: _, 0 => c
  | _ :: cs, k+1 => entry cs k

def Known (v : Valuation) : List Clause → Prop
  | [] => True
  | c :: cs => Sat v c ∧ Known v cs

theorem entry_sat {v : Valuation} {a : List Clause} (h : Known v a) (j : Nat) :
    Sat v (entry a j) := by
  induction a generalizing j with
  | nil => exact taut_sat _
  | cons c cs ih =>
    cases j with
    | zero => exact h.1
    | succ j =>
      apply ih
      exact h.2

def PrefixGood (v : Valuation) (expected : Nat → Clause) (stop : Nat) :=
  ∀ j, j < stop → Sat v (expected j)

def readPrior (start k : Nat) (expected : Nat → Clause) (rows : List Clause) (j : Nat) :=
  if j < start then expected j else entry rows (k-1-(j-start))

theorem readPrior_sat {v : Valuation} {start k : Nat} {expected : Nat → Clause}
    {rows : List Clause} (hp : PrefixGood v expected start) (hl : Known v rows) (j : Nat) :
    Sat v (readPrior start k expected rows j) := by
  unfold readPrior
  split
  · exact hp _ ‹_›
  · exact entry_sat hl _

def runBlock (start : Nat) (expected : Nat → Clause) (parents : Nat → List Nat) :
    Nat → List Clause
  | 0 => []
  | k+1 =>
    let rows := runBlock start expected parents k
    derive (readPrior start k expected rows) (parents (start+k)).reverse :: rows

theorem block_good {v : Valuation} {start : Nat} {expected : Nat → Clause}
    (parents : Nat → List Nat) (hp : PrefixGood v expected start) (n : Nat) :
    Known v (runBlock start expected parents n) := by
  induction n with
  | zero => trivial
  | succ k ih =>
    exact ⟨derive_sat (readPrior_sat hp ih) _, ih⟩

def checked (start n : Nat) (expected : Nat → Clause) (parents : Nat → List Nat) : Bool :=
  let rows := runBlock start expected parents n
  (List.range n).all fun k =>
    let want := expected (start+k)
    decide (want = taut ∨ entry rows (n-1-k) = want)

theorem extend {v : Valuation} {start n : Nat} {expected : Nat → Clause}
    {parents : Nat → List Nat} (hp : PrefixGood v expected start)
    (ok : checked start n expected parents = true) : PrefixGood v expected (start+n) := by
  intro j hj
  by_cases h : j < start
  · exact hp j h
  have hm : j-start ∈ List.range n := List.mem_range.mpr (by omega)
  have hz := List.all_eq_true.mp ok (j-start) hm
  have e : expected (start+(j-start)) = taut ∨
      entry (runBlock start expected parents n) (n-1-(j-start)) = expected (start+(j-start)) :=
    of_decide_eq_true hz
  have hj' : start+(j-start) = j := by omega
  rw [hj'] at e
  rcases e with ht | he
  · rw [ht]
    exact taut_sat _
  · rw [← he]
    exact entry_sat (block_good parents hp n) _

end W126Blocks

namespace W126ListSmoke
open W134Resolution
def expected : Nat → Clause
  | 0 => (3, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (2, 0)
  | _ => (0, 0)
def parents : Nat → List Nat
  | 3 => [0, 1]
  | 4 => [3, 2]
  | _ => []
example : W126Blocks.checked 3 2 expected parents = true := by decide +kernel
example : W126Blocks.checked 3 1 expected parents = true := by decide +kernel
example : W126Blocks.checked 4 1 expected parents = true := by decide +kernel
example : W126Blocks.checked 3 2 (fun i => if i = 3 then (0,0) else expected i) parents = false := by decide +kernel
example : W126Blocks.checked 3 2 expected (fun i => if i = 4 then [0,0] else parents i) = false := by decide +kernel
#print axioms W126Blocks.extend
end W126ListSmoke
