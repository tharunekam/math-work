import Std

namespace Erdos142Interval90.Resolution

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

def resolve (a b : Clause) : Clause :=
  let pos := a.1 &&& b.2
  if pos = 0 then mergeAt (Nat.log2 (b.1 &&& a.2)) b a
  else mergeAt (Nat.log2 pos) a b

theorem resolve_sat {v : Valuation} {a b : Clause}
    (ha : Sat v a) (hb : Sat v b) : Sat v (resolve a b) := by
  by_cases hz : (a.1 &&& b.2) = 0
  · simpa [resolve, hz] using mergeAt_sat v (Nat.log2 (b.1 &&& a.2)) hb ha
  · simpa [resolve, hz] using mergeAt_sat v (Nat.log2 (a.1 &&& b.2)) ha hb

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

example : lookup 3 (fun i => if i = 0 then (3,0) else if i = 1 then (0,1) else (0,2))
    (build 3 (fun i => if i = 0 then (3,0) else if i = 1 then (0,1) else (0,2))
      (fun _ => [0,1,2]) 1) 3 = (0,0) := by decide +kernel

end Erdos142Interval90.Resolution
