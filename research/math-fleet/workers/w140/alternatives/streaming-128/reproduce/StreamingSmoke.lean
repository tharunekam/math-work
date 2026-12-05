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

/- The residue table proposes an index. The resolution soundness lemma applies to every index. -/
def pivotFrames : Array Nat := #[0x1855b4c5e014cce5c803569df334027780100000,0x588626c15c41932669e15ac543b8cf3a57309804,0x2c16c8fc55540ef3ecd0314ea3257489c278c405,0x2096327463441b11f55d48107351338119b1a9e2,0x8f0c66b4eb4b8ca2d97582e283fc28372327f806,0x6d8b13d96d1064006856511513ccf06a8fc268d1,0x1752151d0862cd56ed34736055519c7146b04de3,0x454830756423c9e2986460111165b28e07e2b15e,0x6120c112290ed007a02974cdd00233695ff39007,0x1a23d3e4c78bdae660ec0912f5c0cb000b70cd76,0x2a9456e552044f4060f1261ab2d0fd7f09b1ecd2,0x289b7058b21e4f76596e0c442798003881b29057,0x24dce72206301551c19d4e9c61b86c64814651e4,0x5a05e55d22129481c9098758c67cd6761bc4f135,0x8581741125f45a729b3506398207f474ad3095f,0x21d166f88485c1e4f965868904dc9f0b8a725465,0x465d4638de7e00068634705a63620088ce576808,0x2d8552a0d848451d22a2283c42d017b5e987c2a,0x3a0251813014971564cc77400490b87c43413177,0x80c692be3e53cfa310c889a30585af415995a8ed,0x6a4998edac4b4b5828fe36dfd2049c43c7c47cd3,0x8dcab17146629ba73153710126d4f51001950cf2,0x3260c430e9e774800690e34501c238a55fc58,0x384a32a5b80401725cb37ec7a19cf88b99708d6f,0x75d3b249c72fc6f4e46d64593284151e1950c1e5,0xb494081cf5f1c950207470c159d56124718719e,0x7b21e4618d7dda0700d7889d9219bd8593d86536,0x4116939c5f14558771237c04b02949844732250a,0xfd426a23a4b209368804391e808ae538c389560,0x8b422001820e5d168d132357e8d85b625cb70db4,0x1221b758912f938640a01dc2f380a803c967e866,0x840887ad177d9bf88485856180b01f5ed3f46d66,0x621c20f9a74acd9436015362440ce6141db7bc09,0x5e91a11dd52f58f1d8df039f98b0000e1a223235,0xdc8b61c3d4a90c5310213dee83dea7d6208502b,0x2ec0c0d9864a54b13a0e7d2135e4462f0750362b,0x125498b949df22e8354a04d7cd78]

def pivotIndex (mask : Nat) : Nat :=
  let residue := mask % 587
  (pivotFrames.getD (residue / 16) 0 >>> (10 * (residue % 16))) % 1024

def resolve (a b : Clause) : Clause :=
  let pos := a.1 &&& b.2
  if pos = 0 then mergeAt (pivotIndex (b.1 &&& a.2)) b a
  else mergeAt (pivotIndex pos) a b

theorem resolve_sat {v : Valuation} {a b : Clause}
    (ha : Sat v a) (hb : Sat v b) : Sat v (resolve a b) := by
  by_cases hz : (a.1 &&& b.2) = 0
  · simpa [resolve, hz] using mergeAt_sat v (pivotIndex (b.1 &&& a.2)) hb ha
  · simpa [resolve, hz] using mergeAt_sat v (pivotIndex (a.1 &&& b.2)) ha hb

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

def Good (v : Valuation) (cache : Array Clause) : Prop := ∀ c ∈ cache, Sat v c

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

end W140PureReplay

namespace W140Blocks
open W134Resolution

/-- Local rows are newest first. Any missing position is a tautology. -/
def entry : List Clause → Nat → Clause
  | [], _ => taut
  | c :: _, 0 => c
  | _ :: cs, j+1 => entry cs j

def Known (v : Valuation) : List Clause → Prop
  | [] => True
  | c :: cs => Sat v c ∧ Known v cs

theorem entry_sat {v : Valuation} {rows : List Clause} (h : Known v rows) (j : Nat) :
    Sat v (entry rows j) := by
  induction rows generalizing j with
  | nil => exact taut_sat _
  | cons c cs ih =>
    cases j with
    | zero => exact h.1
    | succ j =>
      apply ih
      exact h.2

def PrefixGood (v : Valuation) (expected : Nat → Clause) (stop : Nat) :=
  ∀ j, j < stop → Sat v (expected j)

def prior (start pos : Nat) (expected : Nat → Clause) (rows : List Clause) (j : Nat) :=
  if j < start then expected j else entry rows (pos-1-j)

theorem prior_sat {v : Valuation} {start pos : Nat} {expected : Nat → Clause}
    {rows : List Clause} (hp : PrefixGood v expected start) (hl : Known v rows) (j : Nat) :
    Sat v (prior start pos expected rows j) := by
  unfold prior
  split
  · exact hp _ ‹_›
  · exact entry_sat hl _

/-- Check each exported row as soon as it is derived. -/
def scan (start : Nat) (expected : Nat → Clause) (parents : Nat → List Nat) :
    Nat → Nat → List Clause → Bool
  | 0, _, _ => true
  | k+1, pos, rows =>
    let c := W140PureReplay.consequence (prior start pos expected rows) (parents pos)
    if expected pos = taut ∨ c = expected pos then
      scan start expected parents k (pos+1) (c::rows)
    else false

theorem scan_sound {v : Valuation} {start : Nat} {expected : Nat → Clause}
    {parents : Nat → List Nat} (hp : PrefixGood v expected start) (k pos : Nat)
    (rows : List Clause) (hr : Known v rows) (hpos : PrefixGood v expected pos)
    (ok : scan start expected parents k pos rows = true) : PrefixGood v expected (pos+k) := by
  induction k generalizing pos rows with
  | zero => simpa using hpos
  | succ k ih =>
    let c := W140PureReplay.consequence (prior start pos expected rows) (parents pos)
    have hc : Sat v c := W140PureReplay.consequence_sat (prior_sat hp hr) _
    change (if expected pos = taut ∨ c = expected pos then
      scan start expected parents k (pos+1) (c::rows) else false) = true at ok
    by_cases h : expected pos = taut ∨ c = expected pos
    · rw [if_pos h] at ok
      have hx : PrefixGood v expected (pos+1) := by
        intro j hj
        by_cases hj' : j < pos
        · exact hpos j hj'
        · have he : j = pos := by omega
          subst j
          rcases h with ht | ht
          · rw [ht]
            exact taut_sat _
          · rwa [← ht]
      have hnext := ih (pos+1) (c::rows) (show Known v (c::rows) from ⟨hc, hr⟩) hx ok
      have he : pos+1+k = pos+(k+1) := by omega
      rwa [he] at hnext
    · simp [h] at ok

def checked (start n : Nat) (expected : Nat → Clause) (parents : Nat → List Nat) : Bool :=
  scan start expected parents n start []

theorem extend {v : Valuation} {start n : Nat} {expected : Nat → Clause}
    {parents : Nat → List Nat} (hp : PrefixGood v expected start)
    (ok : checked start n expected parents = true) : PrefixGood v expected (start+n) :=
  scan_sound hp n start [] (by trivial) hp ok

end W140Blocks

namespace StreamExamples
open W134Resolution
def expected (i : Nat) : Clause :=
  if i = 0 then (1,0) else if i = 1 then (0,1) else (0,0)
def parents (i : Nat) : List Nat := if i = 2 then [0,1] else [2]
example : W140Blocks.checked 2 2 expected parents = true := by decide +kernel
example : W140Blocks.checked 3 1 expected parents = true := by decide +kernel
example : W140Blocks.checked 2 2 expected (fun _ => [0,7]) = false := by decide +kernel
example : W140Blocks.checked 2 1 (fun i => if i = 2 then (2,0) else expected i) parents = false := by decide +kernel
end StreamExamples
#print axioms W140Blocks.extend
