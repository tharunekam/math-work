prelude
import Init.Data.Array.Basic
import Init.Tactics
import Init.Data.Bool
import Init.Data.Nat.Bitwise.Lemmas

namespace Fleet107

structure Clause where
  pos : Nat
  neg : Nat
  deriving Inhabited, DecidableEq, Repr

def Clause.Holds (c : Clause) (v : Nat → Bool) : Prop :=
  ∃ i, (c.pos.testBit i = true ∧ v i = true) ∨
       (c.neg.testBit i = true ∧ v i = false)

def Clause.both (a b : Clause) : Clause := ⟨a.pos ||| b.pos, a.neg ||| b.neg⟩

theorem Clause.holds_both_left {a : Clause} (b : Clause) {v} (h : a.Holds v) :
    (a.both b).Holds v := by
  obtain ⟨i, hi | hi⟩ := h
  · exact ⟨i, Or.inl ⟨by simp [both, Nat.testBit_or, hi.1], hi.2⟩⟩
  · exact ⟨i, Or.inr ⟨by simp [both, Nat.testBit_or, hi.1], hi.2⟩⟩

def Clause.cut (a b : Clause) (p : Nat) : Clause :=
  ⟨(a.pos ^^^ (2 ^ p)) ||| b.pos, a.neg ||| (b.neg ^^^ (2 ^ p))⟩

theorem Clause.holds_cut {a b : Clause} {v} (p : Nat) (ha : a.Holds v) (hb : b.Holds v) :
    (a.cut b p).Holds v := by
  have bnext (i : Nat) (hi : i ≠ p) : (2 ^ p : Nat).testBit i = false := by
    exact Nat.testBit_two_pow_of_ne (Ne.symm hi)
  cases hp : v p with
  | false =>
    obtain ⟨i, hi | hi⟩ := ha
    · have hne : i ≠ p := by intro e; subst i; simp [hp] at hi
      exact ⟨i, Or.inl ⟨by simp [cut, Nat.testBit_or, Nat.testBit_xor, hi.1, bnext i hne], hi.2⟩⟩
    · exact ⟨i, Or.inr ⟨by simp [cut, Nat.testBit_or, hi.1], hi.2⟩⟩
  | true =>
    obtain ⟨i, hi | hi⟩ := hb
    · exact ⟨i, Or.inl ⟨by simp [cut, Nat.testBit_or, hi.1], hi.2⟩⟩
    · have hne : i ≠ p := by intro e; subst i; simp [hp] at hi
      exact ⟨i, Or.inr ⟨by simp [cut, Nat.testBit_or, Nat.testBit_xor, hi.1, bnext i hne], hi.2⟩⟩

/-- Table of discrete logarithms for the powers with exponents 0 through 533 modulo 541.
    Every returned index gives a sound resolution, including for arbitrary inputs. -/
def pivotIndex (mask : Nat) : Nat :=
  (0x10e43d76440e25de10445de38c195e1938454a4497177de83905c069ca5e4b66502a8480952ca044c815c9e4781d57a5fb3959a1755a06db272d605e8f62ddd9655520ae0984c340292153041284c445167209ed5cc1679427785577591e7a91b7f0763989266dff1794556c71070996cc7973108585bc5ed313dce92e0fe768b26583054c950b13c82821851a50d59e02c47488575354010a022888a3158d455c25a06120cce7b8005d20e05d48799c80a09e789f95615e75e0747cc27ac25470747f46f1ddba39cb024c1f670558018b17c005189c570c01c9b807589269b66d0a71e8a9735a94247c5892c6f4ab5f1814c9cf3e04f3a9ab2e4393fd0b76d6e2cc7e65cf30c5645508f2592e0b5a24f5bf82df6088ad855866997e0d8f067d830300f1213448cde161d153812504fa10cca80c5128c4b22cec318d5639ad4593770cbb5a4d91883b2112633d017bc670010d5d4e183ddd061925257079c5b724b50a40827c8078dd47e999565b157cf576151820334804030d667b015099564751a1d4917f9441c0981e1076ed303a0fd2c42f2513b081a4674461593f80489631c1180cd0020d51dc7275f857606304241cc6e6e4af078546280026cbf6dd886d4a62a1a81ed2b2a9807384e6a8384296d1f4f258c8e4b5a16f9f52b1855f4ef6080e4ccdd740113e4c91404a3acd46b1362e8d80e92540066430e0771915bc5a2d0071fdd3661b03d1500c83f59414555192414325d064bcfc0b93a68c454f888700cc831c67de0508c6d2b853000be61ca569d2a5fc4d0dd6c3c48d681f4610ee034dc040c8124d34d4d74906537d9016406749af53c3e04d18509053ed391108732dc58106c148bd291291316b231f33b4db31cd23586463c056b83d45d044e0867106b2f1285a9f2368d118c040f1032146a49df134003408697c0021a00100000 >>> (10 * (mask % 541))) % 1024

def Clause.resolve (a b : Clause) : Clause :=
  let forward := a.pos &&& b.neg
  if forward = 0 then b.cut a (pivotIndex (b.pos &&& a.neg))
  else a.cut b (pivotIndex forward)

theorem Clause.holds_resolve {a b : Clause} {v} (ha : a.Holds v) (hb : b.Holds v) :
    (a.resolve b).Holds v := by
  by_cases zero : a.pos &&& b.neg = 0
  · simpa only [resolve, zero, if_true] using holds_cut (pivotIndex (b.pos &&& a.neg)) hb ha
  · simpa only [resolve, zero, if_false] using holds_cut (pivotIndex (a.pos &&& b.neg)) ha hb

def taut : Clause := ⟨1, 1⟩

theorem holds_taut (v : Nat → Bool) : taut.Holds v := by
  refine ⟨0, ?_⟩
  cases v 0 <;> decide


def Valid (v : Nat → Bool) (db : Array Clause) := ∀ c ∈ db, c.Holds v


structure Step where
  first : Nat
  rest : List Nat
  weaken : Clause


def empty : Clause := ⟨0, 0⟩

theorem no_empty {v} : ¬ empty.Holds v := by
  simp [empty, Clause.Holds]


end Fleet107

namespace Fleet107

/-- The table stores a 16-bit clause identifier at each position. -/
def dictAt (d : Array Nat) (k : Nat) : Nat :=
  (d[0]?.getD 0 >>> (16 * k)) % 65536

/-- All four tags end in a bounded clause index and consume at least nine bits. -/
def parentWord (d : Array Nat) (x : Nat) : Nat × Nat :=
  if x % 2 = 0 then (dictAt d (320 + (x >>> 1) % 2048), x >>> 12)
  else if x % 4 = 1 then ((x >>> 2) % 32768, x >>> 17)
  else if x % 8 = 3 then (dictAt d ((x >>> 3) % 64), x >>> 9)
  else (dictAt d (64 + (x >>> 3) % 256), x >>> 11)

def numParents (d : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x =>
    if x ≤ 1 then [] else
      let (i, rest) := parentWord d x
      i :: numParents d k rest

def numWeak : Nat → Nat → Clause → Clause × Nat
  | 0, x, c => (c, x)
  | k+1, x, c =>
    let t := x % 2048
    let bit := (1 : Nat) <<< (t / 2)
    let c' : Clause := if t % 2 = 0 then ⟨c.pos ||| bit, c.neg⟩ else ⟨c.pos, c.neg ||| bit⟩
    numWeak k (x >>> 11) c'

def numStep (d : Array Nat) (x : Nat) : Step :=
  let (weak, rest) := numWeak (x % 16) (x >>> 4) empty
  let p := numParents d 256 rest
  ⟨p.headD 0, p.tail, weak⟩


end Fleet107
namespace Fleet107

inductive ClauseTree where
  | leaf (value : Clause)
  | fork (half : Nat) (left right : ClauseTree)

def treeRead : ClauseTree → Nat → Clause
  | .leaf c, _ => c
  | .fork half left right, i =>
    if i < half then treeRead left i else treeRead right (i - half)

def treeWrite : ClauseTree → Nat → Clause → ClauseTree
  | .leaf _, _, c => .leaf c
  | .fork half left right, i, c =>
    if i < half then .fork half (treeWrite left i c) right
    else .fork half left (treeWrite right (i - half) c)

def treeBuild : Nat → List Clause → ClauseTree × List Clause
  | 0, [] => (.leaf taut, [])
  | 0, c :: cs => (.leaf c, cs)
  | n + 1, cs =>
    let left := treeBuild n cs
    let right := treeBuild n left.2
    (.fork ((1 : Nat) <<< n) left.1 right.1, right.2)

def TreeValid (v : Nat → Bool) : ClauseTree → Prop
  | .leaf c => c.Holds v
  | .fork _ left right => TreeValid v left ∧ TreeValid v right

def ClausesHold (v : Nat → Bool) (cs : List Clause) : Prop :=
  ∀ c ∈ cs, c.Holds v

theorem treeBuild_valid {v : Nat → Bool} (n : Nat) (cs : List Clause) (hc : ClausesHold v cs) :
    TreeValid v (treeBuild n cs).1 ∧ ClausesHold v (treeBuild n cs).2 := by
  induction n generalizing cs with
  | zero =>
    cases cs with
    | nil => exact ⟨holds_taut v, hc⟩
    | cons c cs =>
      exact ⟨hc c (List.Mem.head _), fun x hx => hc x (List.Mem.tail _ (show x ∈ cs from hx))⟩
  | succ n ih =>
    have hl := ih cs hc
    have hr := ih (treeBuild n cs).2 hl.2
    exact ⟨⟨hl.1, hr.1⟩, hr.2⟩

theorem treeRead_holds {v : Nat → Bool} (t : ClauseTree) (ht : TreeValid v t) (i : Nat) :
    (treeRead t i).Holds v := by
  induction t generalizing i with
  | leaf c => exact ht
  | fork half l r il ir =>
    by_cases h : i < half
    · simpa [treeRead, h] using il ht.1 i
    · simpa [treeRead, h] using ir ht.2 (i - half)

theorem treeWrite_valid {v : Nat → Bool} (t : ClauseTree) (ht : TreeValid v t)
    (i : Nat) (c : Clause) (hc : c.Holds v) : TreeValid v (treeWrite t i c) := by
  induction t generalizing i with
  | leaf _ => exact hc
  | fork half l r il ir =>
    by_cases h : i < half
    · simpa [treeWrite, h, TreeValid] using And.intro (il ht.1 i) ht.2
    · simpa [treeWrite, h, TreeValid] using And.intro ht.1 (ir ht.2 (i - half))

def treeParents (t : ClauseTree) : Clause → List Nat → Clause
  | c, [] => c
  | c, i :: is => treeParents t (c.resolve (treeRead t i)) is

theorem treeParents_holds {v : Nat → Bool} (t : ClauseTree) (ht : TreeValid v t)
    (ids : List Nat) (c : Clause) (hc : c.Holds v) : (treeParents t c ids).Holds v := by
  induction ids generalizing c with
  | nil => exact hc
  | cons i is ih => exact ih _ (Clause.holds_resolve hc (treeRead_holds t ht i))

def treeNext (t : ClauseTree) (out : Nat) (s : Step) : ClauseTree :=
  treeWrite t out ((treeParents t (treeRead t s.first) s.rest).both s.weaken)

theorem treeNext_valid {v : Nat → Bool} (t : ClauseTree) (ht : TreeValid v t)
    (out : Nat) (s : Step) : TreeValid v (treeNext t out s) :=
  treeWrite_valid t ht out _ (Clause.holds_both_left _ (treeParents_holds t ht s.rest _
    (treeRead_holds t ht s.first)))

def treeBlock (dict : Array Nat) : List Nat → ClauseTree × Nat → ClauseTree × Nat
  | [], state => state
  | word :: words, state =>
    treeBlock dict words (treeNext state.1 state.2 (numStep dict word), state.2 + 1)

theorem treeBlock_valid {v : Nat → Bool} (dict : Array Nat) (words : List Nat)
    (state : ClauseTree × Nat) (ht : TreeValid v state.1) :
    TreeValid v (treeBlock dict words state).1 := by
  induction words generalizing state with
  | nil => exact ht
  | cons word words ih =>
    exact ih _ (treeNext_valid state.1 ht state.2 (numStep dict word))

def treeBlocks (dict : Array Nat) : List (List Nat) → ClauseTree × Nat → ClauseTree × Nat
  | [], state => state
  | block :: blocks, state => treeBlocks dict blocks (treeBlock dict block state)

theorem treeBlocks_valid {v : Nat → Bool} (dict : Array Nat) (blocks : List (List Nat))
    (state : ClauseTree × Nat) (ht : TreeValid v state.1) :
    TreeValid v (treeBlocks dict blocks state).1 := by
  induction blocks generalizing state with
  | nil => exact ht
  | cons block blocks ih => exact ih _ (treeBlock_valid dict block state ht)

def treeResult (dict : Array Nat) (blocks : List (List Nat)) (db : Array Clause) (id : Nat) :
    Clause :=
  let initial := (treeBuild 15 db.toList).1
  treeRead (treeBlocks dict blocks (initial, db.size)).1 id

theorem unsat_of_tree {v : Nat → Bool} (dict : Array Nat) (blocks : List (List Nat))
    (db : Array Clause) (id : Nat) (h : treeResult dict blocks db id = empty) : ¬ Valid v db := by
  intro hd
  have hcs : ClausesHold v db.toList := by
    intro c hc
    exact hd c (Array.mem_def.mpr hc)
  have hinit := (treeBuild_valid 15 db.toList hcs).1
  have hdone := treeBlocks_valid dict blocks ((treeBuild 15 db.toList).1, db.size) hinit
  have hold : (treeResult dict blocks db id).Holds v := treeRead_holds _ hdone id
  rw [h] at hold
  exact no_empty hold

end Fleet107

namespace Fleet107.TreeSmoke

def initialTree : ClauseTree :=
  (treeBuild 2 [taut, ⟨2, 0⟩, ⟨0, 2⟩]).1

example : treeRead initialTree 0 = taut := by decide +kernel
example : treeRead initialTree 1 = ⟨2, 0⟩ := by decide +kernel
example : treeRead initialTree 2 = ⟨0, 2⟩ := by decide +kernel
example : treeRead initialTree 3 = taut := by decide +kernel

def updatedTree := treeNext initialTree 3 ⟨1, [2], empty⟩

example : treeRead updatedTree 3 = empty := by decide +kernel
example : treeRead updatedTree 1 = treeRead initialTree 1 := by decide +kernel
example : treeRead updatedTree 2 = treeRead initialTree 2 := by decide +kernel

#print axioms Fleet107.unsat_of_tree
end Fleet107.TreeSmoke
