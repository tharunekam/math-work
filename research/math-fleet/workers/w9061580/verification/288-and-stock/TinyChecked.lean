import Mathlib.Tactic.Sat.FromLRAT

namespace Fleet107

structure Clause where
  pos : Nat
  neg : Nat
  deriving Inhabited, DecidableEq, Repr

def Clause.Holds (c : Clause) (v : Nat → Bool) : Prop :=
  ∃ i, (c.pos.testBit i = true ∧ v i = true) ∨
       (c.neg.testBit i = true ∧ v i = false)

def Clause.both (a b : Clause) : Clause := ⟨a.pos ||| b.pos, a.neg ||| b.neg⟩

def Clause.cut (a b : Clause) (p : Nat) : Clause :=
  ⟨(a.pos ^^^ (2 ^ p)) ||| b.pos, a.neg ||| (b.neg ^^^ (2 ^ p))⟩

def pivotIndex (mask : Nat) : Nat :=
  (0x10e43d76440e25de10445de38c195e1938454a4497177de83905c069ca5e4b66502a8480952ca044c815c9e4781d57a5fb3959a1755a06db272d605e8f62ddd9655520ae0984c340292153041284c445167209ed5cc1679427785577591e7a91b7f0763989266dff1794556c71070996cc7973108585bc5ed313dce92e0fe768b26583054c950b13c82821851a50d59e02c47488575354010a022888a3158d455c25a06120cce7b8005d20e05d48799c80a09e789f95615e75e0747cc27ac25470747f46f1ddba39cb024c1f670558018b17c005189c570c01c9b807589269b66d0a71e8a9735a94247c5892c6f4ab5f1814c9cf3e04f3a9ab2e4393fd0b76d6e2cc7e65cf30c5645508f2592e0b5a24f5bf82df6088ad855866997e0d8f067d830300f1213448cde161d153812504fa10cca80c5128c4b22cec318d5639ad4593770cbb5a4d91883b2112633d017bc670010d5d4e183ddd061925257079c5b724b50a40827c8078dd47e999565b157cf576151820334804030d667b015099564751a1d4917f9441c0981e1076ed303a0fd2c42f2513b081a4674461593f80489631c1180cd0020d51dc7275f857606304241cc6e6e4af078546280026cbf6dd886d4a62a1a81ed2b2a9807384e6a8384296d1f4f258c8e4b5a16f9f52b1855f4ef6080e4ccdd740113e4c91404a3acd46b1362e8d80e92540066430e0771915bc5a2d0071fdd3661b03d1500c83f59414555192414325d064bcfc0b93a68c454f888700cc831c67de0508c6d2b853000be61ca569d2a5fc4d0dd6c3c48d681f4610ee034dc040c8124d34d4d74906537d9016406749af53c3e04d18509053ed391108732dc58106c148bd291291316b231f33b4db31cd23586463c056b83d45d044e0867106b2f1285a9f2368d118c040f1032146a49df134003408697c0021a00100000 >>> (10 * (mask % 541))) % 1024

def Clause.resolve (a b : Clause) : Clause :=
  let forward := a.pos &&& b.neg
  if forward = 0 then b.cut a (pivotIndex (b.pos &&& a.neg))
  else a.cut b (pivotIndex forward)

def taut : Clause := ⟨1, 1⟩

theorem holds_taut (v : Nat → Bool) : taut.Holds v := by
  refine ⟨0, ?_⟩
  cases v 0 <;> decide

def readClause (db : Array Clause) (id : Nat) := db[id]?.getD taut

def Valid (v : Nat → Bool) (db : Array Clause) := ∀ c ∈ db, c.Holds v

def withParents (db : Array Clause) : Clause → List Nat → Clause
  | a, [] => a
  | a, i :: is => withParents db (a.resolve (readClause db i)) is

structure Step where
  first : Nat
  rest : List Nat
  weaken : Clause

def empty : Clause := ⟨0, 0⟩

theorem no_empty {v} : ¬ empty.Holds v := by
  simp [empty, Clause.Holds]

end Fleet107

namespace Fleet107
def base : Array Clause := #[taut, ⟨2,0⟩, ⟨0,2⟩]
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

def keepRows : Nat → List Clause → List Clause
  | _, [] => []
  | bits, c :: cs =>
    if bits % 2 = 1 then c :: keepRows (bits >>> 1) cs
    else keepRows (bits >>> 1) cs

theorem mem_keepRows {c : Clause} (m : Nat) (rows : List Clause)
    (h : c ∈ keepRows m rows) : c ∈ rows := by
  induction rows generalizing m with
  | nil => simp [keepRows] at h
  | cons head tail ih =>
    unfold keepRows at h
    split at h
    · rcases List.mem_cons.mp h with eq | hm
      · exact List.mem_cons.mpr (Or.inl eq)
      · exact List.mem_cons.mpr (Or.inr (ih _ hm))
    · exact List.mem_cons.mpr (Or.inr (ih _ h))

def rowLits (n : Nat) (c : Clause) : List Int :=
  (List.range n).foldr (fun j xs =>
    let key := j + 1
    let negs := if c.neg.testBit key then -(Int.ofNat key) :: xs else xs
    if c.pos.testBit key then Int.ofNat key :: negs else negs) []

def lratLine (xs : List Int) : String :=
  String.intercalate (String.singleton ' ') (xs.map toString)

def cnfInput (n : Nat) (rows : List Clause) : String :=
  let header := String.ofList ['p', ' ', 'c', 'n', 'f', ' '] ++ toString n ++
    String.singleton ' ' ++ toString rows.length
  String.intercalate (String.singleton '\n')
    (header :: rows.map (fun c => lratLine (rowLits n c ++ [0])))

def lratInput (n : Nat) (d : Array Nat) (blocks : List (List Nat))
    (rows : List Clause) : String := Id.run do
  let mut db := (taut :: rows).toArray
  let mut lines : Array String := #[]
  for block in blocks do
    for x in block do
      let s := numStep d x
      let newRow := (withParents db (readClause db s.first) s.rest).both s.weaken
      let hints := (s.first :: s.rest).reverse.map Int.ofNat
      lines := lines.push (lratLine (Int.ofNat db.size :: rowLits n newRow ++ 0 :: hints ++ [0]))
      db := db.push newRow
  return String.intercalate (String.singleton '\n') lines.toList

def asBits : List Sat.Literal → Clause
  | [] => empty
  | .pos n :: ls => let t := asBits ls; ⟨t.pos ||| 2^(n+1), t.neg⟩
  | .neg n :: ls => let t := asBits ls; ⟨t.pos, t.neg ||| 2^(n+1)⟩

def asVal (v : Nat → Bool) : Sat.Valuation := fun n => v (n+1) = true

theorem sat_of_bits (v : Nat → Bool) :
    ∀ (cs : List Sat.Literal), (asBits cs).Holds v → (asVal v).satisfies cs
  | [], h => (no_empty h).elim
  | l :: ls, h => by
    intro falseLit
    apply sat_of_bits v ls
    obtain ⟨j, hj⟩ := h
    cases l with
    | pos n =>
      rcases hj with ⟨p, t⟩ | ⟨p, t⟩
      · by_cases eq : j = n + 1
        · subst j
          exact False.elim (falseLit t)
        · exact ⟨j, Or.inl ⟨by simpa [asBits, Nat.testBit_or, Nat.testBit_two_pow, Ne.symm eq] using p, t⟩⟩
      · exact ⟨j, Or.inr ⟨p, t⟩⟩
    | neg n =>
      rcases hj with ⟨p, t⟩ | ⟨p, t⟩
      · exact ⟨j, Or.inl ⟨p, t⟩⟩
      · by_cases eq : j = n + 1
        · subst j
          have hit : v (n+1) = true := falseLit
          simp [t] at hit
        · exact ⟨j, Or.inr ⟨by simpa [asBits, Nat.testBit_or, Nat.testBit_two_pow, Ne.symm eq] using p, t⟩⟩

theorem refute_of_lrat (f : Sat.Fmla) (pf : f.proof []) (m : Nat) (db : Array Clause)
    (agree : f.map asBits = keepRows m db.toList) (v : Nat → Bool) (h : Valid v db) : False := by
  apply pf (asVal v)
  constructor
  intro c hc
  apply sat_of_bits
  have hm : asBits c ∈ f.map asBits := List.mem_map.mpr ⟨c, hc, rfl⟩
  rw [agree] at hm
  exact h _ (by simpa using mem_keepRows m db.toList hm)

end Fleet107

namespace Fleet107

def parentDictionary : Array Nat := #[
0x20001]

def stepBlock0 : List Nat := [
0x4060b0]

def proofBlocks : List (List Nat) := [
stepBlock0]

end Fleet107

namespace Fleet107

def initialSelection : Nat := 0x6
def initialCore := keepRows initialSelection base.toList

end Fleet107

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lrat_proof fleet107Lrat (Fleet107.cnfInput 1 Fleet107.initialCore)
  (Fleet107.lratInput 1 Fleet107.parentDictionary Fleet107.proofBlocks Fleet107.initialCore)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem fleet107_lrat_links :
    fleet107Lrat.ctx_159.map Fleet107.asBits = Fleet107.initialCore := by decide +kernel

private theorem fleet107_lrat_invalid (v : Nat → Bool) : ¬ Fleet107.Valid v Fleet107.base :=
  Fleet107.refute_of_lrat _ fleet107Lrat.proof_160 _ _ fleet107_lrat_links v

#print axioms fleet107_lrat_invalid
