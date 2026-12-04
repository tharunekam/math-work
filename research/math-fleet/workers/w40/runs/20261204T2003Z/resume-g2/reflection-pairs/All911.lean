import Certificate

namespace W40Ordinal

/-- All calls have n ≤ 15 and k ≤ 5. -/
def chooseSmall (n : Nat) : Nat → Nat
  | 0 => 1
  | 1 => n
  | 2 => n * (n-1) / 2
  | 3 => n * (n-1) * (n-2) / 6
  | 4 => n * (n-1) * (n-2) * (n-3) / 24
  | 5 => n * (n-1) * (n-2) * (n-3) * (n-4) / 120
  | _ => 0

/-- Unrank a lexicographically ordered k-subset of a consecutive interval.
The first point occupies the least significant nibble. Each recursive call
discards the first point of the interval, so there are at most 16 calls. -/
def combination : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _+1, _, 0, _ => 0
  | n+1, p, k+1, i =>
    let withPoint := chooseSmall n k
    if i < withPoint then
      p + (combination n (p+1) k i <<< 4)
    else combination n (p+1) (k+1) (i-withPoint)

/-- For g interior points, a pair contributes 2+2*C(g,2)+g+C(g,3) rows.
The two tables hold cumulative counts by gap, then by left endpoint. -/
def byGap : Nat :=
  0x96a0738056f040102e10203015c00e2008c0052002d0017000b000500020000
def byLeft : Nat :=
  0x2268226622612256223f221221c0213420521ef61cf31a12161110a2096a0000

def boundary (table i : Nat) : Nat := (table >>> (16*i)) % 65536

def segment (table r : Nat) : Nat → Nat → Nat
  | 0, i => i
  | f+1, i =>
    if r < boundary table (i+1) then i else segment table r f (i+1)

def pairRule (r : Nat) : Nat :=
  let a := segment byLeft r 14 0
  let withinLeft := r - boundary byLeft a
  let gap := segment byGap withinLeft 14 0
  let j := withinLeft - boundary byGap gap
  let b := a + gap + 1
  let pack (tag k interior : Nat) :=
    tag + (a <<< 4) + (interior <<< 8) + (b <<< (4*(k+2)))
  if j < 2 then pack (7+j) 0 0 else
    let t := j-2
    let twoCount := 2 * chooseSmall gap 2
    if t < twoCount then
      pack (4+t%2) 2 (combination gap (a+1) 2 (t/2))
    else if t-twoCount < gap then
      pack 3 1 (a+1+(t-twoCount))
    else pack 6 3 (combination gap (a+1) 3 (t-twoCount-gap))

def unit (a b c : Nat) (positive : Bool) : Nat :=
  9 + (a <<< 4) + (b <<< 8) + (c <<< 12) + (positive.toNat <<< 28)

/-- Row index is zero based. The two booleans are the canonical case split. -/
def ruleAt (first second : Bool) (i : Nat) : Nat :=
  if i < 14560 then
    (combination 16 0 4 (i/8) <<< 4) + (((i%8)/2 + 4*(i%2)) <<< 28)
  else if i < 18928 then 1 + (combination 16 0 5 (i-14560) <<< 4)
  else if i < 26936 then 2 + (combination 16 0 6 (i-18928) <<< 4)
  else if i < 35744 then pairRule (i-26936)
  else match i-35744 with
    | 0 => unit 6 7 8 false
    | 1 => unit 7 8 9 false
    | 2 => unit 5 6 7 true
    | 3 => unit 8 9 10 true
    | 4 => unit 12 13 14 first
    | 5 => if first then unit 10 11 12 second else unit 6 9 11 second
    | _ => 0

end W40Ordinal

namespace W40PairCheck
open W40Reflection W40Coloring W40Rules W40Atoms

def nibble (record i : Nat) := (record >>> (4*i)) % 16
def pt (record i : Nat) : W40Coloring.Point :=
  ⟨(record >>> (4*i)) % 16, Nat.mod_lt _ (by decide)⟩

/-- Nibble 0 selects the rule constructor; nibbles 1–6 are its ordered point
arguments. Nibble 7 encodes the packet slot (low two bits), packet polarity
(bit 2), or the unit polarity (bit 0). -/
def fromRecord (record : Nat) : Option Rule :=
  let a := pt record 1
  let b := pt record 2
  let c := pt record 3
  let d := pt record 4
  let e := pt record 5
  let f := pt record 6
  let flag := nibble record 7
  match nibble record 0 with
  | 0 => some (.packet a b c d ⟨flag % 4, Nat.mod_lt _ (by decide)⟩ (flag.testBit 2))
  | 1 => some (.noTrue5 a b c d e)
  | 2 => some (.noFalse6 a b c d e f)
  | 3 => some (.end3True a b c)
  | 4 => some (.end4True a b c d)
  | 5 => some (.end4False a b c d)
  | 6 => some (.end5False a b c d e)
  | 7 => some (.joined44 a b)
  | 8 => some (.joined35 a b)
  | 9 => some (.unit a b c (flag.testBit 0))
  | _ => none

abbrev Lit := Atom × Bool

def row (i : Nat) : Option (List Lit) := do
  let r ← fromRecord (W40Ordinal.ruleAt true true i)
  if r.Valid fixedUnits then some r.clause else none

def remaining (known c : List Lit) :=
  c.filter (fun p => !(known.any fun k => decide (k = (p.1,!p.2))))

def replay (known : List Lit) : List Nat → Bool
  | [] => false
  | i::is =>
    match row i with
    | none => false
    | some c =>
      match remaining known c with
      | [] => true
      | [p] => replay (p::known) is
      | _ => false

def statement (p : Label) : Lit := (.inl p.1, p.2)
def turned (p : Label) : Lit := (.inl (turn p.1), p.2)

def checked (p q : Cube) (steps : List Nat) : Bool :=
  replay (p.map statement ++ q.map turned) steps

private def Consistent (v : Atom → Bool) (known : List Lit) : Prop :=
  ∀ l ∈ known, v l.1 = l.2

private theorem survivor {v : Atom → Bool} {a c : List Lit} (ha : Consistent v a)
    (hc : ∃ l ∈ c, v l.1 = l.2) : ∃ l ∈ remaining a c, v l.1 = l.2 := by
  obtain ⟨⟨x,b⟩, hg, hv⟩ := hc
  refine ⟨(x,b),List.mem_filter.mpr ⟨hg, ?_⟩,hv⟩
  simp only [Bool.not_eq_true', Bool.eq_false_iff]
  intro he
  obtain ⟨k,hk,hval⟩ := List.any_eq_true.mp he
  have kr : k = (x,!b) := of_decide_eq_true hval
  subst k
  have hx := ha _ hk
  change v x = !b at hx
  rw [hv] at hx
  cases b <;> contradiction

private theorem replay_sound {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h)
    (hu : UnitsHold h fixedUnits) (steps : List Nat) (known : List Lit)
    (hs : Consistent (atomValue h) known) (ok : replay known steps = true) : False := by
  induction steps generalizing known with
  | nil => simp [replay] at ok
  | cons i is ih =>
    cases he : row i with
    | none => simp [replay,he] at ok
    | some c =>
      have modeled : ∃ l ∈ c, atomValue h l.1 = l.2 := by
        unfold row at he
        cases hr : fromRecord (W40Ordinal.ruleAt true true i) with
        | none => simp [hr] at he
        | some r =>
          by_cases hv : r.Valid fixedUnits
          · simp [hr,hv] at he
            subst c
            obtain ⟨l,hl,hv⟩ := List.any_eq_true.mp (W40Rules.clause_sound hp hn hu hv)
            exact ⟨l,hl,eq_of_beq hv⟩
          · simp [hr,hv] at he
      obtain ⟨l,hm,hv⟩ := survivor hs modeled
      cases hc : remaining known c with
      | nil => rw [hc] at hm; cases hm
      | cons p ps =>
        cases ps with
        | nil =>
          rw [hc,List.mem_singleton] at hm
          subst l
          apply ih (p::known)
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | prev
            · exact hv
            · exact hs x prev
          · simpa [replay,he,hc] using ok
        | cons t ts => simp [replay,he,hc] at ok

theorem outcome {p q : Cube} {steps : List Nat} (ok : checked p q steps = true)
    (h : Coloring) (hp : Packet h) (hu : UnitsHold h fixedUnits)
    (hx : Holds h p) (hy : Holds (mirror h) q) : Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply replay_sound hp hn hu steps _ _ ok
  intro l hl
  rcases List.mem_append.mp hl with l | l
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp l
    exact hx e he
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp l
    exact hy e he

end W40PairCheck
namespace W40PairMask
open W40Atoms W40PairCheck W40Reflection W40Coloring W40Rules

def encode : Atom → Nat
  | .inl (a, b, c) => a.val * 256 + b.val * 16 + c.val
  | .inr (k, a, b) => 4096 + k.val * 256 + a.val * 16 + b.val

theorem encode_injective : ∀ ⦃a b : Atom⦄, encode a = encode b → a = b := by
  intro first second heq
  rcases first with ⟨a, b, c⟩ | ⟨k, a, b⟩
  · rcases second with ⟨x, y, z⟩ | ⟨j, x, y⟩
    · dsimp [encode] at heq
      apply congrArg Sum.inl
      apply Prod.ext
      · apply Fin.ext
        change a.val = x.val
        omega
      · apply Prod.ext
        · apply Fin.ext
          change b.val = y.val
          omega
        · apply Fin.ext
          change c.val = z.val
          omega
    · dsimp [encode] at heq
      omega
  · rcases second with ⟨x, y, z⟩ | ⟨j, x, y⟩
    · dsimp [encode] at heq
      omega
    · dsimp [encode] at heq
      apply congrArg Sum.inr
      apply Prod.ext
      · apply Fin.ext
        change k.val = j.val
        omega
      · apply Prod.ext
        · apply Fin.ext
          change a.val = x.val
          omega
        · apply Fin.ext
          change b.val = y.val
          omega

def code (l : Lit) := 2 * encode l.1 + l.2.toNat

theorem code_inj {a b : Lit} (he : code a = code b) : a = b := by
  obtain ⟨a,s⟩ := a
  obtain ⟨b,t⟩ := b
  have values : encode a = encode b := by
    cases s <;> cases t <;> dsimp [code,Bool.toNat] at he <;> omega
  have eqab := encode_injective values
  subst b
  have signs : s = t := by
    cases s <;> cases t <;> dsimp [code,Bool.toNat] at he <;> first | rfl | omega
  subst t
  rfl

private theorem code_eq (a b : Lit) : decide (code a = code b) = decide (a=b) := by
  by_cases he : a=b
  · subst b; simp
  · have hn : code a ≠ code b := fun h => he (code_inj h)
    simp [he,hn]

def mark (m : Nat) (x : Lit) := (2 ^ code x) ||| m

def mask : List Lit → Nat
  | [] => 0
  | x::xs => mark (mask xs) x

theorem mask_spec (xs : List Lit) (p : Lit) :
    (mask xs).testBit (code p) = (xs.any fun k => decide (k=p)) := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih => simp only [mask,mark,Nat.testBit_or,Nat.testBit_two_pow,code_eq,ih,List.any_cons]

def rest (m : Nat) (c : List Lit) := c.filter fun p => !(m.testBit (code (p.1,!p.2)))

theorem rest_eq (xs c : List Lit) : rest (mask xs) c = remaining xs c := by
  simp only [rest,remaining,mask_spec]

def run (m : Nat) : List Nat → Bool
  | [] => false
  | i::is =>
    match row i with
    | none => false
    | some c =>
      match rest m c with
      | [] => true
      | [p] => run (mark m p) is
      | _ => false

theorem run_eq (is : List Nat) (xs : List Lit) : run (mask xs) is = replay xs is := by
  induction is generalizing xs with
  | nil => rfl
  | cons i is ih =>
    cases e : row i with
    | none => simp [run,replay,e]
    | some c =>
      simp only [run,replay,e,rest_eq]
      cases f : remaining xs c with
      | nil => rfl
      | cons p ps =>
        cases ps with
        | nil => exact ih (p::xs)
        | cons _ _ => rfl

def checked (p q : Cube) (is : List Nat) :=
  run (mask (p.map statement ++ q.map turned)) is

theorem outcome {p q : Cube} {is : List Nat} (ok : checked p q is = true)
    (h : Coloring) (hp : Packet h) (hu : UnitsHold h fixedUnits)
    (hx : Holds h p) (hy : Holds (mirror h) q) : Outcome h :=
  W40PairCheck.outcome (by simpa only [checked,run_eq,W40PairCheck.checked] using ok) h hp hu hx hy

end W40PairMask

namespace W40PairData
open W40Reflection W40Coloring W40Rules
def leafWords : Array Nat := #[0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1cded5e0049138,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1cde34df7bf138,0x1,0x1,0x1cde34db7bd359,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x39bdabc00977bd138,0x1,0x1,0x1,0x39bdabc80915e1138,0x39bdabc00977be469,0x39bdabc00977be468,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x39bc69bef7804b39a,0x1,0x1,0x39bc69bef78049359,0x1,0x1,0x737b579012ef7af7b136,0x1,0x1,0x737b579012ef7de2a027,0x1,0x737b579012ef7de2868f,0x737b579012ef7de2868e,0x1,0x1,0x1,0x1,0x737b578012ef7a27224d,0x1,0x1,0x737b5790122bc77bd57e,0x1,0x1,0x737b5790122bc77be247,0x737b5790122bc77be246,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x7378d36def809048c46a,0x1,0x1,0x7378d36def809626c469,0x7378d36def809626c468,0x1,0x7378d36def4d6004b79a,0x1,0x1,0x7378d36def4d6004848d,0x1,0x1,0x1,0x1,0x1,0xe6f6af2025def5ef08d0247,0xe6f6af2025def5ef08d0246,0xe6f6af2025defbc5404d159,0x1,0xe6f6af2025def5ef08d2d17,0x1,0x1,0x1,0xe6f6af002489ccd5f7be247,0xe6f6af002489ccd5f7be246,0x1,0x1,0x1,0xe6f6af002489ccd5af36f14,0xe6f6af002489ccd5af34f15,0xe6f6af002489ccd5af34f14,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0xe6f1a6dbdf012091ef34d57,0x1,0x1,0xe6f1a6dbdf012091ef37136,0xe6f1a6fbdf89cde69e29357,0xe6f1a6fbdf89cde69e29356,0xe6f1a6fbdf89cde69e2b157,0x1,0xe6f1a6dbdf012c4de6f2d57,0x1,0x1,0x1,0x1,0xe6f1a6dbdf01209188d6f34,0xe6f1a6fbde012ce6c8d37bd,0xe6f1a6fbde012ce6c8d37bc,0xe6f1a6dbde9ac0096f3737b,0x1,0xe6f1a6fbde012ce6c8d0247,0xe6f1a6fbde012ce6c8d0246,0xe6f1a6fbde0124d61a70ad3,0xe6f1a6fbde0124d61a70ad2,0x1,0xe6f1a6dbde9ac0090919136,0x1cded5e404bbdebdec4dde2b379,0x1,0x1,0xe6f1a6fbde0124d61a72f14,0x1cded5e404bbdebdec4dde28469,0x1cded5e404bbdebdec4dde28468,0x1cded5e404bbdf78a809a2b0269,0x1cded5e404bbdf78a809a2b0268,0x1,0x1cded5e00491399abef79e2d178,0x1,0x1,0x1cded5e404bbdebde11a5a2caf1,0x1cded5e404bbdebde11a5a2caf0,0x1,0x1,0x1,0x1,0x1,0x1cded5e00491399ab5e6de2a246,0x1,0x1cded5e4048af1def55fef7b136,0x1cded5e4048af1def55fef78f15,0x1,0x1,0x1cded5e4048af089cab48494f14,0x1cded5e4048af089cab484968ad,0x1,0x1cded5e4048af089cab4ef7b37b,0x1,0x1,0x1,0x1,0x1,0x1cded5e4048af089cab4ef79bdf,0x1,0x1cde34df7bf139bcddef404a68b,0x1cde34df7bf139bcddef404a68a,0x1cde34db7be024123de6e26e46d,0x1,0x1cde34db7be024123de69aacd35,0x1,0x1,0x1cde34df7bf139bcddef4048248,0x1cde34df7bf139bcd3c562ad159,0x1,0x1,0x1cde34db7be02589bcde5aac468,0x1,0x1,0x1cde34db7be02589bcde15e1357,0x1cde34db7be02589bcde15e1356,0x1cde34db7be02412311ade6a6d3,0x1cde34db7be02412311ade6a6d2,0x1cde34db7bd358012de6e6f4f15,0x1cde34db7bd358012de6e6f4f14,0x1,0x1cde34db7bd358012123226e8f0,0x1,0x39bdabc80977bd7bd89bbc566f0468,0x1cde34df7bc0249ac34e5e2a469,0x1cde34df7bc0249ac34e5e2a468,0x39bdabc0092273357def3c5a2f2d37,0x1,0x39bdabc0092273357def3c5da6a247,0x39bdabc0092273357def3c5da6a246,0x39bdabc0092273357def3c5da6935b,0x39bdabc0092273357def3c5da6935a,0x39bdabc00977bd1391264d5c8d3179,0x1,0x1,0x39bdabc00977bd1391264d5c8d068a,0x1,0x39bdabc00977bd1391264d588d2f14,0x39bdabc00977bd1391264d588d0f15,0x39bdabc00977bd1391264d588d0f14,0x39bdabc0092273356bcdbc5448e68b,0x39bdabc0092273356bcdbc5448e68a,0x39bdabc80915e3bdeabfdef1e28247,0x39bdabc80915e3bdeabfdef1e28246,0x39bdabc80915e11395690929e2bbdf,0x39bdabc80915e11395690929e2bbde,0x39bdabc80915e3bdeabfdef626eb15,0x39bdabc80915e3bdeabfdef626eb14,0x39bdabc80915e1139569092d159bdf,0x39bdabc80915e1139569092d159bde,0x1,0x39bc69bef7e27379bbde0091e2e246,0x39bdabc80915e1139569def66f4247,0x39bdabc80915e1139569def66f4246,0x39bc69bef7e27379bbde0091e2cf15,0x1,0x1,0x1,0x39bc69bef7e27379bbde0095e2c247,0x1,0x39bdabc80915e1139569def37bcf15,0x39bdabc80915e1139569def37bcf14,0x1,0x1,0x39bc69b6f7c048247bcd3559a688f1,0x39bc69b6f7c048247bcd3559a688f0,0x39bc69bef7e27379bbde809049359b,0x39bc69bef7e27379bbde809049359a,0x39bc69b6f7c04b1379bcb5588d337d,0x39bc69b6f7c04b1379bcb5588d337c,0x39bc69b6f7c04b1379bc2bc55e79df,0x39bc69b6f7c04b1379bc2bc55e79de,0x39bc69bef7e27379a78ac55a2b0247,0x39bc69bef7e27379a78ac55a2b0246,0x39bc69b6f7c04b1379bc2bc55e4469,0x39bc69b6f7c04b1379bc2bc55e4468,0x39bc69b6f7a6b002424644dd1e2d35,0x39bc69b6f7a6b002424644dd1e2d34,0x737b579012ef7af7b13778acde08d2d15,0x737b579012ef7af7b13778acde08d2d14,0x737b57801244e66afbde78b45e5a6c247,0x737b57801244e66afbde78b45e5a6c246,0x737b578012ef7a27224c9ab91a0d16247,0x1,0x737b578012ef7a27224c9ab91a62f135b,0x737b578012ef7a27224c9ab91a62f135a,0x737b578012ef7a27224c9ab11a5e2b157,0x737b578012ef7a27224c9ab11a5e2b156,0x1,0x7378d37defc4e6f377bc0123c5c48f156,0x7378d37defc4e6f377bc012bc5c8d2249,0x1,0x7378d37defc4e6f377bc0123c59e28d35,0x7378d37defc4e6f377bc0123c59e28d34,0x7378d37defc4e6f377bc012bc5c8d0247,0x7378d37defc4e6f377bc012bc5c8d0246,0x7378d37defc4e6f377bc012bc5848c6ad,0x1,0x1,0x7378d36def809048f79b89b91b15e0ad2,0x7378d36def809048f79b89b91b15e2269,0x1,0xe6f6af0025def44e44993572341a2c48c8cf,0xe6f6af0025def44e44993572341a2c48c8ce,0xe6f1a6fbdf89cde6ef7802478b891e2af17b,0xe6f1a6fbdf89cde6ef7802478b891e2af17a,0xe6f1a6fbdf89cde6ef7802578b91a44919df,0xe6f1a6fbdf89cde6ef7802578b91a44919de,0xe6f1a6dbdf012091ef371372362bc15a77bd,0xe6f1a6dbdf012091ef371372362bc15a77bc,0xe6f1a6fbdf89cde6ef7802578b0918d58027,0xe6f1a6fbdf89cde6ef7802578b0918d58026,0xe6f1a6dbdf012091ef371372362bc44d0249,0xe6f1a6dbdf012091ef371372362bc44d0248]

def fields (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, w => w % 2^width :: fields width n (w >>> width)

def unpack (width w : Nat) := fields width (w.log2 / width) w

def label (wire : Nat) : W40Reflection.Label :=
  let point (x : Nat) : W40Coloring.Point := ⟨x%16,Nat.mod_lt _ (by decide)⟩
  ((point (wire >>> 9), point (wire >>> 5), point (wire >>> 1)), wire.testBit 0)

def cube (node : Nat) : W40Reflection.Cube :=
  (unpack 13 ((leafWords[node]?).getD 1)).map label

def left (entry : Nat) := entry % 512
def right (entry : Nat) := (entry >>> 9) % 512
def reasons (entry : Nat) := unpack 16 (entry >>> 18)

def verified (entry : Nat) := W40PairMask.checked (cube (left entry)) (cube (right entry)) (reasons entry)


end W40PairData
namespace W40PairData
open W40PairData
def b0 : List Nat := [0x5928a2e862e801e0f,0x516754cf4daee2e8c1d694a9113a527c108a199c201d600b201992805257da1be2e862e81a581a541a58509562e88340f,0x5928a2e862e80460f,0x5928a2e862e804e0f,0x527a5a1be2e862e80620f,0x599c22e862e806e0f,0x527a5a1be2e862e80840f,0x527a5a1be2e862e80ae0f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h0 : b0.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b1 : List Nat := [0x52714e2f4e071a1bda1acdf38daee2e8e2e862e80b40f,0x527a5a1be2e862e80c00f,0x527bcc80f,0x61a7619fa1ab62e857608de0f,0x527bd100f,0x527bd120f,0x527a5a1be2e862e81140f,0x527a5a1be2e862e81180f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h1 : b1.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b2 : List Nat := [0x599c22e862e81220f,0x527a5a1be2e862e81240f,0x527bd2c0f,0x527a59fc62e852e0f,0x58d4a2e85360f,0x527bd3c0f,0x527bd3e0f,0x599c22e862e814e0f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h2 : b2.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b3 : List Nat := [0x59fece274dae62e8d560f,0x4fa0599c22e862e815c0f,0x527a5a1be2e862e81900f,0x527a59fc62e85920f,0x527a5a1be2e862e819a0f,0x4dfb0e1b1a1be2e862e80daee2e8d9e0f,0x61bc5263a0ec518be2b5e2afa2b1a1faa1e221f5d769a1be4a6d48a4926b97ae0ac5cafd0f929165e22ce22062294be120f620f5a0fbcd40926b20ed60e720eb21bd12714e2f4e0719bc4df38fa3180e928e10bea2e89260e2c4a2c3e2c6d1e060e220dde0e161bce1ae21ba57692100a0f5e1088f8dd26fce274dfb0daee2e8d78d11e34e1359bd60d8e0d860dba2e84f9048a41a00f,0x4dbe8e135a1ca2e862e81ac0f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h3 : b3.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b4 : List Nat := [0x4dbe8e135a1ca2e862e81b20f,0x4dbe8e1359fd22e85b60f,0x4dbe8e135a1ca2e862e81b80f,0x4dbe8e1359fd22e85ba0f,0x5a1e4e274dae62e8e2e81c60f,0x5a629a634fc05ef4da6798d490d35eec5ecddee0128b203de029a0405217ce134d410ab6543892171a1bd08a127de019600b2026d0aa1a6c1a62da6bd52c62e862e82040f,0x527be080f,0x527be0a0f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h4 : b4.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b5 : List Nat := [0x4dbe8e135a1ca2e862e82140f,0x4dbe8e135a1ca2e862e82160f,0x4dbe8e135a1ca2e862e82180f,0x4dbe8e135a1ca2e862e821a0f,0x5928a2e862e802e17,0x527c113a54a911679a581a541a58508a201d600b20199280509562e88ca70d410ab6d99c22e862e803417,0x5928a2e862e804617,0x4c950ccf0db6ce071a3d22e862e805217]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h5 : b5.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b6 : List Nat := [0x599c22e862e806e17,0x4c9522e84ccf0db662e807817,0x599c22e862e80a817,0x599c22e862e80aa17,0x4c950ccf0db6ce071a3d22e862e80c217,0x5a6c5a62da6bd52c50d4cca50c94a2e862e80c817,0x623ae22ee23e12756115610b2111956e90db4710d0d696d54dcad19fd5904d4b8dae4d408e9a88c95a591a541a574e60c0320f11932811b6970062cde2c962cc927422c8a2c422c7d276622a2220622956ffd0d3518dd6f84daee2e8d58811e2866810cde2162211a21550d32108a0f5e100956c513a55b84d4111508ca511b662e89cba9cb41cba1701438ea2e811e1d9fc8bc611cd9a3d22e84a5e51ba1cb29cae9cb2d1498fc17,0x4a6521a7619fa1ab62e8556e91498fe17]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h6 : b6.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b7 : List Nat := [0x623ae22ee23e12756115610b2111956e915708c850d696d54dcad19fd5904d4b8dae4d408e9a8923d57cc66610c0da591a541a574e60ca6d40320f13d32815b84d4111508ca50c949cba9cb41cba5720c38e8c96970062cde2c962cc927422c8a2c422c7d276622a2220622956ffd1bf918dd6f84daed58811e29a3d066810cde2162211a21551bf51e1da1c22e862e80bc60c2911c622e8ca6cd1ba156ad13c9cb29cae9cb2d14990017,0x61c3a1d810cfa108622695b15cea9ce11ce3d3280ca70ab6ca5f61d353415d411d299d49d1240e4287115a575a541a590e9a88c948b6592895904d4b8d40919fe109cdcacdae50d6a23e222ee23ae17c6153a16a556d22cde2c962cc927422c8a2c422c7d276622a22146211621210d36107cdaee2e8e2162211a2156225a2202220d0d3da1c12756229e2206229614a6129e13c156ccad60b0f10d32108a0f5e100956c513a62e88a5e108a22e8114615b84d4122e84ab6438e0fd750417,0x51e18e071a3d22e851a17,0x4c950ccf0db6ce071a3d22e862e812e17,0x4c950ccf0db6ce091a3da2e862e813217,0x6103e0f5e100d56e91498d41116e8ca50c94a2e862e817c17,0x4c950ccf0db6ce071a3d22e862e818217,0x4c950ccf0db6ce071a3d22e862e819a17]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h7 : b7.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b8 : List Nat := [0x4daecdf38e071a3d22e862e8db217,0x4c950ccf0db6ce071a3d22e862e81b817,0x4c950ccf0db6ce071a3d22e862e81ba17,0x50a2d66c4c950e50d928a2e815880ca70d4122e84ab6c8bb1f817,0x4ccf0db6ce071a3d22e84ccce2e8e0217,0x51e18e071a3d22e862a17,0x4daee2e8e2c17,0x4db6ce071a3d22e863817]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h8 : b8.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b9 : List Nat := [0x4ca50d3f22e851b662e8a3a17,0x54be917c9a4dd270a10820f5e101d9da0dac60cb208ae0a6d28122dbe2d8a2dd90b24daf528591a4d27fd1421a19127c108a0a5bdb409b069b24956a50f65a2ad164929d11701a290e36926f22e8d1640910c3900fe2a003dff5a00092801a581a541a58509562e88341a,0x5a4dd27097810ad508bb4f93066897a6d928526e17d322dbe2d8a2dd926f1ff01fe71ff4466e9fe31fdddfe6a2e862e80f8d62e8c4e1a,0x518e1737c3d59a871a869a94cf6f96730df922dbe2d8a2dd92655a4dd2709ef45ecddee1d8a092665e93de8b5e96d7bbd1984daf62e8ce38cd3c0e50d7a6a2e862e80e388000c921a,0x526f22e8d0e1a,0x51e091c1a,0x5a4dd270a026600b201ad9668dacd26e193fa2dbe2d8a2dd926f22e8d1e1a,0x6101e0f5e1080e06ce2f1a3719da126f22e8d221a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h9 : b9.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b10 : List Nat := [0x526e1a4dd27097b418d44df922dbe2d8a2dd926f17b4dfe39fdddfe5a2e84f92a2e8d361a,0x5825a2dbe2d8a2dd92655a4dd2709eee1ecddee1d8a08ad50fa0d99be0ff20f5a0f9520e0d5be2bde2afe2b7999ccd4c4cb30d1d926659bacfa197f922e8120c0d694d3c22e89ccc9ccb9cd662e85069cdaf62e8d4e1a,0x4daf521f62e8d501a,0x526f0e2722e8d581a,0x62dbe2d8a2dd9254cdf917b4d18e0f928cf6d5c1a,0x62dbe2d8a2dd9254cdf917b4d18e0e388cf6d681a,0x526f22e8d8c1a,0x526f22e8d8e1a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h10 : b10.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b11 : List Nat := [0x6101e0f5e1080e06ce2f1a3719da126f22e8d961a,0x5e8c9e8b1e90d2230fadda9790fd59200924119c1a230c94124b62e81097927ed28360a7208ae0cd90b61a971a86da96554362dbe2d8a2dd926f126e1a4de2e8d18e19e1a,0x5a4dd270a1aae19fa1a85a190dacd26e19f222dbe2d8a2dd926f11e0a0d8e0d860dba2e862e8da01a,0x518e19f217b4cdf9126e1a4dd270a1aae19fa1a85a190dac5a1e22dbe2d8a2dd926f11eacdaf62e822e8cf929a81a,0x4df922dbe2d8a2dd983bd26e087a98a0926f1ebf5eaf5ec922e8daa1a,0x52345a4dd2709b4b5b069b24956a5a965a86daa4950c8f474df922dbe2d8a2dd926657b4dfe39fdddfe6521f4daf51700d694d3c22e846680fa04f8d4c25e2e8cbefdc81a,0x526f0e2722e8dcc1a,0x526f0e2722e8dce1a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h11 : b11.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b12 : List Nat := [0x62dbe2d8a2dd9254cdf917b4d18e0f928cf6dd61a,0x62dbe2d8a2dd9254cdf917b4d18e0f928cf6de41a,0x62dbe2d8a2dd9254cdf917b4d18e0f928cf6de61a,0x5eb4deaf1eb7a1a69d47517b1a375cd89ccbdcd7839091fd621e2217221d11bfa1a2a19f61a15a3895795fe01fdd9fdfd1f7466d61aae19fa1a85a1911ecda338cd00d009e985e8b5e93def45ecddee1d8a0a2e84e3b88a51cbadcb41cba45788c94124b5d5ddd299d42575ed2708dac4dca8e1b4e2f126f0daf62e8c666e2e80e3bdf21a,0x6101e0f5e1080e06ce2f1a3719da126f22e8e041a,0x59016061a,0x5a4dd270a1aae19fa1a85a190dacd26e19f222dbe2d8a2dd926f11e0a2e8e261a,0x5928a2e862e804e23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h12 : b12.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b13 : List Nat := [0x4e380da23,0x61a7619fa1ab62e857608de23,0x62c962cd127462c4a2c3e2c6e2146211621210d36123126fce274dfb1a1d50d322352123610b6119956c92714e2f4e071a1acdf38daee2e8e2cd617c2153a16a556d2239222ea22f50d42108a0f5e100956c513a62e88a5e15b84d410ab6599c038e8ad61203da1be2e862e80f423,0x599c22e862e80fa23,0x59fece274dae62e8d5623,0x4e3b55c23,0x4dfa8e1b0df58e1a8e078e2f5a1be2e862e80daee2e8d7a23,0x4e381be23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h13 : b13.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b14 : List Nat := [0x5a1e4e274dae62e8e2e81c423,0x62cd62c962cd1274521695f68df38daedea29e999e9c51a8ce3915fd6239222ea22f4bf7513fd7eccdae62e8d22fe2c4a2c3e2c6d214da1d6192e190a1921ee0decddeea123851404bc357df5257d13a62e88e3b0e4058629a1be2e862e81d423,0x61bc5263a0ec511022b5e2afa2b1a1faa1e221f5d5ac11e361be526b8701cac415bd8afd10ea222ce22062294be18bc811ce4e134a5f926b20ed60e720eb21bd12714e2f4e0719bc4df3908cd8d49260e2c4a2c3e2c6d1e060e220dde0e161bce1ae21ba55aba100a0f5e10890bea2e88a5f126fce274dfb0daee2e8d5cf51e299bd4e3e184322e862623,0x5a1be2e862e823223,0x5a1be2e862e823423,0x5a1be2e862e824423,0x5a1be2e862e824623,0x5a1be2e862e824c23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h14 : b14.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b15 : List Nat := [0x5a1be2e862e824e23,0x5928a2e862e804e27,0x527a59fc62e846227,0x5ebc5eaf1eb0a04de029a03c128090955a601a599a5fcfc6e2e8c3e25d285cffdd12d33f61a8a19fa1ab401c0ee840009a635a629a6a22e89509e21d6217221da2e8219ba196619e4db6ce07127a99fc62e846827,0x599c22e862e806e27,0x527a59fc62e848427,0x4d29127a94ac61a7619fa1ab513a62e8a21d6217221da2e862e808a27,0x527a59fc62e84ae27]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h15 : b15.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b16 : List Nat := [0x619ba196619e4db6ce0719fc5906127aa21d6217221da2e862e80b427,0x527a59fc62e84c027,0x527a8c827,0x4d29127a979021a7619fa1ab48a30f905909221d6217221da2e862e80da27,0x61a7619fa1ab62e857608de27,0x527a91027,0x527a91227,0x527a59fc62e851427]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h16 : b16.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b17 : List Nat := [0x527a59fc62e851827,0x619ba196619e4db6ce0719fc5906127aa21d6217221da2e862e811c27,0x619ba196619e4db6ce0719fc5906127aa21d6217221da2e862e811e27,0x599c22e862e812227,0x619ba196619e4db6ce0719fc5906127aa21d6217221da2e862e812a27,0x527a92c27,0x527a59fc62e852e27,0x58d4a2e853627]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h17 : b17.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b18 : List Nat := [0x527a93c27,0x527a93e27,0x599c22e862e814e27,0x59fece274dae62e8d5627,0x4df2cdaee2e8d5827,0x4fa0599c22e862e815c27,0x527a59fc62e859227,0x527a9a004db659fba2e859627]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h18 : b18.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b19 : List Nat := [0x4c81127a97692100a0f5e1088f8de1a8a19fa1ab62e85a027,0x5840221d6217221da2e80bc40c58ce07127a923859fc62e85aa27,0x4dbe8e1359fd22e85ac27,0x4dbe8e1359fd22e85b627,0x4dbe8e1359fd22e85ba27,0x619ba196619e4db6ce0719fc5979927aa21d6217221da2e862e80f11a2e89c027,0x4f14597ca2e85c827,0x4d29127a97e2a1a7619fa1ab4f11a2e88f9e197ca21d6217221da2e862e81ca27]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h19 : b19.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b20 : List Nat := [0x619ba196619e8dcacdae62e8d979927aa21d6217221da2e862e8113a62e89ce27,0x61922190a192d7df5257d9fc513a62e88f9e197ca2e85d427,0x5979a21d6217221da2e80bc40c58ce07127a923859fc62e861922190a192d13a62e89e627,0x4e07127a99fc4db6d9fba2e860427,0x4e07127a99fc4db6d9fba2e860627,0x4c81127a9432e100a0f5e1088edd199c22e8176ed257d9bd4f8de1a8a19fa1ab62e860c27,0x4dbe8e1359fd22e861027,0x4dbe8e1359fd22e861427]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h20 : b20.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b21 : List Nat := [0x4dbe8e1359fd22e861627,0x4e3805028,0x4e3805228,0x4e3807428,0x4e3807828,0x4e3807a28,0x527bca828,0x4e374c428]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h21 : b21.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b22 : List Nat := [0x508a10428,0x4e3753028,0x4e3753228,0x508a18228,0x508a1f428,0x508a1f628,0x527be0028,0x527be2028]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h22 : b22.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b23 : List Nat := [0x4e2f64028,0x4e2f64228,0x527bca829,0x4e374c429,0x4e3753029,0x4e3753229,0x556dd8829,0x556dd8a29]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h23 : b23.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b24 : List Nat := [0x527bdf429,0x527bdf629,0x556ddf829,0x556ddfa29,0x556de0029,0x556de0229,0x4e380da31,0x5a545a53da570edf4a6d5cf751f321a391c2621ecc969d479d299d4211d01a4d52151cf6dce15cf146209214d5f662cee2c9a2d25eb9862a975d8e4c5ec05eaf5ebf086691fd400053765eb81eaf1eb1d1aae21e2217221cd1bf8e3921a7219f61a0da3752731a4d9216175fe2162211a21551bf5e80de7c9e8095e922e85a59da595a5e8f1b620b61e221f457615ee25ecddee1989f62e80dc31]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h24 : b24.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b25 : List Nat := [0x6240222ee23a13518e170e370e12915f21005cf19ce15cf1462491e0d3724e13006090db60fe523060dfa0dde0e15b33115955718a7d8ea3dced1ce11ce2d101da4d51e0934f22cee2c9a2d25cd79ccbdcdb10fba0f850c621a7126a6199d13d15a60e3e06edd5b6038e9b2cdb069b245569118c5585cc9522e8066810cdda5eda599a618e9608a5e0dd60d8a0dc157ccbed117762bde2afe2b7a17ce153a16a956f5149914f156fca6f8beca2e85140da17e0f760f5a0fa113f21a5a19f61a0da375262da4d91e1a198e19621978a5f156acfe31,0x6262624462531328d16b1b2b1b069b2455691a575a541a590e9a8923557b11c15a455cf25ce15cf1462091e0462a91a09a4d51e096f922cee2c9a2d25cb29cae9cb2d149a0fce0f5a0fa1151e21ee217221cda3752731a4d91e1a2162211a2154c9691bf5cba9cb41cba5d5bdd299d42175d91bfe2e8157911ba156ad13c866610c0d0031,0x4e3814a31,0x4cf88dfb4e271a3755831,0x4e3b55c31,0x51721a2acc9a916d62e820f6e0f5a0fa1a3757c31,0x5a3758e31,0x4cf69cc31]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h25 : b25.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b26 : List Nat := [0x62b7a2afe2bdd22160fbd8d562e8508d20fd60f5a0fa1a3752291a4d91e1a0e860e720eb0a6d5d831,0x51e091c34,0x51c9e2bde2afe2b7a0c4a08ae0a7128350aa1283c9258bec909b8bc56010200ae013509a21a5a19f61a15a38926f22e8ca6108bd128210a491ba1262da4d918f2198e19621978915127edfe4dfdddfe38bed1087e0dd60d8a0dc22e8527c514992a34,0x4daf521f62e8d5034,0x526f0e2722e8d5834,0x518f1a4d99e34,0x51ba1a634,0x4cf69ce34]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h26 : b26.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b27 : List Nat := [0x5ff99ff55fffd2291a4dd1ad59d68e33a1f161e1e1ea122be011a00ae00cd9d5066d1293438ece97178d8cd71215091053a091a4cf979961a2a8e2162211a21550df52964b3f11f757d48e2b0e37125522a6e2a662aba2e8c69411124f92a2190f1d999ce2e854cb22b7a2afe2bdcccc4c9710cc9a339221528f91e0916d6217a216e21ae2e81e434,0x4e380da37,0x619ba196619e62e857604de37,0x62c962ce127522c522c3e2c6621ae216e21790d3a123126fce214df50dace2e8e21dd0d32235a1239272221da217221d6124610b6119956c927aa2cc617ba153a16a556d2238a22ea22f50d420f4a0e760ef156c113a62e88a5e15b80d3f0ab6599bc38e8ad412031a1b22e862e80f437,0x599be2e862e80fa37,0x59fe0e214dac62e8d5637,0x4dace2e8d5837,0x4e3b55c37]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h27 : b27.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b28 : List Nat := [0x621d6217221d927218d1927a8ad412031a1b22e862e8108a17037,0x4e381bc37,0x5a1d8e214dac62e8e2e81c437,0x62c962ce1275121755f79272221d9ea29e999e9c51a98e3922cc55fca2292220622b9274a21de217221d55fb927a9227e2c522c3e2c6521517e74d490dac62e8d13ca192e190a1920c969ebe5eaf5ec5923791404bc357df1257113a62e88e3b0e4058625a1b22e862e81d437,0x4d3ea2e85ec37,0x61bc926460fbd110e2b6e2afa2b1a1faa1e221f595ab51e361be526c4701cac415bd4afd10ea222d222062290bdb8bc811ce4e0d4a5f926be0fce0f5a0fa21bd527221ab619fa1a894c0527a8f11908cd8d45261a2c522c3e2c651e0a0e220dde0e161bce1ae21ba15aae0ef20e760f490bea2e88a5f126fce214df519bc8dace2e8d5cf11e199bc4e3e1842e2e862637,0x508a18cb4dace2e8e3237,0x527a8a83a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h28 : b28.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b29 : List Nat := [0x4e374c43a,0x51bf5003a,0x4e375303a,0x4e375323a,0x516cd7c3a,0x527a9f43a,0x527a9f63a,0x527aa003a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h29 : b29.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b30 : List Nat := [0x527aa203a,0x4e2f6403a,0x527a9a004d488dcb47a3c,0x5273199d22e80a83c,0x4e374c43c,0x4e375303c,0x4e375323c,0x466b4e3b96c3c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h30 : b30.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b31 : List Nat := [0x527a9f43c,0x527a9f63c,0x508c6203c,0x508c6283c,0x4e2f6403c,0x4e2f6423c,0x48a4590a0dcb47a3d,0x5273199d22e80a83d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h31 : b31.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b32 : List Nat := [0x4e374c43d,0x5a9e9a86da95136e9cf15ce15cfdd1b9d738127b91ee9706126e22e8d56fc57805310bec9cba5e7f5e7c5e7d22e89a669a629a67cee20b03570492769571d1fad7025cba1cb41cba95d422e84390866688a4ca6d1773cfc3d,0x48a4ca6d1773d56acfe3d,0x5cba5cb41cba9724127691bfe2e81003d,0x48b6d043d,0x4e375303d,0x4e375323d,0x48a597c3d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h32 : b32.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b33 : List Nat := [0x48b6d823d,0x48b6df43d,0x48b6df63d,0x60dfa0dde0e25725926e22e8cc94a2e8556fd22f5721d13f4bf357241276a2e81cba5cb41cba956b1fc3d,0x527aa203d,0x4e2f6403d,0x4e2f6423d,0x4e380da42]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h33 : b33.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b34 : List Nat := [0x619821962198d87dd27598454f2657738e4c1cb39cae9cb1c000537641d8416b5791a2e846669a5e08a31a5e9a595a59c759e2e88e404e4117600de42,0x46ebca5e075962e88e4043a8838e8f442,0x46914e4043928fc42,0x46914e4043928fe42,0x46914e40439290042,0x4e3b55c42,0x527217042,0x5cf19ce15cf1575c52154ad3202c618992621f279ef79f0fd6199217cad903989211210aa0f5e10195c49e935fe8dfe6dfec120be27c62772279a185a153a16b5574a02b60296034121c8bc649450683475dc67c075d4e40c69b4e41a120e10b611a957412192026a00b201a959b52721e931e8b5e9946974e410bc24a8b22e895718ac507014bb48c950e40a0e620de20e455735fe31fdddfe6a2e846914392a2e806ff4e4043a8838e97442]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h34 : b34.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b35 : List Nat := [0x46914e40439297a42,0x46914e40439297c42,0x4e381be42,0x4e40d878dcc42,0x46914e4043929d842,0x4a33159f52759864debd9eaf5ecb2001dff5a00862e806914e4043929ee42,0x46914e4043929f042,0x46914e4043929f242]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h35 : b35.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b36 : List Nat := [0x46914e4043929fc42,0x46914e404392a1e42,0x46914e404392a2442,0x46914e404392a2642,0x46914e404392a3c42,0x445543d043aa839223e42,0x46ff4e4043a8a4642,0x6029602e91c562906285a2890d3c203962d222c9a2ced59a1fffdff55ff991c3cd55e2bda2afe2b798634d4c5932ce218e1c91d75a46469157e4121f1a4b8e3b03a886ff467f4759c67c075962e883929a4d1d159cffdd14175e8e1a8e2f5e931e8b5e9962e862e80e4064e42]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h36 : b36.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b37 : List Nat := [0x526e193fa2e8d1e45,0x4a5a48b78a6d53645,0x526e22e8d5845,0x527a99c45,0x48a48a6d5a045,0x4beedca45,0x48a48a6d60c45,0x527a8c848]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h37 : b37.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b38 : List Nat := [0x527a93c48,0x527a93e48,0x527a9ac48,0x527aa0848,0x527aa0a48,0x527aa1448,0x527aa1648,0x527aa1848]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h38 : b38.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b39 : List Nat := [0x527aa1a48,0x527a91049,0x527a91249,0x527ecae51,0x527ed1451,0x527ed9051,0x527ed9251,0x599be2e862e80a854]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h39 : b39.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b40 : List Nat := [0x599be2e862e80aa54,0x4e380c454,0x508a10454,0x4e3813054,0x4e3813254,0x4df31a1ae2e862e80dace2e8d6e54,0x508a18254,0x508a1f454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h40 : b40.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b41 : List Nat := [0x508a1f654,0x566c0c9510a2d587c8bb0e50d92862e862e81f854,0x527a1a1b22e862e822054,0x599be2e862e80aa55,0x576e98855,0x576e98a55,0x576e9f855,0x576e9fa55]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h41 : b41.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b42 : List Nat := [0x576ea0055,0x576ea0255,0x4e380da57,0x62d262c9a2cf15f751e29d489d299d42975f1e93de8b5e96d19a62bde2afe2b7a1fda2e861a2a19f61a1da38d7604e38da59da595a5e8f1b620b61e221f457615ee25ecddee218a0d76e88a28de57,0x4e3814a57,0x519b22b762afa2b3225de1aba19fa1a89a1961b1a1ade1afe2616244625395d261a1e19f61a2919a4dd3da4d5a405a38de901e8b1e8dd1a51a3622e8ce3919734df25a4d8e3e1e99210320f5e10219da4cf9113a62e89e96de8b5e93def41ecddee218a0e2e84e38d5657,0x4df25a4d95857,0x4e3b55c57]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h42 : b42.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b43 : List Nat := [0x626262446253930d114d1b299b069b24d56a9cd21ccb9cce51224e42876bdd4711775a214922da555a53da5610978e9a89235cd91ccbdcd79d5d9149519e1a3760fa2103e0f5e10219da50f2a21e6217221d4c94a2e85d46c3900fe4dd531d299d42975f156e60fb20f5a0f6d1721a2acc9a916d62e81a38d7c57,0x610b210c5172e2598c9c916da110a2616244625395b460fb20f5a0f6d1721a2acca60cf89e95ce384e3b1e975e8b5e93def41223621e6217221d5a38cc940ccd62e8113c9eeb9ecddee218a0ccf91e8e9e8b1e8dd1a51a3622e8ce392107e0f5e10219da5c457,0x62d262c9a2cf15f752171d489d299d42975f1ea29e999e9c51a94e390e405ef25ecddee218a0d2214dd35a4d621de217221d5a38e192e190a19222e817df113a62e88e3b1d657,0x4e2f1f057,0x4e2f1f257,0x46684f928da5a,0x466706ea8dc5a,0x466706ea8de5a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h43 : b43.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b44 : List Nat := [0x50cd91c5a,0x46684f929773a2e85365a,0x46684f9294a5a,0x60f4e0e760ef128dd2731a1961a8a19fa1aa99f1519be10960f5e100928e10be8fa0cafc9e8d4f94dfe2dfdd9fde86690f8dcfc01e92de8b1e8e9a635a629a6a22e89503d0cda0d8e0d860dba2e85a05a,0x46eb46ea1aa5a,0x4fa05c85a,0x4fa05ca5a,0x5e8b1e92e2e84fc05a635a629a699e8ca026600b2019527dd08a18ccce06ce2f1a371a601a599a5f94d0a045a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h44 : b44.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b45 : List Nat := [0x59016065a,0x6223e220222620fa526222d1502cdcee5ce11cea20ff5b2a5b069b24d56a90e162d262c9a2cf21796153a16a528ed2954ad5106be0fbd01960f9e0f5a0f89a195270a10820f5e100928e118c62aba2a662a761486129e13c128ea0f4a0e760ef128dd0be8fa05e969e8b5e9392a08bc50a5f4fab86ebcc9522e862e80f929309c0020ea60a5b62e8a0e5a,0x526e22e8d5860,0x4e3b55c60,0x4e374c462,0x5327e0eb20e720ee5260515752ca4afd20d8e0d860db91eadcb29cae9cb2dfde9fdd9fe2e2e8519840320f11a2e8801a838f0fc62,0x61b66151dff7dff55fff90b25cd949b31cd85d185cffdd131355127b6127df01def75f090e439cdbdccbdcd793510d0221b061ade1b3926dd13d8a6312c720eb20e720ee5260515752ca4afd00341a909a869a94cf6f911ca143a129e13c52c7d272e124a10b6119d2c79fde9fde1fdd9fe2d198556ace3e06ede0dd60d8a0dc13c1a2e851eac002401a838f0fe62,0x51bf50062]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h45 : b45.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b46 : List Nat := [0x4e3753062,0x4e3753262,0x516cd7c62,0x4e1b52615f462,0x4e1b52615f662,0x521f5fc62,0x4e1b526160062,0x51eae2062]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h46 : b46.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b47 : List Nat := [0x51eae2862,0x4e2f64262,0x4e380d064,0x4e380da64,0x4e3815664,0x4e3815864,0x4e3815c64,0x438ed6864]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h47 : b47.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b48 : List Nat := [0x4d70ce070e2f52694d3e0c9922e822e857064,0x4e381bc64,0x4e381c464,0x4e381cc64,0x4e381d464,0x4edfe0ed60e720ea9226da4b8bee4c308dcb51ddcbb94ba462e898d55445a2b7a2afe2bd91de108ecac94ac40afd22e85d864,0x5a629a65d0a9cd48967b1ce69ffe91f25a4b8afe4b408ac94e931a65134a1ced1ce11ce250e2dff89091e118e10b2112123ae0f860f5a0fb8d5a8ddf10889ff61ff55ffbd66d0c951cb75cb3dcb510d34c9910c761b8a1ade1b15a220de50a6d0e2f5cbb5cb41cba5721a2b7a2afe2bd91de22e862e80cd88dcb51ddcab448b7108aa1e64,0x61f461e221fd93af51b890c30c308bb94bb418b24bed1087e0dd60d8a0dc0eaa8b408dcb51ddcac955be62b7a2afe2bd91de0ac40afd22e862464]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h48 : b48.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b49 : List Nat := [0x5ff89ff55ff9da13d3884bed109562e898fbcac5ce9cc9f69961559509b310aa0c9922e8066a55b610e2c722483e8dcb589b55be4ee4e118e10b210f926be0fce0f5a0f98cea8ddf0e2f51ddd9f10de511b88a5f0edfd8d55445a2b7a2afe2bd91de108ecac94ac40afd22e862664,0x58cb526e22e8d08a23264,0x4e2f4e2e23464,0x4c9910d362e823c64,0x61f461e221fd91bf8c9915a3d1b84cd88dcb51ddd6f422b7a2afe2bd91de0ab448b7108a8c9522e862e81cb8dcb3dcb522e886ece3e64,0x55991253dff01fe71ff2066b5e931e8b5e9862e851ebcdcb4cd88c970c9922e80e3ba4464,0x50be98a30e4b962ada569a53da54d648d212509562e886829fe35fdddfe553a480b6543652f1d253dff01fe71ff1908a1cd6dccbdcdb910f8e4046ffd5b622e851ebcc990ea615af0ccc51ddcdcb4cd88c9722e824664,0x527bd2c68]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h49 : b49.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b50 : List Nat := [0x527bd3c68,0x527bd3e68,0x527bdac68,0x527bdb668,0x527be0868,0x527be0a68,0x527be1468,0x527be1668]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h50 : b50.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b51 : List Nat := [0x527be1868,0x527be1a68,0x527bd1069,0x527bd1269,0x5a979a86da965542dea11e999e9ecfa5128c86671cb55cb3dcb6914f0fdc0b0161abd275a0e220dde0dfe1ada19fa1a75e949e954b34610ae0f5e100d772121c976088a291fc9a360dfa12720df2a1bea1ae21b8d760de991e8b5e93d8791273ce2f59fde1922190a192d75fe2e84de6d,0x527bd106d,0x527bd126d,0x527bd146d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h51 : b51.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b52 : List Nat := [0x593ed1e6d,0x527bd246d,0x527bd2c6d,0x46949fe39fdddfe5a2e857d25ff01fe71ff20f929366d,0x527bd3e6d,0x4df48e1a0e275a361566d,0x527bd906d,0x527bd926d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h52 : b52.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b53 : List Nat := [0x604d2029a03bd27e108a18cd90a459b25a601a599a5f94d15272221ce217221e1275a2e81966d,0x59f160e160dde0e220d8e0d860dba2e85a06d,0x527bdac6d,0x527bdb66d,0x4df48e1a0e275a361c66d,0x527be086d,0x527be0a6d,0x527be146d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h53 : b53.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b54 : List Nat := [0x527be166d,0x527be186d,0x527be1a6d,0x5862e2a462a122a6121f22e862e81e809e7c9e80d1bf4dc6e,0x5a33d1e6e,0x62a462a122a61800d2100ba462e89147da30121f0fa05246e,0x5f0a9ef75efa60cfe08ae0a712835a970fc99a985a86da96554762c822c422c8526321c221af61ade1b512639a4d0e1a8d485a07d0981fe64fe75feb1fe6dfecd1c79fe4dfdddfe38bed1087e0dd60d8a0dc127c5abbdaa55ab99565909ce1c321ae21b8ca6708c3114951b9c000891507fb111c62a622a122a4604e2029a03c5282d0a45a33d0a9d283c9258beca2e8509b5a14527ed2a6e,0x522762ca22c962ce594a90a9d283c8cb8ab657f9066f47029a274ef41928e2e862e8147822a462a122a612100ba462e890a2da30121f1281c8bb06694beed906e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h54 : b54.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b55 : List Nat := [0x4d48cdcb1a1fe2e81966e,0x622ee23d12728e3760fc20f5a100515f5e9a5e999ea197760d43114ed80ecfa319c8cf8d51d5da41e23b12addf0f1ef79f2e8fd09aa5daa51ab4952c8fb75a27522762ca22c962ce5a1c8beed862e2a462a122a6121f22e862e819a6e,0x5a62da6c10a9e04e2029a03c5282d0a45a33da6bd52ca2a462a122a6121f22e862e819e6e,0x51b9da33da46e,0x62a462a122a6183551db8ab44a5b62e891b85a3011ea9aa6e,0x62a122a6121f22a45a1ca2e862e81b86e,0x6190a192e1921a33d75fcde6f,0x5a33d1e6f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h55 : b55.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b56 : List Nat := [0x60de20e622e820e459d55226f,0x6190a192e1921a33c91512a6f,0x514321f1a1e1e1f3df5aa029e02960368e541cf9dce15cf1575a119952c69eb35eaf1eba1f6d1f2f1f4c52be62cfe2c9a2d01263622d4bb9513f1eaa8bef1eaccc972198e19621981cd69ccbdcdc4a5f114ae22e580acfd512756229e220622897dfa2e821afe1ade1b3926dcfaedead529ae1922190a192da33c6eb8fa05eaa1e99dea6189bd13a62e88f9e20e560de20e459d552e6f,0x5fe71ff21ff01961d366f,0x5a33d566f,0x60de20e622e80fa060e459d555c6f,0x60dde0e220e15a33da06f,0x51b9da33da46f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h56 : b56.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b57 : List Nat := [0x5f2f1f6622b7202ee029602d92084f8f1ea80bef0fb061c221ae21b997a0c9148f905ff39f4c52be62b222afa2b4d1f5222bcbab4fae9ead5e99dea6189bd29ae2e88b00d1ebe198e1962198222e5ff04cd518a5d21018a34c971cd69ccbdcde84b05cfddce15cf1575a1020e22a62206228983cc67d88a30f929276a2e81ff21fe71ff01961cf8dd75fe1922190a192da33dba6f,0x5a33dc66f,0x5a33dce6f,0x526e0cf7a2e8e387a,0x4cf78dace2e8e3a7a,0x56f8e2c762c422c911e191e051ba1cb29cae9cb2d1498fc7e,0x56f8e2c762c422c911e191e051ba156ad13c9cb29cae9cb2d1499007e,0x4e2e9307e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h57 : b57.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b58 : List Nat := [0x5e95de8b5e93d5f60e405ecb1eaf5ebf589fce36126e1222da24a2c762c422c91216178c621462116212122062af62a6a2ac1a1f8e250e33126ea2e8c910cc9412100ba462e8a2e80e385327e,0x4df351e196c7e,0x51711a29cc98916d22e820e860e720eb17c7e,0x526e22e8e387e,0x4dace2e8e3a7e,0x5a354e1b0df2d1e06487e,0x4e1b1a358e3611e04df2e4a7e,0x6190a192e1920cf68a5f0fe7f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h58 : b58.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b59 : List Nat := [0x4e2e9307f,0x5a4c56e7f,0x51711a29cc98916d22e820e860e720eb17c7f,0x5a4c5b27f,0x4feaa1d021c361c7e17f6153a16a956f51504ca30c9412100ba462e89cdadccbdcd790f55ffb1ff55ffc5394066810cd9100dce2dce11ced8e3e46ef5d161143156b038e9d04dcff9d0e1351a2cfe2c9a2d19274da28d1520dca623a222ee23e12754dcc5a208e2f115260ed5226a0df1cba9a5eda599a6191494e9648a7e0df922f5571d1fae2162211a215509e0c115a29ccae0c96a0e860e720eb1cbadcb41cba5d26dcffdd13d75c91e191ebda328cd811e41a4c4ad2cc9720e220dde0e14cf6a2e81fe7f,0x51e08cf6a2c7f,0x4ca50d3f22e851b662e8a3a7f,0x60dde0e220e14cf6a487f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h59 : b59.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b60 : List Nat := [0x60dde0e220e14cf6a4a7f,0x51bf50080,0x528c60a9208ae0c292674d3c21afd7e10cfd11ba1f4adf2f1f6661b5e1ade1b59264a2dce2d8a2dc99410d4a5a28ce1b120bcd494fb09eb75eaf1eb2196451c8e2a422a0e2a162e8de979e8b5e9313a5498990a5da3780010bed0f9e20dd60d8a0dc22e8521f1a6050cdd9408e210e2f12608fb1da16da609a599a5f547d50ebd900909562e89280e06a6053607f62c762c422c911e191e05a4c526050a491a80,0x521f12480,0x4e2e93080,0x521f13280,0x526056c80,0x55f622c762c422c911e191e05a4c5e93de8b5e9851ea8e3b8e404691d58ce2e8519816e80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h60 : b60.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b61 : List Nat := [0x516cd7c80,0x521f19080,0x521f19a80,0x521f1b880,0x521f1fe80,0x51eaa2a80,0x526063880,0x4dac62e8e3a80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h61 : b61.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b62 : List Nat := [0x51e05a4c5a354e1b126064880,0x5a35ce1d0e2e91e05a4c8e36126064a80,0x60e9a0e720eb5a181270926e0cf7a2e8d56bd13a62e88a5e108a10482,0x52708e2e93082,0x526e0cf7a2e8d6c82,0x6001dff5a003d9659270926e0cf7a2e8d8882,0x6001dff5a003d9659270926e0cf7a2e8d8a82,0x52709f482]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h62 : b62.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b63 : List Nat := [0x52709f682,0x4ccc0cf64ccf5f882,0x4ccc0cf64ccf5fa82,0x5270a0082,0x6001dff5a003d96592604cd920282,0x5270a2082,0x5270a4082,0x5270a4282]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h63 : b63.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b64 : List Nat := [0x4cf78df264882,0x4cf78df264a82,0x4a33126e18054ca30c94a2e862e822e8d28a1ebd9eaf5ec6a001dff5a003c66959087,0x4a33126e18054ca30c94a2e862e822e8d28a1ebd9eaf5ec6a001dff5a003c66959287,0x4e3814a88,0x4e3815688,0x4e3815888,0x4e3815c88]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h64 : b64.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b65 : List Nat := [0x438ed6888,0x4e381c488,0x4cf69cc88,0x4e381d688,0x4e3814a89,0x4e3815689,0x4e3815889,0x4e3815c89]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h65 : b65.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b66 : List Nat := [0x438ed6889,0x4e381c489,0x4cf69cc89,0x4e381d689,0x4e3814a8a,0x4e2112714dacd26e62e8d588a,0x4e3b55c8a,0x4e3b55c8c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h66 : b66.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b67 : List Nat := [0x4cf69cc8c,0x5172e2906285a28c1738a104210c610b2111973f859891e29cd79ccbdcd89178ccf6a0e160dde0df116fe272226de2716103d273da2a917160e860e720eb0c98916d22162211a215516ce10560f5e100d2665a38a0faa0f5a0f6d1721a2acc9a916d60e5a0de20e3956e116e8ca50c94a2e862e811408bc54a5f0a5ae2e888a51097956e914997c8d,0x51ba1368e,0x4ffa2035a0296033d9bacfa19d2f9d295d2a4ff1922859d792155fea8fe4e192e190a1921a63da629a671e995e8b5e935824e2e85b361b069b2314f70fba83a8ce4edfeb1fe6dfecdee61ecddee0582d611b610b6128926b19d892164b5e99a4927319ba0e368d004fa1599d0c969214e0e460de20e60f9292305a4d599d62e80fa05cb11cae5caf516755c8e,0x4d005a38d9e8e,0x51ba1a08e,0x51ba1a68e,0x4cf69ce8e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h67 : b67.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b68 : List Nat := [0x6190a192e1921e68e,0x4a5f60e8e,0x590011e8f,0x491512a8f,0x58a554a8f,0x513a62e899739568f,0x513a62e899739588f,0x611bd18d1cde1ccbdcd692bb072f0ccc4c970e50da551a53da5646ea93ce0fe2916621229263a2dd62d8a2dc0dff12542212221162145824d27319ba0e368d004fa1599d1ccc9ccb9cd6506c8fa0978ccf905fe65fdddfe3178020e460de20e60f8d522222b762afa2b11976199c22e86120e10b611b582d5ee05ecddeef0fab83a644ae83a962e80fa0513a62e895c8f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h68 : b68.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b69 : List Nat := [0x491519c8f,0x4d005a38d9e8f,0x513a62e899739c68f,0x4cf69ce8f,0x5806d2291,0x58d462e853691,0x599be2e862e814e91,0x50d320f4a0e760ef52901a6c5a62da6bd52c22e862e815091]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h69 : b69.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b70 : List Nat := [0x5efc9ef75f0552aadccd9ccb9cd65ef41144e1f421e1e1efe25ddeea5ecddee212c1a2d8e2d862db99fddd121cffdd28506ca25d4bbd513f97eb4bed196f8dac4c9722e821b1a1ade1afd1424bd362616244625397e257e04cf78dace2e8cf9e197c52900a63219ba196619e62e8513a62e895691,0x4dace2e8d5891,0x5806d9691,0x60e760f48f2601d8550ca2e860ef52901c291,0x619ba196619e62e84a631290113a62e89e691,0x5806e0491,0x5806e0691,0x4e06527157092]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h70 : b70.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b71 : List Nat := [0x516cd7c92,0x4e381bc92,0x5270e3492,0x50d323c92,0x6190a192e1920cf8891512a95,0x4e5e88b79cdf91dfa2b762afa2b318d5e0456029a03dd7dac6ce8a171a559a53da55d78a91b88fe284469fe352f20e50dcde0c951ffbdff55ff71024e22251b6dcdfdccbdcd692bb06c186969fef62246220222617d64a169263a2dd62d8a2dc17d3d25422122211621457d2527318a0dee21ecddee898d58cf8a2e813a4dff01fe71ff206949fe39fdddfe5a2e84f92900be2e893695,0x4cf895695,0x4cf895895]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h71 : b71.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b72 : List Nat := [0x5a6c1a62da6bdb49db069b245569119010ace21ee217221cd27322162211a2154c96a2e82015a00ae012d2279a4d5fea9fe6dfecccf89097927ed9c95,0x518f1a4d99e95,0x60dde0e220e14cf89a095,0x51b9ccf89a695,0x4cf89c695,0x4cf89ce95,0x522222b762afa2b320c25f071ef75efbe0d2608ae0a7d2889e9c8a169b250fc05a635a629a68a024600b201a99655b3d5e9b1e999ea0cfb05a6c9a62da6bdb495b069b245569121712215a338cda12198bc2cc9710f15281dfecdfe6dfeb12305a4d621de217221ce2e8109a21a5a19f61a0d262da4d9216127ee192e190a1920cf8a0495,0x4e3815696]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h72 : b72.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b73 : List Nat := [0x4e3815896,0x4e3815c96,0x438ed6896,0x527a8e070e06527157096,0x4e381bc96,0x4e381c496,0x4e381cc96,0x4e381d496]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h73 : b73.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b74 : List Nat := [0x60e760f4d273d9f1a0e160ef15aacc5b12714c4e926e22e8e0dfe0dde0e20a5f90bea2e88a5f22696,0x58cb526e22e8d08a23296,0x4df412715a36126e22e8d5697,0x526e22e8d5897,0x4e3b55c97,0x4df412715a36126e22e8dc497,0x4e3753098,0x4e3753298]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h74 : b74.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b75 : List Nat := [0x438f17c98,0x4fd758298,0x4fd75f498,0x442d5f698,0x438f1fc98,0x527aa0098,0x527aa2098,0x4e2f64298]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h75 : b75.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b76 : List Nat := [0x4e3753299,0x438e16c99,0x516cd7c99,0x610b6128127b908e92ca4afd22e86119d2c7908a9e099,0x527a9f499,0x527a9f699,0x52c69fa99,0x52c6a0099]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h76 : b76.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b77 : List Nat := [0x52c6a0299,0x527aa2099,0x5325cc9511b8553e927b829e92c39cb8dcb3dcb6a2e8801c01529089210ee10b2114952ca2e862e81a6bda62da6d108c52ca508e8aff523cc01b22899,0x4e2f64299,0x58d6d369b,0x599e62e814e9b,0x4d674d484d3c22e85509b,0x597bcd230d1c0d09221ce21d2217221e22e80be00c61127221a821a7619fa1abd13a62e89569b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h77 : b77.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b78 : List Nat := [0x4fa0599e62e815c9b,0x5a1fe2e819e9b,0x57690c61127220f7a0f5a0fbcd528a5e6100a0f5e1090f8dda09b,0x621ce217221e22e8183c12721aa9b,0x4d674d484d3c22e85c09b,0x4d674d484d3c22e85c89b,0x4d674d484d3c22e85ca9b,0x6211621222e822145d49b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h78 : b78.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b79 : List Nat := [0x6211621222e822145e49b,0x6211621222e822145e69b,0x4be10d091272221ce217221e22e817692100a0f5e1090f8de0f620f5a0fbcd52a0c9b,0x4e381589e,0x4e3815c9e,0x438ed689e,0x58d1a21d6217221d927222e862e80ad40b68ce070e2f5203d08a1709e,0x4e381bc9e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h79 : b79.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b80 : List Nat := [0x4e381c49e,0x4e381cc9e,0x4e381d49e,0x58cb526e22e8d08a2329e,0x4e2f4e2e2349e,0x4e381569f,0x4e381589f,0x4e3815c9f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h80 : b80.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b81 : List Nat := [0x438ed689f,0x58d1a21d6217221d927222e862e80ad40b68ce070e2f5203d08a1709f,0x4e381cc9f,0x4e381d49f,0x4a6d21e9f,0x58cb526e22e8d08a2329f,0x4e2f4e2e2349f,0x527bd90a5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h81 : b81.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b82 : List Nat := [0x527bd92a5,0x6019600b202750a9da6c1a62da6bd52e92cfcaf10d090ad68fd758cd9272221ce217221e1275a2e80000996a5,0x599be2e862e814ea7,0x4dace2e8d58a7,0x4fa0599be2e862e815ca7,0x5a1b22e862e8196a7,0x527a99ca7,0x48a48a6d5a0a7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h82 : b82.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b83 : List Nat := [0x6235a2ce22c962cc58412238a22ea22f51c0527522c522c3e2c6621ae216e21791bfd839cdace2e8e21dd1bf58ac0d3f0ba662e8983c1272221da217221d5840127a8bc412379a1b22e862e81aaa7,0x5a1d8e214dac62e8e2e81c6a7,0x4beedcaa7,0x5a1b22e862e8204a7,0x5a1b22e862e8206a7,0x48a48a6d60ca7,0x4e2f59ca8,0x48a48a6d5a0a8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h83 : b83.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b84 : List Nat := [0x51bf4a5ae2e89a4a8,0x50f10758e2e89a8a8,0x51bf4a5ae2e89aaa8,0x4beedcaa8,0x523ae118e10b210f8e665d0a5cff9d06196152edc9b300008b82cb484b3e8afd8ab64b40921f19d4d30ad01960f860f5a0f98cea121c8bc64c608e078e2f4bc959b70e0d193e8de510a2cea49e7e9e7c5e7dd929528360a711bf53bd8cd710cc0cd81218ce228e348ba84beee2e89a3358c74c95108a127ea0a6a08ae0c490a9da6c1a62da6bd52d22b7a2afe2bd9220a2e862e8204a8,0x60eaa0e720e9cc72cc384c2e8bec4bef508898a60cd70a5ad1bf5a3358c74c9522e8108a127ea0a6a08ae0c4a2b7a2afe2bd9220a2e850a9d283c9258ba662e88914a06a8,0x48a48a6d60ca8,0x5973526e22e8d13a62e8956ab]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h84 : b84.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b85 : List Nat := [0x526e22e8d58ab,0x513a62e886ea83a6d5cab,0x529adaaab,0x527a9acab,0x4390c66786eb129adb6ab,0x4390c66786eb129adbaab,0x513a62e899735ceab,0x513a62e886eb929add4ab]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h85 : b85.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b86 : List Nat := [0x527aa14ab,0x529ae16ab,0x513a62e8958ac,0x46ea0faba2e88f9dd5cac,0x4faba2e89a8ac,0x527a9acac,0x4f11a2e89c0ac,0x4f11a2e89c8ac]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h86 : b86.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b87 : List Nat := [0x4f11a2e89caac,0x4faba2e89839dceac,0x513a62e89d4ac,0x513a62e89e6ac,0x4faba2e8a14ac,0x527aa16ac,0x599bd27162e862e80fa055cae,0x527a192ae]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h87 : b87.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b88 : List Nat := [0x60d860dba2e860d8da0ae,0x4e0d5acae,0x4e0d5b6ae,0x4e0d5baae,0x5177a2b6e2afa2b1a179e153a16bd2989217ce0d6124902044b05701126c61a3900e803300029ed6decd9ed421386129a13b1217529552030fb021a5219f61a0e12392721261a2c522c3e2c652152123210b611b12981ebddeaf5ecc92670e21cdf70e0cd2654d3c1e8e92900a630f11a2e8929b619ba196619e5e901e8b1e92cfc01a635a629a69197c5798cbed0f905908d27162e85c0ae,0x597c527162e84f145c8ae,0x6190a192e1921d4ae,0x6190a192e1921e6ae]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h88 : b88.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b89 : List Nat := [0x4a5f60cae,0x4e0d610ae,0x4e0d614ae,0x4e0d616ae,0x4e2f5acb4,0x4e2f5b6b4,0x4e2f614b4,0x4e2f616b4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h89 : b89.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b90 : List Nat := [0x46674e3b16cb6,0x46674e3b16eb6,0x50b22017112d9a28d0f460df1cdac3900fe4cc969ce44e4506b7e0179d005cff9d0e1a74da711a7920dfa0dde0e151750922daa2da86da9655468e9fe019200ae00d52734e2f9a1d927b516cdce1dce11ced8cf6915acb60a26a6268626a20e5a0de20e3956e21522129e13c556f1cd85ccbdcd7973b2271626de26fa103e0f5e100d56e9149916e8ca50c941189096a4923621ce217221e0dde5a21516d5276516d22e817cb6,0x48a2d88b6,0x62afa2b2d227621ee217221cd62d0e1ad0a11664e0df20dde0e0d087e2b71670610f90a2da9cda86da951371a2a262a0e2a3127b51dc9d421d299d4ca116210b210e6241622ee23a162da0f9a0f5a0f8cc80d23c9088d08e8ac7562acc9522e862e808bb0e93156dc42c8e4b9f8b6,0x48a517cb7,0x508a156b9f4b7,0x508a156b9f6b7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h90 : b90.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b91 : List Nat := [0x556b1feb7,0x4f929acb8,0x4f929b6b8,0x4f8d4668a08b8,0x4f8d4668a0ab8,0x4f92a14b8,0x4f92a16b8,0x4f92a18b8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h91 : b91.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b92 : List Nat := [0x4f92a1ab8,0x5a379b2ba,0x528f990bd,0x528f992bd,0x438ec667128c9b6bd,0x5e7c5e7d038ede7f62e8a14bd,0x51ba129ac3a686eb616bd,0x438ec667128ca18bd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h92 : b92.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b93 : List Nat := [0x438ec667128ce1abd,0x516cd7cbe,0x521f590be,0x521f59abe,0x5a4adb2be,0x521f5b8be,0x521f5febe,0x51eae2abe]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h93 : b93.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b94 : List Nat := [0x4cf68dad62e8d1e0a2cbe,0x4ca50d3f22e851b662e8a3abe,0x576e988c1,0x576e98ac1,0x52709f4c1,0x52709f6c1,0x576e9f8c1,0x576e9fac1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h94 : b94.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b95 : List Nat := [0x576ea00c1,0x576ea02c1,0x58cc988c4,0x58cc98ac4,0x56c4df6c4,0x58cc9f8c4,0x58cc9fac4,0x58cca00c4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h95 : b95.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b96 : List Nat := [0x5a36602c4,0x5a3662ac4,0x58cc98ac5,0x56c4df6c5,0x58cc9f8c5,0x58cc9fac5,0x58cca00c5,0x5a36602c5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h96 : b96.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b97 : List Nat := [0x5a3662ac5,0x4df222cc5,0x466948bb190c6,0x466948bb192c6,0x5806d96cb,0x522222b762afa2b0a220e220222622e820e560de20e45eedc7028ea3d7df121722d262c9a2cf18075eeb5ecddee218a0d2709806913a62e893bca0e160dde0e21d6cb,0x60dde0e220e155b11e4cb,0x60dde0e220e155b11e6cb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h97 : b97.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b98 : List Nat := [0x5806e04cb,0x5806e06cb,0x518f1a4d99ece,0x4f8dda0ce,0x51b9ccf89a6ce,0x438edc2ce,0x4f8d5c8ce,0x4f8d5cace]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h98 : b98.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b99 : List Nat := [0x4f8de0ece,0x518f1a4d99ecf,0x51b9ccf89a6cf,0x5e7d1e7c5e7f62e8914eda8cf,0x60e720ec60eb1a0d0,0x51ba1a4d0,0x4d48cdcb1c0d0,0x4d48cdcb1c8d0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h99 : b99.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b100 : List Nat := [0x4d48cdcb1cad0,0x6211621222e822145d4d0,0x6211621222e822145e4d0,0x6211621222e822145e6d0,0x51b9da4d2,0x5214e04d3,0x5f1bdef79f1014279267012802bd1a965a955a86daa48f47121422b762afa2b017b3dfe39fdddfe646680bb68ccdcba862e89fd91fd81fdad16fcd674d3c176e60dc20d8a0dd62e8521f0dad62e8cf144f8d4fa05c8d4,0x583a5aad5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h100 : b100.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b101 : List Nat := [0x5a361c6d5,0x60d8a0dd62e8521f0dad62e8cf1460dc1805cfa05c8d5,0x5e8b1e92e2e84fc05a635a629a699e8ca04ca029a03bd27e108a18cbda601a599a5f94cfa04d5,0x5900606d5,0x6119a10b6123128e50be8fa04a5b62e89805e0cd5,0x4e381bed6,0x4e381c4d6,0x4e381d4d6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h101 : b101.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b102 : List Nat := [0x52630d48cdcb234d6,0x556b9ecd9,0x556b9eed9,0x556b1fcd9,0x4e381bedb,0x4df48e1a0e275a361c4db,0x4e381ccdb,0x4e381d4db]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h102 : b102.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b103 : List Nat := [0x60dde0e220e159f1626db,0x59b2632db,0x6217221e0dcb0d48e2e8221cd9759272113a62e8956b9eedc,0x4df48e1a0e275a361c4dd,0x527be08de,0x527be0ade,0x527be14df,0x527be16df]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h103 : b103.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b104 : List Nat := [0x51bf618df,0x527be1adf,0x48a48a6d60ce0,0x4dcb52204d48a04e1,0x4dcb52204d48a06e1,0x527aa14e2,0x529ae16e2,0x403303a6403240049c8e3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h104 : b104.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b105 : List Nat := [0x403303a6403240049cae3,0x4bee5cae4,0x48a48a6d60ce4,0x4bef5cae5,0x4dcb52204d488bef604e5,0x4dcb52204d488bef606e5,0x48a48a6d60ce5,0x59735cee7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h105 : b105.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b106 : List Nat := [0x6190a192e1921d4ea,0x6190a192e1921e6ea,0x4a5f60cea,0x527aa14ea,0x527aa16ea,0x51bf618ec,0x4a5f60cf2,0x6190a192e1921e6f3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h106 : b106.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b107 : List Nat := [0x61922190a192ccf68df352161a37204f3,0x4a5f60cf3,0x4fa5a136e129a12fa1fbe1e221f59768d2704bc2976fd14a12652112610b211021d758054fa0599be2e81ed3decd9ed7a1e1526f21aaa19fa1a894c04f1192a1cc078d498dac4a734b008d3e88a48fab9839cdacd15962aba2a662a6e1d6a1c3a1d31768a0d8e0d860dba2e8d77acafd0f8dd8d4528de0ef20e760f4a2e850bea2e8a3af7,0x508a1f4fa,0x508a1f6fa,0x5270a00fa,0x5270a20fa,0x5270a40fa]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h107 : b107.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b108 : List Nat := [0x5270a42fa,0x56c55f6fb,0x58cd1f8fb,0x58cd1fafb,0x58cd200fb,0x58cd202fb,0x4e08ce2fa20fb,0x5270a40fb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h108 : b108.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b109 : List Nat := [0x5270a42fb,0x58cc9f8fc,0x58cc9fafc,0x58cca00fc,0x5a36602fc,0x5a3662afc,0x58cc9fafd,0x58cca00fd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h109 : b109.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b110 : List Nat := [0x4e2e9a36e02fd,0x4e2e9a36e2afd,0x4ca50d3f22e851b662e8a3afe,0x4daf62e8e2cff,0x58cca0100,0x5a3660300,0x5a3662b00,0x5a3660301]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h110 : b110.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b111 : List Nat := [0x5806e0502,0x5806e0702,0x5806e0703,0x50d323d04,0x50d323d05,0x521422b762afa2b013a5a017de931e8b5e971214c0bad585e012600ae00e86735d85dd611d7ed374d2559ab79aa55ac4cebd55e95ed91ecd9ed552074e3ca224e22022251264621797dd0ccc4c9722e811b6e2192216e21acdfa126ce2a422a0e2a162e8e2e88e3b2450a,0x62a0e2a40e2e62a162e8e4d0a,0x62a0e2a40e2f62a162e8e4f0a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h111 : b111.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b112 : List Nat := [0x508a18cbe330b,0x55b20cd710cc5a3358c7524b108a0e3b980f62b7a2afe2bd8dde8e2f62e851ea8dad62e8e4f0b,0x51eaa1f0c,0x50d323d0c,0x51eaa3f0c,0x4e1a8e2f5a4d24f0c,0x50d323d0d,0x595de2c822c422c862a462a122a60e2e48d90afda2e84ab6508e99d1e4d0d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h112 : b112.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData
def b113 : List Nat := [0x4e1a8e2f5a4ba4f0d,0x60e720ec60eb22d16,0x60e720ec60eb24916,0x60e720ec60eb24b16,0x60e720ec60eb24924,0x60e720ec60eb24b24,0x60e720ec60eb24b25]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h113 : b113.all verified = true := by decide +kernel
end W40PairData
namespace W40PairData
open W40PairData W40Coloring W40Rules W40Reflection
private theorem append_ok {a b : List Nat} (l : a.all verified = true) (r : b.all verified = true) : (a ++ b).all verified = true := by rw [List.all_append,l,r]; rfl
def records : List Nat := ((((((b0 ++ (b1 ++ b2)) ++ ((b3 ++ b4) ++ (b5 ++ b6))) ++ ((b7 ++ (b8 ++ b9)) ++ ((b10 ++ b11) ++ (b12 ++ b13)))) ++ (((b14 ++ (b15 ++ b16)) ++ ((b17 ++ b18) ++ (b19 ++ b20))) ++ ((b21 ++ (b22 ++ b23)) ++ ((b24 ++ b25) ++ (b26 ++ b27))))) ++ ((((b28 ++ (b29 ++ b30)) ++ ((b31 ++ b32) ++ (b33 ++ b34))) ++ ((b35 ++ (b36 ++ b37)) ++ ((b38 ++ b39) ++ (b40 ++ b41)))) ++ (((b42 ++ (b43 ++ b44)) ++ ((b45 ++ b46) ++ (b47 ++ b48))) ++ (((b49 ++ b50) ++ (b51 ++ b52)) ++ ((b53 ++ b54) ++ (b55 ++ b56)))))) ++ (((((b57 ++ (b58 ++ b59)) ++ ((b60 ++ b61) ++ (b62 ++ b63))) ++ ((b64 ++ (b65 ++ b66)) ++ ((b67 ++ b68) ++ (b69 ++ b70)))) ++ (((b71 ++ (b72 ++ b73)) ++ ((b74 ++ b75) ++ (b76 ++ b77))) ++ ((b78 ++ (b79 ++ b80)) ++ ((b81 ++ b82) ++ (b83 ++ b84))))) ++ ((((b85 ++ (b86 ++ b87)) ++ ((b88 ++ b89) ++ (b90 ++ b91))) ++ ((b92 ++ (b93 ++ b94)) ++ ((b95 ++ b96) ++ (b97 ++ b98)))) ++ (((b99 ++ (b100 ++ b101)) ++ ((b102 ++ b103) ++ (b104 ++ b105))) ++ (((b106 ++ b107) ++ (b108 ++ b109)) ++ ((b110 ++ b111) ++ (b112 ++ b113)))))))
theorem certified : records.all verified = true := (append_ok (append_ok (append_ok (append_ok (append_ok (append_ok h0 (append_ok h1 h2)) (append_ok (append_ok h3 h4) (append_ok h5 h6))) (append_ok (append_ok h7 (append_ok h8 h9)) (append_ok (append_ok h10 h11) (append_ok h12 h13)))) (append_ok (append_ok (append_ok h14 (append_ok h15 h16)) (append_ok (append_ok h17 h18) (append_ok h19 h20))) (append_ok (append_ok h21 (append_ok h22 h23)) (append_ok (append_ok h24 h25) (append_ok h26 h27))))) (append_ok (append_ok (append_ok (append_ok h28 (append_ok h29 h30)) (append_ok (append_ok h31 h32) (append_ok h33 h34))) (append_ok (append_ok h35 (append_ok h36 h37)) (append_ok (append_ok h38 h39) (append_ok h40 h41)))) (append_ok (append_ok (append_ok h42 (append_ok h43 h44)) (append_ok (append_ok h45 h46) (append_ok h47 h48))) (append_ok (append_ok (append_ok h49 h50) (append_ok h51 h52)) (append_ok (append_ok h53 h54) (append_ok h55 h56)))))) (append_ok (append_ok (append_ok (append_ok (append_ok h57 (append_ok h58 h59)) (append_ok (append_ok h60 h61) (append_ok h62 h63))) (append_ok (append_ok h64 (append_ok h65 h66)) (append_ok (append_ok h67 h68) (append_ok h69 h70)))) (append_ok (append_ok (append_ok h71 (append_ok h72 h73)) (append_ok (append_ok h74 h75) (append_ok h76 h77))) (append_ok (append_ok h78 (append_ok h79 h80)) (append_ok (append_ok h81 h82) (append_ok h83 h84))))) (append_ok (append_ok (append_ok (append_ok h85 (append_ok h86 h87)) (append_ok (append_ok h88 h89) (append_ok h90 h91))) (append_ok (append_ok h92 (append_ok h93 h94)) (append_ok (append_ok h95 h96) (append_ok h97 h98)))) (append_ok (append_ok (append_ok h99 (append_ok h100 h101)) (append_ok (append_ok h102 h103) (append_ok h104 h105))) (append_ok (append_ok (append_ok h106 h107) (append_ok h108 h109)) (append_ok (append_ok h110 h111) (append_ok h112 h113)))))))
theorem result {entry : Nat} (he : entry ∈ records) (h : Coloring) (hp : Packet h)
    (hu : UnitsHold h fixedUnits) (hl : Holds h (cube (left entry)))
    (hr : Holds (mirror h) (cube (right entry))) : Outcome h :=
  W40PairMask.outcome (List.all_eq_true.mp certified entry he) h hp hu hl hr
end W40PairData
namespace W40PairData
open W40PairData

open W40Coloring W40Rules W40Reflection

def listed (n m : Nat) : Bool :=
  records.any (fun e => (left e == n) && (right e == m))

def closed (n m : Nat) : Bool := listed n m || listed m n

private theorem listed_target {n m : Nat} (found : listed n m = true) {h : Coloring}
    (hn : Holds h (cube n)) (hm : Holds (mirror h) (cube m)) : Target h := by
  obtain ⟨e,he,hmatches⟩ := List.any_eq_true.mp found
  have hl : left e = n := eq_of_beq (Bool.and_eq_true_iff.mp hmatches).1
  have hr : right e = m := eq_of_beq (Bool.and_eq_true_iff.mp hmatches).2
  intro hp h67 h78 h5 h8
  exact result he h hp (fixedUnits_hold h67 h78 h5 h8) (hl.symm ▸ hn) (hr.symm ▸ hm)

theorem target {n m : Nat} (found : closed n m = true) {h : Coloring}
    (hn : Holds h (cube n)) (hm : Holds (mirror h) (cube m)) : Target h := by
  rcases Bool.or_eq_true_iff.mp found with yes | yes
  · exact listed_target yes hn hm
  · apply target_mirror h
    exact listed_target yes hm (by simpa only [mirror_twice] using hn)

end W40PairData

#print axioms W40PairData.target
#print axioms W40PairData.certified
