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
namespace W40Pairs61
open W40PairData
def b0 : List Nat := [0x599be2e862e80aa55,0x576e98855,0x576e98a55,0x576e9f855]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h0 : b0.all verified = true := by decide +kernel
end W40Pairs61
namespace W40Pairs61
open W40PairData
def b1 : List Nat := [0x576e9fa55,0x576ea0055,0x576ea0255,0x5862e2a462a122a6121f22e862e81e809e7c9e80d1bf4dc6e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h1 : b1.all verified = true := by decide +kernel
end W40Pairs61
namespace W40Pairs61
open W40PairData
def b2 : List Nat := [0x5a33d1e6e,0x5f0a9ef75efa60cfe08ae0a712835a970fc99a985a86da96554762c822c422c8526321c221af61ade1b512639a4d0e1a8d485a07d0981fe64fe75feb1fe6dfecd1c79fe4dfdddfe38bed1087e0dd60d8a0dc127c5abbdaa55ab99565909ce1c321ae21b8ca6708c3114951b9c000891507fb111c62a622a122a4604e2029a03c5282d0a45a33d0a9d283c9258beca2e8509b5a14527ed2a6e,0x5a62da6c10a9e04e2029a03c5282d0a45a33da6bd52ca2a462a122a6121f22e862e819e6e,0x51b9da33da46e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h2 : b2.all verified = true := by decide +kernel
end W40Pairs61
namespace W40Pairs61
open W40PairData
def b3 : List Nat := [0x590011e8f,0x491512a8f,0x513a62e899739568f,0x513a62e899739588f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h3 : b3.all verified = true := by decide +kernel
end W40Pairs61
namespace W40Pairs61
open W40PairData
def b4 : List Nat := [0x4d005a38d9e8f,0x513a62e899739c68f,0x4cf69ce8f,0x6190a192e1920cf8891512a95]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h4 : b4.all verified = true := by decide +kernel
end W40Pairs61
namespace W40Pairs61
open W40PairData
def b5 : List Nat := [0x4cf895695,0x4cf895895,0x518f1a4d99e95,0x51b9ccf89a695]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h5 : b5.all verified = true := by decide +kernel
end W40Pairs61
namespace W40Pairs61
open W40PairData
def b6 : List Nat := [0x4cf89c695,0x4cf89ce95,0x5973526e22e8d13a62e8956ab,0x526e22e8d58ab]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h6 : b6.all verified = true := by decide +kernel
end W40Pairs61
namespace W40Pairs61
open W40PairData
def b7 : List Nat := [0x513a62e899735ceab,0x513a62e8958ac,0x4faba2e89839dceac,0x58cc988c4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h7 : b7.all verified = true := by decide +kernel
end W40Pairs61
namespace W40Pairs61
open W40PairData
def b8 : List Nat := [0x58cc98ac4,0x58cc9f8c4,0x58cc9fac4,0x58cca00c4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h8 : b8.all verified = true := by decide +kernel
end W40Pairs61
namespace W40Pairs61
open W40PairData
def b9 : List Nat := [0x5a36602c4,0x5a3662ac4,0x58cc98ac5,0x58cc9f8c5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h9 : b9.all verified = true := by decide +kernel
end W40Pairs61
namespace W40Pairs61
open W40PairData
def b10 : List Nat := [0x58cc9fac5,0x58cca00c5,0x5a36602c5,0x5a3662ac5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h10 : b10.all verified = true := by decide +kernel
end W40Pairs61
namespace W40Pairs61
open W40PairData
def b11 : List Nat := [0x518f1a4d99ecf,0x51b9ccf89a6cf,0x51b9da4d2,0x59735cee7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h11 : b11.all verified = true := by decide +kernel
end W40Pairs61
namespace W40Pairs61
open W40PairData
def b12 : List Nat := [0x58cc9f8fc,0x58cc9fafc,0x58cca00fc,0x5a36602fc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h12 : b12.all verified = true := by decide +kernel
end W40Pairs61
namespace W40Pairs61
open W40PairData
def b13 : List Nat := [0x5a3662afc,0x58cc9fafd,0x58cca00fd,0x4e2e9a36e02fd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h13 : b13.all verified = true := by decide +kernel
end W40Pairs61
namespace W40Pairs61
open W40PairData
def b14 : List Nat := [0x4e2e9a36e2afd,0x58cca0100,0x5a3660300,0x5a3662b00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h14 : b14.all verified = true := by decide +kernel
end W40Pairs61
namespace W40Pairs61
open W40PairData
def b15 : List Nat := [0x5a3660301]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h15 : b15.all verified = true := by decide +kernel
end W40Pairs61
namespace W40Pairs61
open W40PairData W40Coloring W40Rules W40Reflection
set_option maxRecDepth 16384 in
def records : List Nat := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15
set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem certified : records.all verified = true := by
  simp only [records, List.all_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, Bool.and_self]
theorem result {entry : Nat} (he : entry ∈ records) (h : Coloring) (hp : Packet h)
    (hu : UnitsHold h fixedUnits) (hl : Holds h (cube (left entry)))
    (hr : Holds (mirror h) (cube (right entry))) : Outcome h :=
  W40PairMask.outcome (List.all_eq_true.mp certified entry he) h hp hu hl hr
end W40Pairs61
namespace W40Pairs61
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

end W40Pairs61

#print axioms W40Pairs61.target
#print axioms W40Pairs61.certified
