import FinalBridge

namespace W40Direct
open W40Coloring W40Rules W40Bridge W40Atoms

/-- Four little-endian 12-bit fields. Zero pads, and 2*i + polarity encodes DIMACS
variable i (whose index in the Lean valuation is i-1). -/
def wireClause (wire : Nat) : List (Nat × Bool) :=
  [0,12,24,36].filterMap fun offset =>
    let w := (wire >>> offset) % 4096
    if w = 0 then none else some (w / 2 - 1, w % 2 == 1)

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

/-- Every semantic literal must be present in the numeric clause. Literal order
does not affect the selected witness. -/
def rowValid (units : List W40Rules.Unit) (record wire : Nat) : Bool :=
  match fromRecord record with
  | none => false
  | some rule => admissible units rule &&
    (denseClause rule).all fun l => decide (l ∈ wireClause wire)

theorem row_sound {h : Coloring} {units : List W40Rules.Unit} {record wire : Nat}
    (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h units)
    (checked : rowValid units record wire = true) :
    ∃ l ∈ wireClause wire, denseValue h l.1 = l.2 := by
  cases hr : fromRecord record with
  | none => simp [rowValid,hr] at checked
  | some rule =>
    simp only [rowValid,hr,Bool.and_eq_true] at checked
    obtain ⟨⟨k,b⟩,hm,hv⟩ := List.any_eq_true.mp (dense_clause_sound hp hn hu checked.1)
    have mem := of_decide_eq_true (List.all_eq_true.mp checked.2 (k,b) hm)
    exact ⟨(k,b),mem,by simpa using hv⟩

def checkedClause (units : List W40Rules.Unit) (record wire : Nat) : List (Nat × Bool) :=
  if rowValid units record wire then wireClause wire else [(0,false),(0,true)]

theorem checkedClause_sound {h : Coloring} {units : List W40Rules.Unit} (record wire : Nat)
    (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h units) :
    ∃ l ∈ checkedClause units record wire, denseValue h l.1 = l.2 := by
  unfold checkedClause
  split
  · exact row_sound hp hn hu (by assumption)
  · cases hb : denseValue h 0 with
    | false => exact ⟨(0,false),by simp,hb⟩
    | true => exact ⟨(0,true),by simp,hb⟩
end W40Direct
#print axioms W40Direct.row_sound
#print axioms W40Direct.checkedClause_sound
