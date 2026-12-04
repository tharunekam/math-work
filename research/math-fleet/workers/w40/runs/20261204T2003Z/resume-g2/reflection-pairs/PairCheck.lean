import Certificate
import RuleOrdinal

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
#print axioms W40PairCheck.outcome
