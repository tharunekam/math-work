import MaskSolver
import Entries

namespace W40GuardedRows
open W40MaskSolver W40Rules W40Reflection W40Coloring W40Atoms W40PairCheck W40PairData

abbrev index := W40NumericSearch.dense
abbrev decode := W40FullPairs.pivotAtom

def address (l : Lit) := 2 * index l.1 + l.2.toNat

def encode : List Lit → Nat
  | [] => 0
  | l::ls => (1 <<< address l) ||| encode ls

theorem contains {l : Lit} {ls : List Lit} (hl : l ∈ ls) :
    (encode ls).testBit (address l) = true := by
  induction ls with
  | nil => cases hl
  | cons hd tl ih =>
    rcases List.mem_cons.mp hl with rfl | rest
    · simp [encode,Nat.one_shiftLeft]
    · simp [encode,ih rest]

theorem address_truth (v : Nat → Bool) (l : Lit) :
    truth v (address l) ↔ v (index l.1) = l.2 := by
  rcases l with ⟨a,b⟩
  cases b <;> simp [truth,address]
  congr 1
  omega

def readRow (i : Nat) :=
  match row i with
  | some ls => if ls.all (fun l => decide (decode (index l.1) = l.1)) then encode ls else 3
  | none => 3

theorem taut (v : Nat → Bool) : Models v 3 := by
  cases e : v 0
  · exact ⟨0,rfl,by simpa [truth] using e⟩
  · exact ⟨1,rfl,by simpa [truth] using e⟩

theorem row_valid {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h)
    (hu : UnitsHold h fixedUnits) (i : Nat) : Models (fun n => atomValue h (decode n)) (readRow i) := by
  unfold readRow
  cases hr : row i with
  | none => exact taut _
  | some ls =>
    change Models _ (if ls.all (fun l => decide (decode (index l.1) = l.1)) then encode ls else 3)
    split
    next hs =>
      have modeled : ∃ l ∈ ls, atomValue h l.1 = l.2 := by
        unfold row at hr
        cases e : fromRecord (W40Ordinal.ruleAt true true i) with
        | none => simp [e] at hr
        | some r =>
          by_cases ok : r.Valid fixedUnits
          · simp [e,ok] at hr
            subst ls
            obtain ⟨l,hl,yes⟩ := List.any_eq_true.mp (clause_sound hp hn hu ok)
            exact ⟨l,hl,eq_of_beq yes⟩
          · simp [e,ok] at hr
      obtain ⟨l,hl,yes⟩ := modeled
      refine ⟨address l,contains hl,(address_truth _ _).mpr ?_⟩
      change atomValue h (decode (index l.1)) = l.2
      rwa [of_decide_eq_true (List.all_eq_true.mp hs l hl)]
    next => exact taut _

def seed : List Lit → Nat
  | [] => 0
  | l::ls =>
    if decode (index l.1) = l.1 then seed ls ||| 2^(flip (address l)) else seed ls

theorem seeded (h : Coloring) (ls : List Lit) (held : ∀ l ∈ ls, atomValue h l.1 = l.2) :
    Good (fun i => atomValue h (decode i)) (seed ls) := by
  induction ls with
  | nil => intro i hi; simp [seed] at hi
  | cons l ls ih =>
    have tail := ih (fun a ha => held a (List.mem_cons_of_mem _ ha))
    unfold seed
    split
    next hv =>
      apply insert tail
      intro opp
      apply (opposite _ _).mp opp
      apply (address_truth _ _).mpr
      change atomValue h (decode (index l.1)) = l.2
      rw [hv]
      exact held l (List.mem_cons_self ..)
    next => exact tail

def plan : W40ProgramSearch.Plan → W40MaskSolver.Plan
  | .leaf => .leaf
  | .split l a b => .node (address l) (plan a) (plan b)

def given (p q : Cube) := p.map statement ++ q.map turned

def checked (p q : Cube) (ids : List Nat) (t : W40ProgramSearch.Plan) :=
  solve (ids.map readRow) (seed (given p q)) (plan t)

theorem target {p q : Cube} {ids : List Nat} {t : W40ProgramSearch.Plan}
    (ok : checked p q ids t = true) {h : Coloring}
    (hp : Holds h p) (hq : Holds (mirror h) q) : Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro missing
  apply impossible (v := fun i => atomValue h (decode i)) _ _ _ _ _ ok
  · intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact row_valid pk missing (fixedUnits_hold c1 c2 c3 c4) i
  · apply seeded
    intro l hl
    rcases List.mem_append.mp hl with p | q
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp p
      exact hp e he
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp q
      exact hq e he

end W40GuardedRows
#print axioms W40GuardedRows.target
