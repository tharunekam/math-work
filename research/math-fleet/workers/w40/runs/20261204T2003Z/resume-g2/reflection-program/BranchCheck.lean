import W40PairPaths

namespace W40BranchProgram
open W40Atoms W40Rules W40Coloring W40Reflection W40PairCheck W40PairMask

inductive Program where
  | leaf (units : List Nat) (conflict : Nat)
  | split (units : List Nat) (pivot : Lit) (yes no : Program)

def derive (m i : Nat) : Option Nat := do
  let c ← row i
  let [p] := rest m c | none
  return mark m p

def execute (m : Nat) : List Nat → Option Nat
  | [] => some m
  | i::is => do execute (← derive m i) is

def close (m i : Nat) : Bool :=
  match row i with
  | none => false
  | some c => (rest m c).isEmpty

def branch (m : Nat) : Program → Bool
  | .leaf units i =>
    match execute m units with
    | none => false
    | some next => close next i
  | .split units p yes no =>
    match execute m units with
    | none => false
    | some next =>
      branch (mark next p) yes && branch (mark next (p.1,!p.2)) no

def Good (h : Coloring) (m : Nat) : Prop :=
  ∀ p : Lit, m.testBit (code p) = true → atomValue h p.1 = p.2

private theorem mark_good {h : Coloring} {m : Nat} {p : Lit} (hg : Good h m)
    (hp : atomValue h p.1 = p.2) : Good h (mark m p) := by
  intro q hq
  simp only [mark, Nat.testBit_or, Nat.testBit_two_pow,Bool.or_eq_true] at hq
  rcases hq with yes | yes
  · have eq := code_inj (of_decide_eq_true yes)
    subst q; exact hp
  · exact hg q yes

private theorem row_modeled {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h)
    (hu : UnitsHold h fixedUnits) {i : Nat} {c : List Lit} (he : row i = some c) :
    ∃ l ∈ c, atomValue h l.1 = l.2 := by
  unfold row at he
  cases hr : fromRecord (W40Ordinal.ruleAt true true i) with
  | none => simp [hr] at he
  | some r =>
    by_cases hv : r.Valid fixedUnits
    · simp [hr,hv] at he
      subst c
      obtain ⟨l,hl,yes⟩ := List.any_eq_true.mp (W40Rules.clause_sound hp hn hu hv)
      exact ⟨l,hl,eq_of_beq yes⟩
    · simp [hr,hv] at he

private theorem remains {h : Coloring} {m : Nat} {c : List Lit} (hg : Good h m)
    (hc : ∃ l ∈ c, atomValue h l.1 = l.2) :
    ∃ l ∈ rest m c, atomValue h l.1 = l.2 := by
  obtain ⟨⟨x,b⟩,hm,hv⟩ := hc
  refine ⟨(x,b),List.mem_filter.mpr ⟨hm,?_⟩,hv⟩
  simp only [Bool.not_eq_true', Bool.eq_false_iff]
  intro he
  have h2 := hg (x,!b) he
  change atomValue h x = !b at h2
  rw [hv] at h2
  cases b <;> contradiction

private theorem derive_good {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h)
    (hu : UnitsHold h fixedUnits) {m i m' : Nat} (hg : Good h m)
    (he : derive m i = some m') : Good h m' := by
  cases hr : row i with
  | none => simp [derive,hr] at he
  | some c =>
    obtain ⟨l,hl,hv⟩ := remains hg (row_modeled hp hn hu hr)
    cases hc : rest m c with
    | nil => rw [hc] at hl; cases hl
    | cons p ps =>
      cases ps with
      | nil =>
        rw [hc,List.mem_singleton] at hl
        subst l
        simp [derive,hr,hc] at he
        subst m';exact mark_good hg hv
      | cons _ _ => simp [derive,hr,hc] at he

private theorem execute_good {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h)
    (hu : UnitsHold h fixedUnits) (is : List Nat) {m m' : Nat} (hg : Good h m)
    (he : execute m is = some m') : Good h m' := by
  induction is generalizing m with
  | nil => simp [execute] at he; subst m';exact hg
  | cons i is ih =>
    cases hd : derive m i with
    | none => simp [execute,hd] at he
    | some k => exact ih (derive_good hp hn hu hg hd) (by simpa [execute,hd] using he)

private theorem branch_false {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h)
    (hu : UnitsHold h fixedUnits) (t : Program) (m : Nat) (hg : Good h m)
    (he : branch m t = true) : False := by
  induction t generalizing m with
  | leaf units i =>
    cases hx : execute m units with
    | none => simp [branch,hx] at he
    | some n =>
      cases hr : row i with
      | none => simp [branch,hx,close,hr] at he
      | some c =>
        obtain ⟨p,hm,_⟩ := remains (execute_good hp hn hu _ hg hx) (row_modeled hp hn hu hr)
        have empty : rest n c = [] := by simpa [branch,hx,close,hr] using he
        rw [empty] at hm;cases hm
  | split units p yes no ihy ihn =>
    cases hx : execute m units with
    | none => simp [branch,hx] at he
    | some n =>
      have ok := execute_good hp hn hu _ hg hx
      simp only [branch,hx,Bool.and_eq_true] at he
      by_cases hv : atomValue h p.1 = p.2
      · exact ihy _ (mark_good ok hv) he.1
      · have opposite : atomValue h p.1 = !p.2 := by
          cases hx : atomValue h p.1 <;> cases hy : p.2 <;> simp_all
        exact ihn _ (mark_good ok opposite) he.2

def check (p q : Cube) (t : Program) :=
  branch (mask (p.map statement ++ q.map turned)) t

theorem target {p q : Cube} {t : Program} (ok : check p q t = true) {h : Coloring}
    (hp : Holds h p) (hq : Holds (mirror h) q) : Target h := by
  intro packet h67 h78 h5 h8
  apply Classical.byContradiction
  intro hn
  apply branch_false packet hn (fixedUnits_hold h67 h78 h5 h8) t _ _ ok
  intro l hl
  rw [mask_spec] at hl
  obtain ⟨x,hx,yes⟩ := List.any_eq_true.mp hl
  have same : x = l := of_decide_eq_true yes
  subst x
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact hp e he
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact hq e he

end W40BranchProgram
#print axioms W40BranchProgram.target
