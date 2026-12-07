import KernelBridge


set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace W117HistoricalRUP
open Green17Bridge

private theorem apMem (m : Nat) (b : Bool) (a d : Nat) (hd : 0 < d)
    (fitD : d ≤ 277 / m) (fitA : a < 278 - m*d) :
    apClause m b a d ∈ apClauses m b := by
  have eqd : d - 1 + 1 = d := by omega
  apply List.mem_flatMap.mpr
  refine ⟨d-1, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_map.mpr
  exact ⟨a, List.mem_range.mpr (by simpa only [eqd] using fitA), by simp only [eqd]⟩

private theorem pairMem (d : Nat) (lo : 0 < d) (hi : d ≤ 139) :
    pairClause d ∈ pairClauses := by
  have eqd : d - 1 + 1 = d := by omega
  exact List.mem_map.mpr ⟨d-1, List.mem_range.mpr (by omega), by simp only [eqd]⟩

inductive Origin where
  | red (start step : Nat)
  | blue (start step : Nat)
  | pair (step : Nat)
  | last
  | previous
  | witness
def Origin.clause : Origin → CNF.Clause Nat
  | .red a d => apClause 2 false a d
  | .blue a d => apClause 16 true a d
  | .pair d => pairClause d
  | .last => [(277,false)]
  | .previous => [(276,false)]
  | .witness => witnessClause
def Origin.valid : Origin → Bool
  | .red a d => decide (0 < d ∧ d ≤ 277 / 2 ∧ a < 278 - 2*d)
  | .blue a d => decide (0 < d ∧ d ≤ 277 / 16 ∧ a < 278 - 16*d)
  | .pair d => decide (0 < d ∧ d ≤ 139)
  | _ => true
theorem originModels (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (o : Origin) (hv : o.valid = true) : o.clause.eval f = true := by
  rw [CNF.eval, counterexampleCNF, List.all_toArray, List.all_eq_true] at hf
  cases o with
  | red a d =>
    have h : 0 < d ∧ d ≤ 277 / 2 ∧ a < 278 - 2*d := of_decide_eq_true hv
    exact hf _ (List.mem_append_left _ (apMem 2 false a d h.1 h.2.1 h.2.2))
  | blue a d =>
    have h : 0 < d ∧ d ≤ 277 / 16 ∧ a < 278 - 16*d := of_decide_eq_true hv
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true a d h.1 h.2.1 h.2.2)))
  | pair d =>
    have h : 0 < d ∧ d ≤ 139 := of_decide_eq_true hv
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem d h.1 h.2))))
  | last =>
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (by simp [Origin.clause]))))
  | previous =>
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (by simp [Origin.clause]))))
  | witness =>
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (by simp [Origin.clause]))))
open Green17Bridge.RUP

private def allSat (f : Nat → Bool) (db : DB) : Prop :=
  ∀ c ∈ db, c.eval f = true

private def allFalse (f : Nat → Bool) (ls : Clause) : Prop :=
  ∀ l ∈ ls, f l.1 ≠ l.2

private theorem opposition (v b : Bool) (h : v = b) : v ≠ !b := by
  subst v
  cases b <;> decide

private theorem propagate_false (f : Nat → Bool) (db : DB) (hdb : allSat f db)
    (args : Clause) (hargs : allFalse f args) (hs : List Nat)
    (hok : propagate db args hs = true) : False := by
  induction hs generalizing args with
  | nil => simp [propagate] at hok
  | cons id hs ih =>
    cases id with
    | zero => simp [propagate] at hok
    | succ i =>
      cases he : db[i]? with
      | none => simp [propagate, he] at hok
      | some c =>
        have hc : c ∈ db := Array.mem_of_getElem? he
        obtain ⟨l, hl, hval⟩ := List.any_eq_true.mp (hdb c hc)
        have hv : f l.1 = l.2 := beq_iff_eq.mp hval
        have ha : l ∉ args := fun h => hargs l h hv
        have hm : l ∈ c.filter (fun x => !args.contains x) :=
          List.mem_filter.mpr ⟨hl, by simpa using ha⟩
        cases hrem : c.filter (fun x => !args.contains x) with
        | nil => rw [hrem] at hm
                 cases hm
        | cons x xs =>
          cases xs with
          | nil =>
            have heq : l = x := by rw [hrem] at hm; simpa using hm
            subst x
            apply ih ((l.1, !l.2) :: args) _ (by simpa only [propagate, he, hrem] using hok)
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact opposition _ _ hv
            · exact hargs y hy
          | cons x xs => simp only [propagate, he, hrem, Bool.false_eq_true] at hok

private theorem justified (f : Nat → Bool) (db : DB) (hdb : allSat f db)
    (c : Clause) (hs : List Nat) (hok : propagate db c hs = true) : c.eval f = true := by
  apply List.any_eq_true.mpr
  apply Classical.byContradiction
  intro hn
  apply propagate_false f db hdb c _ hs hok
  intro l hl he
  exact hn ⟨l, hl, by simp [he]⟩


def checkAdditions (db : DB) : List Step → Bool
  | [] => true
  | (c, hs) :: rest => propagate db c hs && checkAdditions (db.push c) rest

theorem checkAdditions_sound (f : Nat → Bool) (db : DB) (hdb : allSat f db)
    (steps : List Step) (ok : checkAdditions db steps = true) : ∀ s ∈ steps, s.1.eval f = true := by
  induction steps generalizing db with
  | nil => simp
  | cons st rest ih =>
    obtain ⟨row, hints⟩ := st
    obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp ok
    have hr := justified f db hdb row hints hp
    have hext : allSat f (db.push row) := by
      intro c hc
      rcases Array.mem_push.mp hc with prev | rfl
      · exact hdb c prev
      · exact hr
    intro s hs
    rcases List.mem_cons.mp hs with rfl | htail
    · exact hr
    · exact ih (db.push row) hext ht s htail

def negGuard (g : Clause) : Clause := g.map fun l => (l.1, !l.2)

def Blocked (f : Nat → Bool) (g : Clause) : Prop :=
  (∀ l ∈ g, f l.1 = l.2) → False

theorem blocked_of_negGuard (f : Nat → Bool) (g : Clause)
    (h : (negGuard g).eval f = true) : Blocked f g := by
  intro hg
  obtain ⟨l,hl,he⟩ := List.any_eq_true.mp h
  obtain ⟨⟨i,b⟩, hi, rfl⟩ := List.mem_map.mp hl
  have same : f i = b := hg (i,b) hi
  have opp : f i = !b := beq_iff_eq.mp he
  cases b <;> simp_all

theorem consequence (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (os : List Origin) (hv : os.all Origin.valid = true) (st : List Step)
    (hp : checkAdditions (os.map Origin.clause).toArray st = true)
    (s : Step) (hs : s ∈ st) : s.1.eval f = true := by
  apply checkAdditions_sound f _ _ st hp s hs
  intro c hc
  have hm : c ∈ os.map Origin.clause := by simpa using hc
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hm
  exact originModels f hf o (List.all_eq_true.mp hv o ho)

end W117HistoricalRUP
#print axioms W117HistoricalRUP.blocked_of_negGuard
#print axioms W117HistoricalRUP.consequence
