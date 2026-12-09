import SparseCore

namespace Green17Bridge.Consequence

open Green17Bridge.RUP
open Green17Bridge.Sparse

/- Non-refuting RUP traces must preserve satisfaction, rather than be treated
as UNSAT. The propagation justification below is the same argument as in
the pinned KernelBridge.lean (blob 160c74affb663471fcd49024ed41b737ce860d8b), using its unchanged
RUP.propagate. No new axioms and no trust in external solver exits. -/
def allSat (f : Nat → Bool) (db : DB) : Prop :=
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
  by_contra hn
  apply propagate_false f db hdb c _ hs hok
  intro l hl he
  exact hn ⟨l, hl, by simp [he]⟩


def checked (db : DB) : List Step → Bool
  | [] => true
  | (c, hints) :: tail =>
    propagate db c hints && checked (db.push c) tail

def extend (db : DB) (steps : List Step) : DB :=
  steps.foldl (fun d s => d.push s.1) db

theorem sound (f : Nat → Bool) (db : DB) (steps : List Step)
    (hdb : allSat f db) (hok : checked db steps = true) :
    allSat f (extend db steps) ∧ ∀ s ∈ steps, s.1.eval f = true := by
  induction steps generalizing db with
  | nil => exact ⟨hdb, by simp⟩
  | cons step tail ih =>
    obtain ⟨c, hints⟩ := step
    have h : (propagate db c hints && checked (db.push c) tail) = true := by
      simpa only [checked] using hok
    have ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp h
    have hc := justified f db hdb c hints hp
    have hpush : allSat f (db.push c) := by
      intro x hx
      rcases Array.mem_push.mp hx with hm | rfl
      · exact hdb x hm
      · exact hc
    have ⟨hend, htail⟩ := ih (db.push c) hpush ht
    refine ⟨?_, ?_⟩
    · exact hend
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact hc
      · exact htail x hm

theorem origin_sat (origins : List Origin) (f : Nat → Bool)
    (hs : counterexampleCNF.eval f = true)
    (valid : origins.all (Origin.valid []) = true) :
    allSat f (formula origins).clauses := by
  have hc : MatchesCube f [] := by
    intro l hl
    simp at hl
  have hf : (formula origins).eval f = true := by
    rw [CNF.eval, formula, List.all_toArray, List.all_eq_true]
    intro c hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    exact r.satisfied [] f hs hc (List.all_eq_true.mp valid r hr)
  exact Array.all_eq_true_iff_forall_mem.mp hf

end Green17Bridge.Consequence

#print axioms Green17Bridge.Consequence.sound
#print axioms Green17Bridge.Consequence.origin_sat
