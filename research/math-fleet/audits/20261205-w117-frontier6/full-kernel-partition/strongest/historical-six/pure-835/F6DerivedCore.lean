import CaseTree
import SparseCore

namespace Green17Bridge.Historical.F6Derived
open RUP Sparse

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
  by_contra hn
  apply propagate_false f db hdb c _ hs hok
  intro l hl he
  exact hn ⟨l, hl, by simp [he]⟩


def Holds (c : RUP.Clause) : Prop := ∀ f, counterexampleCNF.eval f = true → c.eval f = true

inductive Source where
  | geo (o : Origin)
  | learned (c : RUP.Clause)

def Source.clause : Source → RUP.Clause
  | .geo o => o.clause
  | .learned c => c

def Source.valid : Source → Bool
  | .geo o => o.valid []
  | .learned _ => true

def Supports : List Source → Prop
  | [] => True
  | .geo _ :: tail => Supports tail
  | .learned c :: tail => Holds c ∧ Supports tail

def checked (rows : List Source) (target : RUP.Clause) : Bool :=
  rows.all Source.valid && RUP.propagate (rows.map Source.clause).toArray target
    ((List.range rows.length).map (fun i => i + 1))

private theorem satisfaction (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (rows : List Source) : Supports rows → rows.all Source.valid = true →
    ∀ r ∈ rows, r.clause.eval f = true := by
  induction rows with
  | nil =>
    intro _ _ r hr
    simp at hr
  | cons x xs ih =>
    intro support valid r hr
    have hv : x.valid = true ∧ xs.all Source.valid = true := Bool.and_eq_true_iff.mp valid
    cases x with
    | geo o =>
      rcases List.mem_cons.mp hr with he | ht
      · subst r
        exact o.satisfied [] f hf (by intro l h; simp at h) hv.1
      · exact ih support hv.2 r ht
    | learned c =>
      rcases List.mem_cons.mp hr with he | ht
      · subst r
        exact support.1 f hf
      · exact ih support.2 hv.2 r ht

theorem infer (rows : List Source) (target : RUP.Clause)
    (verified : checked rows target = true) (support : Supports rows) : Holds target := by
  intro f hf
  have facts : rows.all Source.valid = true ∧ RUP.propagate (rows.map Source.clause).toArray
      target ((List.range rows.length).map (fun i => i + 1)) = true := Bool.and_eq_true_iff.mp verified
  apply justified f _ _ target _ facts.2
  intro c hm
  have hin : c ∈ rows.map Source.clause := by simpa using hm
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hin
  exact satisfaction f hf rows support facts.1 r hr

theorem exclude (c : RUP.Clause) (guard : List (Literal Nat)) (hc : Holds c)
    (covered : c.all (fun l => guard.contains (l.1, !l.2)) = true) :
    ExcludesCube counterexampleCNF guard := by
  intro f hf hm
  obtain ⟨⟨v, b⟩, hmem, htrue⟩ := List.any_eq_true.mp (hc f hf)
  have hguard : (v, !b) ∈ guard := by
    simpa using List.all_eq_true.mp covered (v,b) hmem
  have h1 : f v = b := beq_iff_eq.mp htrue
  have h2 : f v = !b := hm (v,!b) hguard
  cases b <;> simp_all
end Green17Bridge.Historical.F6Derived
#print axioms Green17Bridge.Historical.F6Derived.infer
#print axioms Green17Bridge.Historical.F6Derived.exclude
