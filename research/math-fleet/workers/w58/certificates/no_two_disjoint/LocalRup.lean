import Mathlib
import Std.Tactic.BVDecide.LRAT.Checker

/-! Small RUP deductions. Only the supplied reason clauses and the proposed
conclusion are reduced. Earlier deductions may be used as opaque theorems. -/
namespace MathFleet.W58.LocalRup

abbrev Lit := Nat × Bool
abbrev Cl := List Lit

def Holds (v : Nat → Bool) (c : Cl) : Prop :=
  ∃ l ∈ c, v l.1 = l.2

def Models (v : Nat → Bool) : List Cl → Prop
  | [] => True
  | c :: cs => Holds v c ∧ Models v cs

def Agrees (v : Nat → Bool) (as : List Lit) : Prop :=
  ∀ l ∈ as, v l.1 = l.2

def opposite (l : Lit) : Lit := (l.1, !l.2)

def residual (as : List Lit) (c : Cl) : Cl :=
  c.filter (fun l => decide (opposite l ∉ as))

def check : List Cl → List Lit → Bool
  | [], _ => false
  | c :: cs, as =>
    match residual as c with
    | [] => true
    | [l] => check cs (l :: as)
    | _ :: _ :: _ => false

private theorem survives {v : Nat → Bool} {as : List Lit} {c : Cl}
    (ha : Agrees v as) (hc : Holds v c) : Holds v (residual as c) := by
  obtain ⟨l, hl, hv⟩ := hc
  have hn : opposite l ∉ as := by
    intro hm
    have he := ha (opposite l) hm
    change v l.1 = !l.2 at he
    rw [hv] at he
    cases hb : l.2 <;> simp [hb] at he
  exact ⟨l, by simp [residual, hl, hn], hv⟩

theorem fails_of_model (v : Nat → Bool) :
    ∀ (cs : List Cl) (as : List Lit), Models v cs → Agrees v as → check cs as = false
  | [], _, _, _ => rfl
  | c :: cs, as, hcs, ha => by
    obtain ⟨l, hl, hv⟩ := survives ha hcs.1
    cases hr : residual as c with
    | nil => simp [hr] at hl
    | cons k ks =>
      cases ks with
      | nil =>
        have he : l = k := by simpa only [hr, List.mem_singleton] using hl
        have hak : Agrees v (k :: as) := by
          intro j hj
          rcases List.mem_cons.mp hj with hj | hj
          · subst j
            simpa only [he] using hv
          · exact ha j hj
        simpa only [check, hr] using fails_of_model v cs (k :: as) hcs.2 hak
      | cons k' ks => simp only [check, hr]

theorem entails (v : Nat → Bool) (c : Cl) (rs : List Cl)
    (hc : check rs (c.map opposite) = true) (hr : Models v rs) : Holds v c := by
  by_contra hn
  have ha : Agrees v (c.map opposite) := by
    intro l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    have hne : v k.1 ≠ k.2 := fun he => hn ⟨k, hk, he⟩
    change v k.1 = !k.2
    cases hv : v k.1 <;> cases hb : k.2 <;> simp_all
  have hfalse := fails_of_model v rs (c.map opposite) hr ha
  rw [hc] at hfalse
  contradiction

theorem holds_of_cnf {v : Nat → Bool} {f : Std.Sat.CNF Nat}
    (hf : f.eval v = true) {c : Cl} (hc : c ∈ f.clauses) : Holds v c := by
  have h := (Array.all_eq_true_iff_forall_mem (xs := f.clauses)
    (p := fun e : Std.Sat.CNF.Clause Nat => Std.Sat.CNF.Clause.eval v e)).mp hf c hc
  obtain ⟨l, hl, he⟩ := List.any_eq_true.mp h
  exact ⟨l, hl, by simpa using he⟩

#print axioms fails_of_model
#print axioms entails
#print axioms holds_of_cnf

end MathFleet.W58.LocalRup
