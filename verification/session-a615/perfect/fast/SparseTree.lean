import SparsePropagation
import SparseFresh

/-! A tree alternates between inference chains and exhaustive lists of
new incidences. The branch state uses only its chosen edges and the rail
constraints. All provisional deductions are local to one node. -/
namespace Cage70.Strip.Search
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip Finset

def initial (g a : Table) : Data := {g := g, req := a}

def Table.below (g : Table) (s : Bool) (f : V) : Bool :=
  g.get s >>> (35 * f.val) == 0

def freshTest (g a : Table) (s : Bool) (f : V) : Bool :=
  g.below (!s) f && a.below (!s) f &&
    (List.finRange 35).all (fun i => a.row (!s) i >>> f.val == 0)

theorem shiftBound {m k v : ℕ} (test : m >>> k = 0) (hit : m.testBit v = true) :
    v < k := by
  by_contra bad
  have eq : (m >>> k).testBit (v-k) = true := by
    rw [Nat.testBit_shiftRight, show k + (v-k) = v by omega]
    exact hit
  simp [test] at eq

theorem Table.below_bound {g : Table} {s : Bool} {f u v : V}
    (test : g.below s f = true) (hit : v ∈ bits (g.row s u)) : u < f := by
  rw [Table.below, beq_iff_eq] at test
  rw [mem_bits, Table.row, rowMask_testBit _ _ _ _ v.isLt] at hit
  have less := shiftBound test hit
  change u.val < f.val
  omega

inductive Goal where
  | query (g a : Table) (q : Data)
  | choices (g a : Table) (s : Bool) (x : V) (left : ℕ)

def Goal.has : Goal → Prop
  | .query g a q => ∃ R, Ok R (initial g a) ∧ Ok R q
  | .choices g a s x left =>
    ∃ y ∈ bits left, ∃ R, Ok R (initial (g.addI s x y) a)

def branchMask (g : Table) (q : Data) (s : Bool) (x : V) : ℕ :=
  bitDiff (q.upper s x) (g.row s x)

def reduceFresh (m : ℕ) : Option V → ℕ
  | none => m
  | some f => (m % 2^f.val) ||| mask f

def ready (g a : Table) (s : Bool) (x : V) (fresh : Option V) : Bool :=
  (!g.full s x) && match fresh with
    | none => true
    | some f => freshTest g a s f

theorem choose_new {g a : Table} {q : Data} {s : Bool} {x : V} {f : Option V}
    (h : (Goal.query g a q).has) (ok : ready g a s x f = true) :
    (Goal.choices g a s x (reduceFresh (branchMask g q s x) f)).has := by
  obtain ⟨R,base,hq⟩ := h
  unfold ready at ok
  rw [Bool.and_eq_true] at ok
  have short : (bits (g.row s x)).card < 3 := by
    have lt : g.row s x < 2^35 := rowMask_lt _ _ _
    by_contra! big
    have full : g.full s x = true := by
      rw [Table.full,popLe3_eq_min lt]
      change decide (min 3 (bits (g.row s x)).card = 3) = true
      exact decide_eq_true (by omega)
    have no := ok.1
    simp [full] at no
  have existsEdge : ∃ y ∈ neighbors R s x, y ∉ bits (g.row s x) := by
    by_contra! allEdges
    have sub : neighbors R s x ⊆ bits (g.row s x) := fun y hy => allEdges y hy
    have le := card_le_card sub
    rw [hq.neighbors_card] at le
    omega
  obtain ⟨y,inc,miss⟩ := existsEdge
  have edge := (mem_filter.mp inc).2
  have cand : y ∈ bits (branchMask g q s x) := hit_diff.mpr ⟨hq.subU _ _ inc,miss⟩
  cases f with
  | none => exact ⟨y,cand,R,base.addI edge⟩
  | some f =>
    by_cases lt : y < f
    · have m : y ∈ bits (branchMask g q s x % 2^f.val) := by
        rw [mem_bits,Nat.testBit_mod_two_pow,decide_eq_true (show y.val < f.val from lt),
          Bool.true_and]
        exact mem_bits.mp cand
      exact ⟨y,hit_or.mpr (Or.inl m),R,base.addI edge⟩
    · have test : freshTest g a s f = true := ok.2
      rw [freshTest, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at test
      refine ⟨f,hit_or.mpr (Or.inr (mem_mask.mpr rfl)),?_⟩
      exact addFresh base s x y f (le_of_not_gt lt) edge rfl rfl
        (fun _ _ hit => Table.below_bound test.1.1 hit)
        (fun u v hit => ⟨Table.below_bound test.1.2 hit,
          shiftBound (beq_iff_eq.mp (test.2 u (List.mem_finRange u))) (mem_bits.mp hit)⟩)

inductive Script where
  | done
  | close (why : ℕ)
  | derive (why : ℕ) (tail : Script)
  | fork (s : Bool) (x : V) (f : Option V) (children : Script)
  | takeChoice (y : V) (branch rest : Script)

def Script.check : Script → Goal → Bool
  | .done, .choices _ _ _ _ left => left == 0
  | .close why, .query _ _ q => (Hint.decode why).dead q
  | .derive why tail, .query g a q => tail.check (.query g a ((Hint.decode why).apply q))
  | .fork s x f children, .query g a q =>
    ready g a s x f && children.check (.choices g a s x (reduceFresh (branchMask g q s x) f))
  | .takeChoice y branch rest, .choices g a s x left =>
    let new := g.addI s x y
    branch.check (.query new a (initial new a)) &&
      rest.check (.choices g a s x (bitDiff left (mask y)))
  | _, _ => false

theorem Script.reject (p : Script) {goal : Goal} (good : p.check goal = true)
    (has : goal.has) : False := by
  induction p generalizing goal with
  | done =>
    cases goal with
    | query => simp [Script.check] at good
    | choices g a s x left =>
      obtain ⟨y,hit,_⟩ := has
      have eq : left = 0 := by simpa [Script.check] using good
      simp [eq] at hit
  | close why =>
    cases goal with
    | choices => simp [Script.check] at good
    | query g a q =>
      obtain ⟨R,_,hq⟩ := has
      exact hq.no_dead (Hint.decode why) good
  | derive why tail ih =>
    cases goal with
    | choices => simp [Script.check] at good
    | query g a q =>
      obtain ⟨R,hg,hq⟩ := has
      exact ih (goal := .query g a ((Hint.decode why).apply q)) good ⟨R,hg,hq.apply _⟩
  | fork s x f children ih =>
    cases goal with
    | choices => simp [Script.check] at good
    | query g a q =>
      rw [Script.check,Bool.and_eq_true] at good
      exact ih good.2 (choose_new has good.1)
  | takeChoice y branch rest leftIH rightIH =>
    cases goal with
    | query => simp [Script.check] at good
    | choices g a s x left =>
      obtain ⟨u,hit,R,branchOK⟩ := has
      simp only [Script.check,Bool.and_eq_true] at good
      by_cases eq : u = y
      · subst u
        exact leftIH good.1 ⟨R,branchOK,branchOK⟩
      · exact rightIH good.2 ⟨u,hit_diff.mpr ⟨hit,fun h => eq (mem_mask.mp h)⟩,R,branchOK⟩

def rejects (p : Script) (q : Data) : Bool := p.check (.query q.g q.req q)

theorem rejects_sound {p : Script} {g a : Table} {R : Inc}
    (good : rejects p (initial g a) = true) (h : Ok R (initial g a)) : False :=
  p.reject (goal := .query g a (initial g a)) good ⟨R,h,h⟩

end Cage70.Strip.Search
#print axioms Cage70.Strip.Search.choose_new
#print axioms Cage70.Strip.Search.Script.reject
#print axioms Cage70.Strip.Search.rejects_sound
