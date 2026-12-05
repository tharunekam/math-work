import FleetHelpers.SparseRowSummary

namespace FleetHelpers.SparseContext

open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate
open FleetHelpers.DegreeCertificate FleetHelpers.PackedDual FleetHelpers.SparseRowSummary

theorem place_natPow (base i : Nat) : place base i = ((base ^ i : Nat) : Int) := by
  induction i with
  | zero => simp [place]
  | succ i ih => simp [place, ih, Nat.pow_succ, Int.mul_comm]

def key (base : Nat) (q : List Nat) (v : Int) : Int :=
  (q.map (fun i => ((base ^ i : Nat) : Int) * v)).sum

theorem supportKey_eq (base : Nat) (q : List Nat) (v : Int) :
    supportKey base q v = key base q v := by
  simp [supportKey, key, place_natPow]

def clause (base : Nat) (q : List Nat) : Summary := ⟨-1, key base q 1, q.length⟩

def cut (base : Nat) (d : DegreeCut) : Summary :=
  ⟨(d.star.length : Int) - d.minimum, key base d.star (-1), d.star.length⟩

def boxLower (base i : Nat) : Summary := ⟨0, ((base ^ i : Nat) : Int), 1⟩
def boxUpper (base i : Nat) : Summary := ⟨1, -((base ^ i : Nat) : Int), 1⟩

def clauses (c : LinkCase) := c.clauses ++ c.listed.map (present c.size)

def rootTable (base : Nat) (c : LinkCase) (cuts : List DegreeCut) : List Summary :=
  (clauses c).map (clause base) ++ (List.range c.size).map (boxLower base) ++
    (List.range c.size).map (boxUpper base) ++
    [⟨c.budget, -geometric base c.size, c.size⟩] ++
    (⟨-(c.budget : Int), geometric base c.size, c.size⟩ :: cuts.map (cut base))

def canonical (c : LinkCase) (cuts : List DegreeCut) : Bool :=
  (clauses c).all (fun q => decide (support c.size q = q)) &&
    cuts.all (fun d => decide (support c.size d.star = d.star))

/-- Construct the entire table from signed sparse supports. Canonicality holds
even when separate rows repeat; within a row it asserts the exact in-range
support matches the listed indices in increasing order. -/
theorem rootTable_eq (base : Nat) (c : LinkCase) (cuts : List DegreeCut)
    (valid : canonical c cuts = true) :
    (input c cuts).map (describe base) = rootTable base c cuts := by
  obtain ⟨validClauses,validCuts⟩ := Bool.and_eq_true_iff.mp valid
  have hc : (clauses c).map (fun q => describe base (clauseRow c.size q)) =
      (clauses c).map (clause base) := by
    apply List.map_congr_left
    intro q hq
    have ok : support c.size q = q :=
      of_decide_eq_true (List.all_eq_true.mp validClauses q hq)
    simpa only [clause, supportKey_eq] using describe_clause base c.size q q ok
  have hd : cuts.map (fun d => describe base (degreeRow c.size d)) =
      cuts.map (cut base) := by
    apply List.map_congr_left
    intro d hd
    have ok : support c.size d.star = d.star :=
      of_decide_eq_true (List.all_eq_true.mp validCuts d hd)
    simpa only [cut, supportKey_eq] using describe_degree base c.size d d.star ok
  change
    (((clauses c).map (clauseRow c.size) ++ (List.range c.size).map lowerRow ++
       (List.range c.size).map upperRow ++ [budgetRow c.size c.budget]) ++
       (exactRow c.size c.budget :: cuts.map (degreeRow c.size))).map (describe base) = _
  simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons,
    List.map_nil, hc, hd, describe_lower, describe_upper, describe_budget,
    describe_exact, rootTable, place_natPow]
  rfl

private theorem describe_change (base : Nat) (r : Row) (c : Int) :
    describe base {r with constant := c} = {describe base r with constant := c} := rfl

theorem describe_split (base i : Nat) :
    describe base (splitRow i) = ⟨0, -((base ^ i : Nat) : Int), 1⟩ := by
  change describe base {upperRow i with constant := 0} = _
  rw [describe_change, describe_upper, place_natPow]

theorem describe_split_flip (base i : Nat) :
    describe base (splitRow i).flip = ⟨-1, ((base ^ i : Nat) : Int), 1⟩ := by
  have r : (splitRow i).flip = {lowerRow i with constant := -1} := by
    simp [splitRow, Row.flip, lowerRow, entry]
  rw [r, describe_change, describe_lower, place_natPow]

end FleetHelpers.SparseContext
