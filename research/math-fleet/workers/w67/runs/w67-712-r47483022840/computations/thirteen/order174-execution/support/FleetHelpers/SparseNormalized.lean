import FleetHelpers.SparseOrdered
import FleetHelpers.DegreeBitmap

namespace FleetHelpers.SparseNormalized

open FleetHelpers.LinkCertificate FleetHelpers.DegreeCertificate
open FleetHelpers.PackedDual FleetHelpers.SparseRowSummary FleetHelpers.SparseContext
open FleetHelpers.SparseOrdered FleetHelpers.DegreeBitmap

/-- The fast path handles sorted native rows. For general rows, a vertex bit
set discards repetitions and yields exactly the in-range ascending support. -/
def normalize (n : Nat) (q : List Nat) : List Nat :=
  if ordered n 0 q then q else (List.range n).filter (bits q).testBit

theorem normalize_eq (n : Nat) (q : List Nat) : support n q = normalize n q := by
  cases h : ordered n 0 q with
  | true => simpa [normalize,h] using support_eq n q h
  | false =>
    have f : (fun i => decide (i ∈ q)) = (bits q).testBit := funext fun i => (bit_iff q i).symm
    simp only [normalize,h,Bool.false_eq_true,if_false,support,f]

def normalizedCut (radix n : Nat) (d : DegreeCut) : Summary :=
  let indices := normalize n d.star
  ⟨(indices.length : Int) - d.minimum, key radix indices (-1), indices.length⟩

def table (radix : Nat) (c : LinkCase) (cuts : List DegreeCut) : List Summary :=
  (clauses c).map (fun q => clause radix (normalize c.size q)) ++
    (List.range c.size).map (boxLower radix) ++ (List.range c.size).map (boxUpper radix) ++
    [⟨c.budget, -geometric radix c.size, c.size⟩] ++
    (⟨-(c.budget : Int), geometric radix c.size, c.size⟩ :: cuts.map (normalizedCut radix c.size))

/-- Dense certificate validity is preserved for every input, including duplicate
and unsorted native two-vertex stars. -/
theorem table_eq (base : Nat) (c : LinkCase) (cuts : List DegreeCut) :
    (input c cuts).map (describe base) = table base c cuts := by
  have hc : (clauses c).map (fun q => describe base (clauseRow c.size q)) =
      (clauses c).map (fun q => clause base (normalize c.size q)) := by
    apply List.map_congr_left
    intro q _
    simpa only [clause, supportKey_eq] using
      describe_clause base c.size q _ (normalize_eq c.size q)
  have hd : cuts.map (fun d => describe base (degreeRow c.size d)) =
      cuts.map (normalizedCut base c.size) := by
    apply List.map_congr_left
    intro d _
    simpa only [normalizedCut, supportKey_eq] using
      describe_degree base c.size d _ (normalize_eq c.size d.star)
  change
    (((clauses c).map (clauseRow c.size) ++ (List.range c.size).map lowerRow ++
       (List.range c.size).map upperRow ++ [budgetRow c.size c.budget]) ++
       (exactRow c.size c.budget :: cuts.map (degreeRow c.size))).map (describe base) = _
  simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons,
    List.map_nil, hc, hd, describe_lower, describe_upper, describe_budget,
    describe_exact, table, place_natPow]
  rfl

end FleetHelpers.SparseNormalized
