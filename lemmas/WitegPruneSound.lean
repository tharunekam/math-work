module
prelude
public import WitegPruneArithmetic
public import Init.ByCases
public import Init.Data.Bool
@[expose] public section
namespace WitegPruneArithmetic

def blockCap (l : Level) (b : Block) : Ratio :=
  b.floors.foldl (fun v pair => v.mul (ceiling pair.2)) l.price

/-- Look up the covered comparison for a particular state record and its
tag-floor block, using only list membership in the certified row. -/
theorem observation_at {h : Header} {levels : List Level} {l : Level}
    {b : Block} {o : Observation} (accepted : levels.all (checkLevel h) = true)
    (levelMem : l ∈ levels) (blockMem : b ∈ l.blocks) (rowMem : o ∈ b.rows) :
    checkObservation h (2^l.exponent) (blockCap l b) o = true := by
  have hl := (List.all_eq_true.mp accepted) l levelMem
  have allBlocks : l.blocks.all (checkBlock h (2^l.exponent) l.price) = true :=
    (Bool.and_eq_true_iff.mp hl).2
  have hb := (List.all_eq_true.mp allBlocks) b blockMem
  have allRows : b.rows.all (checkObservation h (2^l.exponent) (blockCap l b)) = true :=
    (Bool.and_eq_true_iff.mp hb).2
  exact (List.all_eq_true.mp allRows) o rowMem

/-- A certified lower leaf has ratio at least the registered target. -/
theorem lower_cross_product {r : Ratio} (h : checkLower r = true) :
    target.num * r.den ≤ r.num * target.den := by
  by_cases lt : r.num * target.den < target.num * r.den
  · simp [checkLower, Ratio.lt, lt] at h
  · exact Nat.le_of_not_gt lt

/-- The strict upper cross-product comparison for a leaf in a certified block. -/
theorem upper_cross_product {h : Header} {L : Nat} {cap : Ratio} {o : Observation}
    (accepted : checkObservation h L cap o = true) (leaf : o.upperLeaf = true) :
    (o.ratio.num * cap.num) * target.den < target.num * (o.ratio.den * cap.den) := by
  by_cases lt : (o.ratio.num * cap.num) * target.den < target.num * (o.ratio.den * cap.den)
  · exact lt
  · simp [checkObservation, Ratio.mul, Ratio.lt, lt, leaf] at accepted

/-- The reversed upper comparison for a certified interior state. -/
theorem expansion_cross_product {h : Header} {L : Nat} {cap : Ratio} {o : Observation}
    (accepted : checkObservation h L cap o = true) (step : o.upperLeaf = false) :
    target.num * (o.ratio.den * cap.den) ≤ (o.ratio.num * cap.num) * target.den := by
  by_cases lt : (o.ratio.num * cap.num) * target.den < target.num * (o.ratio.den * cap.den)
  · simp [checkObservation, Ratio.mul, Ratio.lt, lt, step] at accepted
  · exact Nat.le_of_not_gt lt

#print axioms observation_at
#print axioms lower_cross_product
#print axioms upper_cross_product
#print axioms expansion_cross_product
end WitegPruneArithmetic
