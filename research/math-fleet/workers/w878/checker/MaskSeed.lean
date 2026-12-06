import ClassifierSym

/-! Row-major encoding of a four-by-four residual block. The seeds contain all
sixteen required positive or negative incidences. The support conclusion is
transportable to the original labels by the normalizer. -/
namespace Cage70.Checker
open Erdos64Cage35

def maskBit (mask : ℕ) (i j : Fin 4) : Bool := mask.testBit (4*i.val + j.val)

def allPairs : List (Fin 4 × Fin 4) :=
  (List.finRange 4).flatMap (fun i => (List.finRange 4).map fun j => (i,j))

def tailPair (ij : Fin 4 × Fin 4) : ℕ × ℕ := (31 + ij.1.val, 31 + ij.2.val)

def seed (mask : ℕ) (present : Bool) : List (ℕ × ℕ) :=
  ((allPairs.filter (fun ij => maskBit mask ij.1 ij.2 == present)).map tailPair)

theorem classify_mask {R : Lab → Lab → Bool} {b c : Models} (mask : ℕ)
    (h : ValidInc 35 R) (ht : HasTree 35 R)
    (hm : tailBlock R = maskBit mask) (cert : Cert)
    (ok : checkFrom b c cert (seed mask true) (seed mask false) = true) : Supports b c R := by
  have edge (i j : Fin 4) : R (excessIndex i) (excessIndex j) = maskBit mask i j :=
    congrFun (congrFun hm i) j
  apply checkFrom_sound h ht (seed mask true) (seed mask false) _ _ ok
  · intro e he
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := List.mem_map.mp he
    have hb := (List.mem_filter.mp hij).2
    have ev : maskBit mask i j = true := by simpa using hb
    exact ⟨(excessIndex i).isLt, (excessIndex j).isLt, (edge i j).trans ev⟩
  · intro e he
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := List.mem_map.mp he
    have hb := (List.mem_filter.mp hij).2
    have ev : maskBit mask i j = false := by simpa using hb
    exact ⟨(excessIndex i).isLt, (excessIndex j).isLt,
      Or.inr (by change 31 ≤ 31 + i.val; omega),
      Or.inr (by change 31 ≤ 31 + j.val; omega), (edge i j).trans ev⟩

end Cage70.Checker
#print axioms Cage70.Checker.classify_mask
