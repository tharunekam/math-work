prelude
import FaceMaskCensus
import Init.Data.List.Lemmas

namespace VegaFaceMasks
open VegaC00Primitive
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 0

def maximizing (c : Nat) : List Nat :=
  match c with
  | 31 => [3139,3340,4268,4739]
  | 55 => [3139,4268,4739]
  | 94 => [3139,3340,4268]
  | 118 => [3139,4268]
  | 218 => [3139,4268,4739]
  | 242 => [3139,4268,4739]
  | 279 => [3139,3340,4739]
  | 405 => [3340,4268,4739]
  | 453 => [3139,3340,4268,4739]
  | 457 => [3139,3340,4268,4739]
  | 458 => [3139,3340,4268,4739]
  | 481 => [3139,4268,4739]
  | 482 => [3139,4268,4739]
  | 542 => [3340,4268,4739]
  | 790 => [3340,4739]
  | 916 => [3340,4268,4739]
  | 964 => [3340,4268,4739]
  | 968 => [3340,4268,4739]
  | 1077 => [3139,3340,4268]
  | 1140 => [3139,3340,4268]
  | 1264 => [3139,4268]
  | 1562 => [3139,3340,4739]
  | 1573 => [3139,3340,4268,4739]
  | 1577 => [3139,3340,4268,4739]
  | 1578 => [3139,3340,4268,4739]
  | 1636 => [3139,3340,4268]
  | 1640 => [3139,3340,4268]
  | 1810 => [3139,3340,4739]
  | 1825 => [3139,3340,4739]
  | 1826 => [3139,3340,4739]
  | 1936 => [3340,4739]
  | 2226 => [3139,4268,4739]
  | 2465 => [3139,3340,4268,4739]
  | 2466 => [3139,3340,4268,4739]
  | 2597 => [3139,3340,4268,4739]
  | 2601 => [3139,3340,4268,4739]
  | 2602 => [3139,3340,4268,4739]
  | 2660 => [3139,3340,4268]
  | 2664 => [3139,3340,4268]
  | 2708 => [3340,4268,4739]
  | 2756 => [3139,3340,4268,4739]
  | 2760 => [3139,3340,4268,4739]
  | 2849 => [3139,3340,4739]
  | 2850 => [3139,3340,4739]
  | 3248 => [3139,3340,4268]
  | 3728 => [3139,3340,4739]
  | 4421 => [3139,3340,4268,4739]
  | 4425 => [3139,3340,4268,4739]
  | 4426 => [3139,3340,4268,4739]
  | 4449 => [3139,4268,4739]
  | 4450 => [3139,4268,4739]
  | 4932 => [3340,4268,4739]
  | 4936 => [3340,4268,4739]
  | 5204 => [3139,3340,4268]
  | 5328 => [3139,4268,4739]
  | 5394 => [3139,3340,4739]
  | 5409 => [3139,3340,4268,4739]
  | 5410 => [3139,3340,4268,4739]
  | 5520 => [3340,4268,4739]
  | 5700 => [3139,3340,4268,4739]
  | 5704 => [3139,3340,4268,4739]
  | 6433 => [3139,3340,4268,4739]
  | 6434 => [3139,3340,4268,4739]
  | 6724 => [3139,3340,4268,4739]
  | 6728 => [3139,3340,4268,4739]
  | 7312 => [3139,3340,4268,4739]
  | _ => []

private theorem split_true {a b : Bool} (h : both a b = true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all [both]

private theorem same_true {a b : Bool} (h : equalBool a b = true) : a=b := by
  cases a <;> cases b <;> simp_all [equalBool,no]

private def rowEntry (c m : Nat) : Bool :=
  both (Nat.ble (size m) 5) (both (Nat.ble (overlap m c) 2)
    (equalBool (listed (maximizing c) m) (both (Nat.beq (size m) 5) (Nat.beq (overlap m c) 2))))

private def rowOK (c : Nat) : Bool :=
  both ((maximizing c).all (listed independentMasks)) (independentMasks.all (rowEntry c))

private theorem row_31 : rowOK 31 = true := rfl
private theorem row_55 : rowOK 55 = true := rfl
private theorem row_94 : rowOK 94 = true := rfl
private theorem row_118 : rowOK 118 = true := rfl
private theorem row_218 : rowOK 218 = true := rfl
private theorem row_242 : rowOK 242 = true := rfl
private theorem row_279 : rowOK 279 = true := rfl
private theorem row_405 : rowOK 405 = true := rfl
private theorem row_453 : rowOK 453 = true := rfl
private theorem row_457 : rowOK 457 = true := rfl
private theorem row_458 : rowOK 458 = true := rfl
private theorem row_481 : rowOK 481 = true := rfl
private theorem row_482 : rowOK 482 = true := rfl
private theorem row_542 : rowOK 542 = true := rfl
private theorem row_790 : rowOK 790 = true := rfl
private theorem row_916 : rowOK 916 = true := rfl
private theorem row_964 : rowOK 964 = true := rfl
private theorem row_968 : rowOK 968 = true := rfl
private theorem row_1077 : rowOK 1077 = true := rfl
private theorem row_1140 : rowOK 1140 = true := rfl
private theorem row_1264 : rowOK 1264 = true := rfl
private theorem row_1562 : rowOK 1562 = true := rfl
private theorem row_1573 : rowOK 1573 = true := rfl
private theorem row_1577 : rowOK 1577 = true := rfl
private theorem row_1578 : rowOK 1578 = true := rfl
private theorem row_1636 : rowOK 1636 = true := rfl
private theorem row_1640 : rowOK 1640 = true := rfl
private theorem row_1810 : rowOK 1810 = true := rfl
private theorem row_1825 : rowOK 1825 = true := rfl
private theorem row_1826 : rowOK 1826 = true := rfl
private theorem row_1936 : rowOK 1936 = true := rfl
private theorem row_2226 : rowOK 2226 = true := rfl
private theorem row_2465 : rowOK 2465 = true := rfl
private theorem row_2466 : rowOK 2466 = true := rfl
private theorem row_2597 : rowOK 2597 = true := rfl
private theorem row_2601 : rowOK 2601 = true := rfl
private theorem row_2602 : rowOK 2602 = true := rfl
private theorem row_2660 : rowOK 2660 = true := rfl
private theorem row_2664 : rowOK 2664 = true := rfl
private theorem row_2708 : rowOK 2708 = true := rfl
private theorem row_2756 : rowOK 2756 = true := rfl
private theorem row_2760 : rowOK 2760 = true := rfl
private theorem row_2849 : rowOK 2849 = true := rfl
private theorem row_2850 : rowOK 2850 = true := rfl
private theorem row_3248 : rowOK 3248 = true := rfl
private theorem row_3728 : rowOK 3728 = true := rfl
private theorem row_4421 : rowOK 4421 = true := rfl
private theorem row_4425 : rowOK 4425 = true := rfl
private theorem row_4426 : rowOK 4426 = true := rfl
private theorem row_4449 : rowOK 4449 = true := rfl
private theorem row_4450 : rowOK 4450 = true := rfl
private theorem row_4932 : rowOK 4932 = true := rfl
private theorem row_4936 : rowOK 4936 = true := rfl
private theorem row_5204 : rowOK 5204 = true := rfl
private theorem row_5328 : rowOK 5328 = true := rfl
private theorem row_5394 : rowOK 5394 = true := rfl
private theorem row_5409 : rowOK 5409 = true := rfl
private theorem row_5410 : rowOK 5410 = true := rfl
private theorem row_5520 : rowOK 5520 = true := rfl
private theorem row_5700 : rowOK 5700 = true := rfl
private theorem row_5704 : rowOK 5704 = true := rfl
private theorem row_6433 : rowOK 6433 = true := rfl
private theorem row_6434 : rowOK 6434 = true := rfl
private theorem row_6724 : rowOK 6724 = true := rfl
private theorem row_6728 : rowOK 6728 = true := rfl
private theorem row_7312 : rowOK 7312 = true := rfl
private theorem row_all : cycleMasks.all rowOK = true := by
  simp only [cycleMasks,List.all_cons,List.all_nil,Bool.true_and,row_31,row_55,row_94,row_118,row_218,row_242,row_279,row_405,row_453,row_457,row_458,row_481,row_482,row_542,row_790,row_916,row_964,row_968,row_1077,row_1140,row_1264,row_1562,row_1573,row_1577,row_1578,row_1636,row_1640,row_1810,row_1825,row_1826,row_1936,row_2226,row_2465,row_2466,row_2597,row_2601,row_2602,row_2660,row_2664,row_2708,row_2756,row_2760,row_2849,row_2850,row_3248,row_3728,row_4421,row_4425,row_4426,row_4449,row_4450,row_4932,row_4936,row_5204,row_5328,row_5394,row_5409,row_5410,row_5520,row_5700,row_5704,row_6433,row_6434,row_6724,row_6728,row_7312]

private theorem rowPassed {c : Nat} (hc : c∈cycleMasks) : rowOK c=true :=
  List.all_eq_true.mp row_all c hc

theorem maximizer_independent {c m : Nat} (hc : c∈cycleMasks) (hm : m∈maximizing c) :
    m∈independentMasks := (listed_iff _ _).mp (List.all_eq_true.mp (split_true (rowPassed hc)).1 m hm)

private theorem entryPassed {c m : Nat} (hc : c∈cycleMasks) (hm : m∈independentMasks) :
    rowEntry c m = true := List.all_eq_true.mp (split_true (rowPassed hc)).2 m hm

theorem coordinate_bounds {c m : Nat} (hc : c∈cycleMasks) (hm : m∈independentMasks) :
    size m≤5 ∧ overlap m c≤2 := by
  have h := split_true (entryPassed hc hm)
  exact ⟨Nat.le_of_ble_eq_true h.1,Nat.le_of_ble_eq_true (split_true h.2).1⟩

theorem maximizing_iff {c m : Nat} (hc : c∈cycleMasks) (hm : m∈independentMasks) :
    m∈maximizing c ↔ size m=5 ∧ overlap m c=2 := by
  have h := same_true (split_true (split_true (entryPassed hc hm)).2).2
  rw [← listed_iff, h]
  constructor
  · intro ab
    obtain ⟨a,b⟩ := split_true ab
    exact ⟨Nat.eq_of_beq_eq_true a,Nat.eq_of_beq_eq_true b⟩
  · rintro ⟨a,b⟩
    rw [a,b]
    rfl

def firstClass (c : Nat) : Bool := either (Nat.beq c 118) (Nat.beq c 1264)
def secondClass (c : Nat) : Bool := either (Nat.beq c 790) (Nat.beq c 1936)
def exceptionalPair (c d : Nat) : Bool :=
  either (both (firstClass c) (secondClass d)) (both (secondClass c) (firstClass d))
def shared (c d : Nat) : Bool := (maximizing c).any (listed (maximizing d))

private def witnessCheck (m c d k h j : Nat) : Bool :=
  both (listed independentMasks m) (both (Nat.beq (size m) k)
    (both (Nat.beq (overlap m c) h) (Nat.beq (overlap m d) j)))
private def wy (c : Nat) : Nat := if firstClass c then 3340 else 3139
private def wz (c : Nat) : Nat := if firstClass c then 3139 else 3340
private def three (c d : Nat) : Bool :=
  both (witnessCheck 312 c d 4 2 2) (both (witnessCheck (wy c) c d 5 1 2)
    (witnessCheck (wz c) c d 5 2 1))
private def pairEntry (c d : Nat) : Bool :=
  both (equalBool (shared c d) (no (exceptionalPair c d)))
    (if exceptionalPair c d then three c d else true)
private def pairsOK (c : Nat) : Bool := cycleMasks.all (pairEntry c)

private theorem pair_31 : pairsOK 31 = true := rfl
private theorem pair_55 : pairsOK 55 = true := rfl
private theorem pair_94 : pairsOK 94 = true := rfl
private theorem pair_118 : pairsOK 118 = true := rfl
private theorem pair_218 : pairsOK 218 = true := rfl
private theorem pair_242 : pairsOK 242 = true := rfl
private theorem pair_279 : pairsOK 279 = true := rfl
private theorem pair_405 : pairsOK 405 = true := rfl
private theorem pair_453 : pairsOK 453 = true := rfl
private theorem pair_457 : pairsOK 457 = true := rfl
private theorem pair_458 : pairsOK 458 = true := rfl
private theorem pair_481 : pairsOK 481 = true := rfl
private theorem pair_482 : pairsOK 482 = true := rfl
private theorem pair_542 : pairsOK 542 = true := rfl
private theorem pair_790 : pairsOK 790 = true := rfl
private theorem pair_916 : pairsOK 916 = true := rfl
private theorem pair_964 : pairsOK 964 = true := rfl
private theorem pair_968 : pairsOK 968 = true := rfl
private theorem pair_1077 : pairsOK 1077 = true := rfl
private theorem pair_1140 : pairsOK 1140 = true := rfl
private theorem pair_1264 : pairsOK 1264 = true := rfl
private theorem pair_1562 : pairsOK 1562 = true := rfl
private theorem pair_1573 : pairsOK 1573 = true := rfl
private theorem pair_1577 : pairsOK 1577 = true := rfl
private theorem pair_1578 : pairsOK 1578 = true := rfl
private theorem pair_1636 : pairsOK 1636 = true := rfl
private theorem pair_1640 : pairsOK 1640 = true := rfl
private theorem pair_1810 : pairsOK 1810 = true := rfl
private theorem pair_1825 : pairsOK 1825 = true := rfl
private theorem pair_1826 : pairsOK 1826 = true := rfl
private theorem pair_1936 : pairsOK 1936 = true := rfl
private theorem pair_2226 : pairsOK 2226 = true := rfl
private theorem pair_2465 : pairsOK 2465 = true := rfl
private theorem pair_2466 : pairsOK 2466 = true := rfl
private theorem pair_2597 : pairsOK 2597 = true := rfl
private theorem pair_2601 : pairsOK 2601 = true := rfl
private theorem pair_2602 : pairsOK 2602 = true := rfl
private theorem pair_2660 : pairsOK 2660 = true := rfl
private theorem pair_2664 : pairsOK 2664 = true := rfl
private theorem pair_2708 : pairsOK 2708 = true := rfl
private theorem pair_2756 : pairsOK 2756 = true := rfl
private theorem pair_2760 : pairsOK 2760 = true := rfl
private theorem pair_2849 : pairsOK 2849 = true := rfl
private theorem pair_2850 : pairsOK 2850 = true := rfl
private theorem pair_3248 : pairsOK 3248 = true := rfl
private theorem pair_3728 : pairsOK 3728 = true := rfl
private theorem pair_4421 : pairsOK 4421 = true := rfl
private theorem pair_4425 : pairsOK 4425 = true := rfl
private theorem pair_4426 : pairsOK 4426 = true := rfl
private theorem pair_4449 : pairsOK 4449 = true := rfl
private theorem pair_4450 : pairsOK 4450 = true := rfl
private theorem pair_4932 : pairsOK 4932 = true := rfl
private theorem pair_4936 : pairsOK 4936 = true := rfl
private theorem pair_5204 : pairsOK 5204 = true := rfl
private theorem pair_5328 : pairsOK 5328 = true := rfl
private theorem pair_5394 : pairsOK 5394 = true := rfl
private theorem pair_5409 : pairsOK 5409 = true := rfl
private theorem pair_5410 : pairsOK 5410 = true := rfl
private theorem pair_5520 : pairsOK 5520 = true := rfl
private theorem pair_5700 : pairsOK 5700 = true := rfl
private theorem pair_5704 : pairsOK 5704 = true := rfl
private theorem pair_6433 : pairsOK 6433 = true := rfl
private theorem pair_6434 : pairsOK 6434 = true := rfl
private theorem pair_6724 : pairsOK 6724 = true := rfl
private theorem pair_6728 : pairsOK 6728 = true := rfl
private theorem pair_7312 : pairsOK 7312 = true := rfl
private theorem pair_all : cycleMasks.all pairsOK = true := by
  simp only [cycleMasks,List.all_cons,List.all_nil,Bool.true_and,pair_31,pair_55,pair_94,pair_118,pair_218,pair_242,pair_279,pair_405,pair_453,pair_457,pair_458,pair_481,pair_482,pair_542,pair_790,pair_916,pair_964,pair_968,pair_1077,pair_1140,pair_1264,pair_1562,pair_1573,pair_1577,pair_1578,pair_1636,pair_1640,pair_1810,pair_1825,pair_1826,pair_1936,pair_2226,pair_2465,pair_2466,pair_2597,pair_2601,pair_2602,pair_2660,pair_2664,pair_2708,pair_2756,pair_2760,pair_2849,pair_2850,pair_3248,pair_3728,pair_4421,pair_4425,pair_4426,pair_4449,pair_4450,pair_4932,pair_4936,pair_5204,pair_5328,pair_5394,pair_5409,pair_5410,pair_5520,pair_5700,pair_5704,pair_6433,pair_6434,pair_6724,pair_6728,pair_7312]

private theorem pairPassed {c d : Nat} (hc : c∈cycleMasks) (hd : d∈cycleMasks) :
    pairEntry c d=true := List.all_eq_true.mp (List.all_eq_true.mp pair_all c hc) d hd

theorem shared_iff {c d : Nat} (hc : c∈cycleMasks) (hd : d∈cycleMasks) :
    (∃ m∈maximizing c,m∈maximizing d) ↔ exceptionalPair c d=false := by
  have he := same_true (split_true (pairPassed hc hd)).1
  have h : shared c d=true ↔ ∃ m∈maximizing c,m∈maximizing d := by
    constructor
    · intro q
      obtain ⟨m,hm,other⟩ := List.any_eq_true.mp q
      exact ⟨m,hm,(listed_iff _ _).mp other⟩
    · rintro ⟨m,hm,other⟩
      exact List.any_eq_true.mpr ⟨m,hm,(listed_iff _ _).mpr other⟩
  rw [← h,he]
  cases exceptionalPair c d <;> simp [no]

def profile (c d m : Nat) : Nat × Nat × Nat := (size m,overlap m c,overlap m d)

private theorem witness_of_check {m c d k h j : Nat} (ok : witnessCheck m c d k h j=true) :
    ∃ n∈independentMasks, profile c d n=(k,h,j) := by
  obtain ⟨mem,b⟩ := split_true ok
  obtain ⟨v,rt⟩ := split_true b
  obtain ⟨w,z⟩ := split_true rt
  exact ⟨m,(listed_iff _ _).mp mem,by simp only [profile,Nat.eq_of_beq_eq_true v,
    Nat.eq_of_beq_eq_true w,Nat.eq_of_beq_eq_true z]⟩

theorem exceptional_witnesses {c d : Nat} (hc : c∈cycleMasks) (hd : d∈cycleMasks)
    (ex : exceptionalPair c d=true) :
    (∃ m∈independentMasks,profile c d m=(4,2,2)) ∧
    (∃ m∈independentMasks,profile c d m=(5,1,2)) ∧
    (∃ m∈independentMasks,profile c d m=(5,2,1)) := by
  have h := (split_true (pairPassed hc hd)).2
  change (if exceptionalPair c d then three c d else true)=true at h
  simp [ex] at h
  exact ⟨witness_of_check (split_true h).1,witness_of_check (split_true (split_true h).2).1,
    witness_of_check (split_true (split_true h).2).2⟩

end
end VegaFaceMasks
#print axioms VegaFaceMasks.coordinate_bounds
#print axioms VegaFaceMasks.maximizing_iff
#print axioms VegaFaceMasks.shared_iff
#print axioms VegaFaceMasks.exceptional_witnesses
