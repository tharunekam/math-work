prelude
import FleetHelpers.MarkedAncestor

namespace FleetHelpers.MarkedCoreEnvelope

open FleetHelpers.MarkedCore
open FleetHelpers.MarkedAncestor

def fastChoices : List Nat → Nat → List Nat
  | [], 0 => [0]
  | [], _+1 => []
  | x :: xs, k =>
    if xs.length+1 < k then [] else
      fastChoices xs k ++
        match k with
        | 0 => []
        | j+1 => (fastChoices xs j).map (fun g => x ||| g)

theorem countSelectedLeLength (p : Nat → Bool) (xs : List Nat) : pickCount p xs ≤ xs.length := by
  induction xs with
  | nil => simp [pickCount]
  | cons x xs ih =>
    cases h : p x <;> simp [pickCount, h] <;> omega

theorem fastContains (p : Nat → Bool) (xs : List Nat) :
    pickMask p xs ∈ fastChoices xs (pickCount p xs) := by
  induction xs with
  | nil => simp [pickMask, pickCount, fastChoices]
  | cons x xs ih =>
    have lim := countSelectedLeLength p xs
    cases h : p x with
    | false =>
      have nk : ¬ xs.length+1 < pickCount p xs := by omega
      simp only [pickMask, pickCount, h, Bool.false_eq_true, ite_false, Nat.zero_add, fastChoices, nk]
      exact List.mem_append.mpr (Or.inl ih)
    | true =>
      have nk : ¬ xs.length+1 < (pickCount p xs).succ := by omega
      simp only [pickMask, pickCount, h, ite_true, Nat.one_add, fastChoices, nk, ite_false]
      apply List.mem_append.mpr
      exact Or.inr (List.mem_map.mpr ⟨_, ih, rfl⟩)

def sizesAt (maximum threshold : Nat) : List Nat :=
  (List.range (maximum+1)).filter (fun n => decide (threshold ≤ n))

def passes (m e g k : Nat) : Bool :=
  (((m == 3 && e == 10) || (m == 4 && e == 12)) && recognized g k)

def testSize (geo : Geometry) (m e g : Nat) (small : Bool) : Bool :=
  every (fun k => !tetraFree geo k || (!small && passes m e g k))
    (fastChoices (hitAtoms geo g) e)

def checkEnvelope (geo : Geometry) (pairs maximum offset m : Nat) (small : Bool) : Bool :=
  every (fun g => every (fun e => testSize geo m e g small) (sizesAt maximum (offset+2*m)))
    (fastChoices (powers pairs) m)

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem sevenEnvelopes : every (fun m => checkEnvelope five 10 7 2 m true) [0,1,2] = true := by decide +kernel
theorem eight0 : checkEnvelope six 15 14 4 0 false = true := by decide +kernel
theorem eight1 : checkEnvelope six 15 14 4 1 false = true := by decide +kernel
theorem eight2 : checkEnvelope six 15 14 4 2 false = true := by decide +kernel
theorem eight3 : checkEnvelope six 15 14 4 3 false = true := by decide +kernel
theorem eight4 : checkEnvelope six 15 14 4 4 false = true := by decide +kernel
theorem eight5 : checkEnvelope six 15 14 4 5 false = true := by decide +kernel

theorem sizesMember {n ceiling lower : Nat} (upper : n≤ceiling) (lo : lower≤n) :
    n ∈ sizesAt ceiling lower := by simp [sizesAt]; omega

theorem sevenLinkCap {g k e m : Nat} (edges : e ≤ 7) (omissions : m ≤ 10)
    (selected : g ∈ fastChoices (powers 10) m)
    (core : k ∈ fastChoices (hitAtoms five g) e) (safe : tetraFree five k = true) :
    e+2*(10-m) ≤ 21 := by
  by_cases cap : e+2*(10-m)≤21
  · exact cap
  exfalso
  have casesOf : m=0 ∨ m=1 ∨ m=2 := by omega
  have mm : m ∈ [0,1,2] := by simpa using casesOf
  have env : checkEnvelope five 10 7 2 m true = true :=
    everyMem (p := fun j => checkEnvelope five 10 7 2 j true) sevenEnvelopes mm
  unfold checkEnvelope at env
  have cg := everyMem env selected
  have ck := everyMem cg (sizesMember edges (by omega : 2+2*m≤e))
  unfold testSize at ck
  have no := everyMem ck core
  simp [safe] at no

theorem eightThreshold {g k e m : Nat} (edges : e ≤ 14) (omissions : m ≤ 15)
    (selected : g ∈ fastChoices (powers 15) m)
    (core : k ∈ fastChoices (hitAtoms six g) e) (safe : tetraFree six k = true)
    (high : 34≤e+2*(15-m)) :
    ((e=10 ∧ m=3) ∨ (e=12 ∧ m=4)) ∧ recognized g k = true := by
  have casesOf : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 := by omega
  have allCases : checkEnvelope six 15 14 4 m false = true := by
    rcases casesOf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact eight0
    · exact eight1
    · exact eight2
    · exact eight3
    · exact eight4
    · exact eight5
  unfold checkEnvelope at allCases
  have cg := everyMem allCases selected
  have ck := everyMem cg (sizesMember edges (by omega : 4+2*m≤e))
  unfold testSize at ck
  have yes := everyMem ck core
  have shape : ((m=3 ∧ e=10) ∨ (m=4 ∧ e=12)) ∧ recognized g k = true := by
    simpa [passes, safe] using yes
  rcases shape with ⟨choose, known⟩
  exact ⟨by rcases choose with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide, known⟩

theorem directEqualSize {e ml mr : Nat} (el : ml≤15) (er : mr≤15)
    (tl : 34≤e+2*(15-ml) → (e=10 ∧ ml=3) ∨ (e=12 ∧ ml=4))
    (tr : 34≤e+2*(15-mr) → (e=10 ∧ mr=3) ∨ (e=12 ∧ mr=4))
    (large : 34≤e+(15-ml)+(15-mr)) : ml=mr ∧ ((e=10∧ml=3) ∨ (e=12∧ml=4)) := by
  by_cases h : ml≤mr
  · have a := tl (by omega)
    rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  · have a := tr (by omega)
    rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem projected (chosen : Nat → Bool) (g : Nat)
    (safe : ∀ row ∈ six.tripleData, chosen row.1 = true → (row.2 &&& g) != 0) :
    pickMask chosen (six.tripleData.map Prod.fst) ∈
      fastChoices (hitAtoms six g) (pickCount chosen (six.tripleData.map Prod.fst)) := by
  have eq := allowedProjection chosen (fun row => (row.2 &&& g) != 0) six.tripleData safe
  rw [eq.1, eq.2]
  exact fastContains _ _

theorem directEightRoot (left right ordinary : Nat → Bool)
    (edgeCap : pickCount ordinary (six.tripleData.map Prod.fst) ≤ 14)
    (high : 34 ≤ pickCount ordinary (six.tripleData.map Prod.fst) +
      (15-pickCount left (powers 15)) + (15-pickCount right (powers 15)))
    (ll : ∀ t ∈ six.tripleData, ordinary t.1 = true →
      (t.2 &&& pickMask left (powers 15)) != 0)
    (lr : ∀ t ∈ six.tripleData, ordinary t.1 = true →
      (t.2 &&& pickMask right (powers 15)) != 0)
    (safe : tetraFree six (pickMask ordinary (six.tripleData.map Prod.fst))=true) :
    ∃ (index : Nat) (rho target : List Nat),
      FleetHelpers.MarkedRelabelling.eightParents[index]? = some target ∧
      FleetHelpers.MarkedRelabelling.matchesFamily 8 (assembled (pickMask left (powers 15))
        (pickMask right (powers 15)) (pickMask ordinary (six.tripleData.map Prod.fst)))
        target rho = true := by
  have ml : pickCount left (powers 15) ≤ 15 := countSelectedLeLength left (powers 15)
  have mr : pickCount right (powers 15) ≤ 15 := countSelectedLeLength right (powers 15)
  have bl := eightThreshold edgeCap ml (fastContains left (powers 15))
    (projected ordinary _ ll) safe
  have br := eightThreshold edgeCap mr (fastContains right (powers 15))
    (projected ordinary _ lr) safe
  have eq := directEqualSize ml mr (fun e => (bl e).1) (fun e => (br e).1) high
  have leftLarge : 34 ≤ pickCount ordinary (six.tripleData.map Prod.fst) +
      2*(15-pickCount left (powers 15)) := by omega
  have rightLarge : 34 ≤ pickCount ordinary (six.tripleData.map Prod.fst) +
      2*(15-pickCount right (powers 15)) := by omega
  exact matchingParent (bl leftLarge).2 (br rightLarge).2

#print axioms directEightRoot
#print axioms fastContains
#print axioms sevenLinkCap
#print axioms eightThreshold
#print axioms directEqualSize
end FleetHelpers.MarkedCoreEnvelope
