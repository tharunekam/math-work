import BilinearCone
import W160Mask

/-! An integer certificate for an unconditional density bound on Vega16.
The graph and the energy convention follow @AmfixXx's reduction of @sanchan's
case. Each of the first 46 linear forms has a nonnegative weighted sum.
The remaining forms occur only in squares. -/
namespace W160UniformDensity

open W160VegaRounding
open scoped BigOperators

private def index : V → Nat
  | .inl i => i.val
  | .inr i => 8+i.val

private def masks : Array Nat := #[2360,2416,2528,4615,4739,4801,9223,9230,9244,9272,17027,17089,18544,18656,19136,24590,24604,25095,26680,27136,33136,33248,33806,33820,34104,36995,37057,37312,37895,38144]
private def signedRows : Array (Array Int) := #[
  #[9,-5,4,4,-5,9,-17,-17,0,0,4,0,0,4,9,9],
  #[-4,-19,-4,4,19,4,-10,10,1,-1,0,1,-1,0,0,0],
  #[4,19,4,-4,-19,-4,10,-10,-1,1,0,-1,1,0,0,0],
  #[0,0,0,0,0,0,0,0,-16,-16,0,16,16,0,0,0],
  #[0,0,0,0,0,0,0,0,16,16,0,-16,-16,0,0,0],
  #[1,6,-1,1,-6,-1,4,-4,-1,1,0,-1,1,0,0,0],
  #[-1,-6,1,-1,6,1,-4,4,1,-1,0,1,-1,0,0,0],
  #[-13,-4,-10,-10,-4,-13,14,14,1,1,1,1,1,1,4,4],
  #[8,-5,18,18,-5,8,-7,-7,-2,-2,2,-2,-2,2,-5,-5],
  #[-12,-7,-12,-12,-7,-12,6,6,1,1,4,1,1,4,12,12],
  #[-5,-14,-15,15,14,5,-5,5,-4,4,0,-4,4,0,0,0],
  #[5,14,15,-15,-14,-5,5,-5,4,-4,0,4,-4,0,0,0],
  #[3,-4,1,1,-4,3,-17,-17,0,0,6,0,0,6,12,12],
  #[16,14,6,-6,-14,-16,3,-3,1,-1,0,1,-1,0,0,0],
  #[-16,-14,-6,6,14,16,-3,3,-1,1,0,-1,1,0,0,0],
  #[0,0,0,0,0,0,0,0,-11,11,11,11,-11,-11,11,-11],
  #[0,0,0,0,0,0,0,0,11,-11,-11,-11,11,11,-11,11],
  #[-12,-12,9,9,-12,-12,9,9,-2,-2,6,-2,-2,6,2,2],
  #[-3,-14,15,15,-14,-3,9,9,-2,-2,2,-2,-2,2,-3,-3],
  #[-8,4,-18,-18,4,-8,7,7,2,2,-2,2,2,-2,5,5],
  #[1,-12,11,11,-12,1,-11,-11,-1,-1,7,-1,-1,7,9,9],
  #[10,10,16,-16,-10,-10,0,0,5,-5,0,5,-5,0,0,0],
  #[-10,-10,-16,16,10,10,0,0,-5,5,0,-5,5,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,16,0,0,-16,16,-16],
  #[0,0,0,0,0,0,0,0,0,0,-16,0,0,16,-16,16],
  #[6,-2,-1,1,2,-6,-3,3,0,0,0,0,0,0,0,0],
  #[-6,2,1,-1,-2,6,3,-3,0,0,0,0,0,0,0,0],
  #[16,-10,-2,2,10,-16,-11,11,2,-2,0,2,-2,0,0,0],
  #[-16,10,2,-2,-10,16,11,-11,-2,2,0,-2,2,0,0,0],
  #[-14,0,16,-16,0,14,1,-1,5,-5,0,5,-5,0,0,0],
  #[14,0,-16,16,0,-14,-1,1,-5,5,0,-5,5,0,0,0],
  #[11,13,-6,-6,13,11,-12,-12,2,2,-4,2,2,-4,-2,-2],
  #[-2,-3,-11,-11,-3,-2,-10,-10,2,2,4,2,2,4,15,15],
  #[-1,-8,-3,-3,-8,-1,-12,-12,1,1,7,1,1,7,15,15],
  #[0,0,0,0,0,0,0,0,-8,8,20,8,-8,-20,-1,1],
  #[0,0,0,0,0,0,0,0,8,-8,-20,-8,8,20,1,-1],
  #[0,0,0,0,0,0,0,0,11,-11,-11,-11,11,11,11,-11],
  #[0,0,0,0,0,0,0,0,-11,11,11,11,-11,-11,-11,11]
]

private def active (r : Nat) (z : V) : Bool := masks[r-16]!.testBit (index z)
private def row (r : Nat) (z : V) : Int :=
  if r < 16 then (if index z = r then 1 else 0)
  else if r < 46 then (if active r z then -3 else 2)
  else (signedRows[r-46]!)[index z]!

private def terms : Array (Nat × Nat × Nat) := #[
  (46,46,43464),
  (47,47,35160),
  (48,48,35160),
  (49,49,195314),
  (50,50,195314),
  (1,26,29866940),
  (4,28,29866940),
  (1,41,29866940),
  (4,36,29866940),
  (51,51,874610),
  (52,52,874610),
  (16,27,1081717),
  (19,29,1081717),
  (16,42,1081717),
  (19,37,1081717),
  (53,53,353620),
  (54,54,8112),
  (55,55,203172),
  (30,40,15159015),
  (30,44,15159015),
  (34,43,15159015),
  (33,43,15159015),
  (15,31,10713588),
  (15,32,10713588),
  (14,38,10713588),
  (14,39,10713588),
  (56,56,37518),
  (57,57,37518),
  (21,31,996983),
  (18,32,996983),
  (21,38,996983),
  (18,39,996983),
  (16,33,7508935),
  (19,34,7508935),
  (16,44,7508935),
  (19,40,7508935),
  (58,58,227204),
  (14,27,15409142),
  (14,29,15409142),
  (15,42,15409142),
  (15,37,15409142),
  (15,27,11237518),
  (15,29,11237518),
  (14,42,11237518),
  (14,37,11237518),
  (59,59,71996),
  (60,60,71996),
  (13,33,13216532),
  (13,34,13216532),
  (10,44,13216532),
  (10,40,13216532),
  (30,33,3457155),
  (30,34,3457155),
  (43,44,3457155),
  (40,43,3457155),
  (61,61,105748),
  (62,62,105748),
  (63,63,475172),
  (3,26,4721096),
  (2,28,4721096),
  (3,41,4721096),
  (2,36,4721096),
  (22,31,1746346),
  (25,32,1746346),
  (22,38,1746346),
  (25,39,1746346),
  (17,26,63197),
  (20,28,63197),
  (17,41,63197),
  (20,36,63197),
  (6,27,12523656),
  (7,29,12523656),
  (6,42,12523656),
  (7,37,12523656),
  (64,64,37548),
  (65,65,74360),
  (66,66,209428),
  (10,22,1176420),
  (10,25,1176420),
  (13,22,1176420),
  (13,25,1176420),
  (67,67,151052),
  (68,68,151052),
  (69,69,56736),
  (70,70,56736),
  (3,31,33575556),
  (2,32,33575556),
  (3,38,33575556),
  (2,39,33575556),
  (7,26,8066312),
  (6,28,8066312),
  (7,41,8066312),
  (6,36,8066312),
  (71,71,101750),
  (72,72,101750),
  (8,30,5206856),
  (12,30,5206856),
  (11,43,5206856),
  (9,43,5206856),
  (73,73,6424),
  (74,74,6424),
  (75,75,166386),
  (76,76,166386),
  (25,26,123956),
  (22,28,123956),
  (25,41,123956),
  (22,36,123956),
  (0,27,21277091),
  (5,29,21277091),
  (0,42,21277091),
  (5,37,21277091),
  (14,26,352121),
  (14,28,352121),
  (15,41,352121),
  (15,36,352121),
  (77,77,320212),
  (78,78,335680),
  (79,79,50476),
  (24,26,2620811),
  (23,28,2620811),
  (24,41,2620811),
  (23,36,2620811),
  (18,27,873213),
  (21,29,873213),
  (18,42,873213),
  (21,37,873213),
  (80,80,5620),
  (81,81,5620),
  (82,82,28702),
  (83,83,28702)
]

private abbrev T := Fin 260
private def weight (t : T) : Nat := (terms[t.val/2]!).2.2
private def left (t : T) : Nat :=
  let e := terms[t.val/2]!
  if t.val%2=0 then e.1 else e.2.1
private def right (t : T) : Nat :=
  let e := terms[t.val/2]!
  if t.val%2=0 then e.2.1 else e.1

set_option maxRecDepth 20000 in
private theorem signCases : ∀ t : T, (left t < 46 ∧ right t < 46) ∨ left t = right t := by
  decide +kernel

private def chosenSet (r : Nat) : Finset V := Finset.univ.filter (fun z => active r z = true)

set_option maxRecDepth 20000 in
private theorem sets_independent : ∀ k : Fin 30, ∀ u ∈ chosenSet (16+k.val),
    ∀ v ∈ chosenSet (16+k.val), ¬adj u v := by decide +kernel

private def evalRow (w : V → ℝ) (r : Nat) : ℝ := ∑ i, (row r i : ℝ) * w i

private theorem eval_nonneg (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬adj x y) → (∑ x ∈ I, w x) ≤ 2/5)
    (r : Nat) (hr : r < 46) : 0 ≤ evalRow w r := by
  by_cases hi : r < 16
  · apply Finset.sum_nonneg
    intro i _
    by_cases hz : index i=r <;> simp [row, hi, hz, hw]
  · let k : Fin 30 := ⟨r-16, by omega⟩
    have eq : 16+k.val = r := by dsimp [k]; omega
    have small := hind _ (sets_independent k)
    rw [eq] at small
    have val (i : V) : (row r i : ℝ) * w i =
        2*w i - 5*(if active r i = true then w i else 0) := by
      cases h : active r i <;> simp [row,hi,hr,h] <;> ring
    have mass : (∑ i, if active r i = true then w i else 0) = ∑ i ∈ chosenSet r, w i := by
      simp only [chosenSet,Finset.sum_filter]
    unfold evalRow
    simp_rw [val]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hn, mass]
    linarith only [small]

private theorem product_nonneg (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬adj x y) → (∑ x ∈ I, w x) ≤ 2/5)
    (t : T) : 0 ≤ evalRow w (left t) * evalRow w (right t) := by
  rcases signCases t with h | h
  · exact mul_nonneg (eval_nonneg w hw hn hind _ h.1) (eval_nonneg w hw hn hind _ h.2)
  · rw [h]
    exact mul_self_nonneg _

private def scale : Int := 800000000
private def floorValue : Int := 197144756
private def coefficient (u v : V) : Int :=
  (if adj u v then scale else 0) - floorValue

set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem integer_table : ∀ u v : V, (∑ t : T,
    (weight t : Int) * row (left t) u * row (right t) v) ≤ coefficient u v := by
  decide +kernel

/-- Every nonnegative normalized Vega16 weighting whose independent sets have
mass ≤ 2/5 has ordered energy at least 197144756/800000000. -/
theorem ordered_density_lower (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬adj u v) → (∑ i ∈ I, w i) ≤ 2/5) :
    (197144756 : ℝ) ≤ 800000000 * energy w := by
  have entries (i j : V) : (∑ t : T, (weight t : ℝ) * (row (left t) i : ℝ) *
      (row (right t) j : ℝ)) ≤ (coefficient i j : ℝ) := by
    exact_mod_cast integer_table i j
  have signs (t : T) : 0 ≤ (weight t : ℝ) * evalRow w (left t) * evalRow w (right t) := by
    rw [mul_assoc]
    exact mul_nonneg (Nat.cast_nonneg _) (product_nonneg w hw hn hind t)
  have h := W160BilinearCone.nonneg_of_products
    (fun i j => (coefficient i j : ℝ)) (fun t i => (row (left t) i : ℝ))
    (fun t j => (row (right t) j : ℝ)) (fun t => (weight t : ℝ)) w w hw hw entries signs
  have single (i j : V) : (coefficient i j : ℝ) * w i * w j =
      (scale : ℝ) * (if adj i j then w i * w j else 0) - (floorValue : ℝ) * (w i * w j) := by
    by_cases a : adj i j <;> simp [coefficient, a] <;> ring
  have whole : (∑ i, ∑ j, (coefficient i j : ℝ) * w i * w j) =
      (scale : ℝ) * energy w - (floorValue : ℝ) * (∑ i, ∑ j, w i * w j) := by
    simp_rw [single]
    simp only [energy, Finset.sum_sub_distrib, Finset.mul_sum]
  have mass : (∑ i : V, ∑ j : V, w i * w j) = 1 := by
    simp only [← Finset.mul_sum, hn, mul_one]
  rw [whole, mass, mul_one] at h
  norm_num [scale, floorValue] at h
  linarith only [h]

/-- This is the strict density premise in both registered Vega16 children. -/
theorem registered_density (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬adj u v) → (∑ i ∈ I, w i) < 2/5) :
    4 < 25 * energy w := by
  have h := ordered_density_lower w hw hn (fun I hI => (hind I hI).le)
  linarith only [h]

end W160UniformDensity

#print axioms W160UniformDensity.ordered_density_lower
#print axioms W160UniformDensity.registered_density
