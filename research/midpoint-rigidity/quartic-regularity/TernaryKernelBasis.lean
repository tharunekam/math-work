import TernaryScalarObstructions

/-! A sparse rational left inverse for the ternary harmonic symbol modulo its
two null directions. The 28 independent functionals each combine at most four
monomial coefficients. Each identity is checked on all 30 source columns. -/

namespace TernaryScalarObstructions

private abbrev Witness := Nat × Int × List (Nat × Int)

/-- A witness (k,s,L) asserts (L P_C)(v)=s(v_k+j_k v_21).
Rows have the same monomial codes as the symbol in the imported file.
The table is grouped by connected components of its nonzero entries. -/
private def witnesses : List Witness := [
  -- 0, 3, 11, 16
  (0, 3, [(20,-1)]),
  (3, 18, [(20,2), (12,-8), (41,7)]),
  (11, 36, [(20,4), (12,-10), (41,11)]),
  (16, 36, [(20,-2), (12,20), (4,18), (41,-13)]),
  -- 1, 6, 10, 13
  (1, 1, [(45,1)]),
  (6, 36, [(16,1), (8,3), (45,-2), (29,6)]),
  (10, 12, [(16,1), (45,16)]),
  (13, 72, [(16,5), (8,15), (45,-10), (29,-6)]),
  -- 2, 7, 14, 20, 23
  (2, 1, [(70,-1)]),
  (7, 7, [(70,1), (62,1), (54,4)]),
  (14, 28, [(70,5), (62,5), (54,13)]),
  (20, 2, [(15,1), (70,-10)]),
  (23, 14, [(28,-7), (70,10), (62,10), (54,40)]),
  -- 4, 12, 17, 26
  (4, 2, [(40,-1)]),
  (12, 14, [(40,-7), (66,1)]),
  (17, 10, [(11,1), (40,6), (58,5)]),
  (26, 14, [(11,1), (3,4), (40,6), (32,-1)]),
  -- 5, 18, 22, 27
  (5, 7, [(10,-1)]),
  (18, 14, [(10,1), (2,1), (31,1)]),
  (22, 28, [(10,-6), (65,7)]),
  (27, 28, [(10,-2), (2,6), (31,-1), (65,7)]),
  -- 8, 15, 24
  (8, 16, [(6,1), (35,2), (53,2)]),
  (15, 42, [(6,5), (35,5), (27,1)]),
  (24, 56, [(6,-1), (35,6), (27,4)]),
  -- 9, 25
  (9, 5, [(5,-2), (52,1)]),
  (25, 2, [(5,-1)]),
  -- 19, 28
  (19, 10, [(1,4), (56,1)]),
  (28, 2, [(1,1)])]

/-- Read a coordinate of a sparse symmetric jet in canonical basis order. -/
private def coordinate (v : Jet) (e : Nat × Nat × Nat × Nat × Int) : Int :=
  let (a,b,c,r,_) := e
  v.foldl (fun z (d,h,i,l,w) => if (a,b,c,r) == (d,h,i,l) then z+w else z) 0

/-- Sparse nonzero monomial coefficients of P_C on each unit jet. -/
private def imageColumns : Array (List (Nat × Int)) := #[
  [(20,-3), (12,1), (41,2)],
  [(16,-16), (8,6), (45,1), (37,5)],
  [(15,-10), (7,6), (36,4), (70,-1), (62,1)],
  [(12,-11), (4,5), (41,-10), (33,8)],
  [(11,-18), (3,10), (40,-2), (32,10), (66,-14), (58,6)],
  [(10,-7), (2,5), (31,2), (65,-6), (57,6)],
  [(8,2), (37,-11), (29,5)],
  [(7,4), (36,-14), (28,10), (62,-13), (54,5)],
  [(6,2), (35,-3), (27,5), (61,-18), (53,10)],
  [(60,-5), (52,5)],
  [(16,12), (8,-4), (37,2)],
  [(12,14), (4,-4), (41,16)],
  [(11,20), (3,-4), (32,4), (66,14), (58,-4)],
  [(8,4), (37,20), (29,-2)],
  [(7,12), (36,28), (62,16), (54,-4)],
  [(6,8), (27,2), (61,24), (53,-4)],
  [(4,2), (33,4)],
  [(3,4), (32,16), (58,2)],
  [(2,2), (31,12), (57,12)],
  [(56,10)],
  [(15,2), (7,-4), (36,2)],
  [(11,-6), (3,-4), (40,6)],
  [(2,-4), (31,4), (65,4), (57,-4)],
  [(7,-6), (28,-2)],
  [(6,-8), (35,8), (61,-4), (53,-4)],
  [(5,-2), (26,2), (60,4), (52,-4)],
  [(3,2), (32,-6)],
  [(2,4), (31,-4), (57,-8)],
  [(1,2), (30,2), (56,-8)],
  []]

private def valueAt (p : List (Nat × Int)) (r : Nat) : Int :=
  p.foldl (fun z (i,c) => if i == r then z+c else z) 0

/-- Sum the sparse table as a dense vector. The 75 entries include all 45
ternary monomial rows and the unused slots in the base-five encoding. -/
private def dense (p : List (Nat × Int)) : Array Int :=
  p.foldl (fun a (i,c) => a.set! i (a[i]! + c)) (Array.replicate 75 0)

private def checkImages (start : Nat) : Bool :=
  (List.range 3).all fun d =>
    let i := start + d
    symbol harmonic [basis[i]!] == dense imageColumns[i]!

private def checkWitness (q : Nat) : Bool := Id.run do
  let (k,s,w) := witnesses[q]!
  if s ≤ 0 || !(w.all fun (r,_) => r < 75) then return false
  let coeff := coordinate j basis[k]!
  return (List.range 30).all fun i =>
    let active : Int := if i == k then 1 else 0
    let free : Int := if i == 21 then coeff else 0
    let z := w.foldl (fun z (r,c) => z + c*valueAt imageColumns[i]! r) 0
    z == s*(active+free)

private def covered : Bool := Id.run do
  let b := basis.toArray
  if b.size != 30 || imageColumns.size != 30 then return false
  if coordinate j b[21]! != -1 || coordinate j b[29]! != 0 ||
     coordinate n b[21]! != 0 || coordinate n b[29]! != 1 then return false
  let ks := witnesses.map (·.1)
  let needed := (List.range 30).filter fun k => k != 21 && k != 29
  return ks.length == 28 && needed.all (ks.contains ·)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem allCovered : covered = true := by decide +kernel

private theorem im0 : checkImages 0 = true := by decide +kernel
private theorem im3 : checkImages 3 = true := by decide +kernel
private theorem im6 : checkImages 6 = true := by decide +kernel
private theorem im9 : checkImages 9 = true := by decide +kernel
private theorem im12 : checkImages 12 = true := by decide +kernel
private theorem im15 : checkImages 15 = true := by decide +kernel
private theorem im18 : checkImages 18 = true := by decide +kernel
private theorem im21 : checkImages 21 = true := by decide +kernel
private theorem im24 : checkImages 24 = true := by decide +kernel
private theorem im27 : checkImages 27 = true := by decide +kernel

/-- Ten disjoint batches, three actual basis columns in each. -/
private def allImages : Prop :=
    checkImages 0 = true ∧
    checkImages 3 = true ∧
    checkImages 6 = true ∧
    checkImages 9 = true ∧
    checkImages 12 = true ∧
    checkImages 15 = true ∧
    checkImages 18 = true ∧
    checkImages 21 = true ∧
    checkImages 24 = true ∧
    checkImages 27 = true
private theorem allImagesVerified : allImages :=
  ⟨im0, im3, im6, im9, im12, im15, im18, im21, im24, im27⟩

private theorem w0 : checkWitness 0 = true := by decide +kernel
private theorem w1 : checkWitness 1 = true := by decide +kernel
private theorem w2 : checkWitness 2 = true := by decide +kernel
private theorem w3 : checkWitness 3 = true := by decide +kernel

/-- Every quotient coordinate in component 1. -/
private def block0 : Prop :=
    checkWitness 0 = true ∧
    checkWitness 1 = true ∧
    checkWitness 2 = true ∧
    checkWitness 3 = true
private theorem block0Verified : block0 :=
  ⟨w0, w1, w2, w3⟩

private theorem w4 : checkWitness 4 = true := by decide +kernel
private theorem w5 : checkWitness 5 = true := by decide +kernel
private theorem w6 : checkWitness 6 = true := by decide +kernel
private theorem w7 : checkWitness 7 = true := by decide +kernel

/-- Every quotient coordinate in component 2. -/
private def block1 : Prop :=
    checkWitness 4 = true ∧
    checkWitness 5 = true ∧
    checkWitness 6 = true ∧
    checkWitness 7 = true
private theorem block1Verified : block1 :=
  ⟨w4, w5, w6, w7⟩

private theorem w8 : checkWitness 8 = true := by decide +kernel
private theorem w9 : checkWitness 9 = true := by decide +kernel
private theorem w10 : checkWitness 10 = true := by decide +kernel
private theorem w11 : checkWitness 11 = true := by decide +kernel
private theorem w12 : checkWitness 12 = true := by decide +kernel

/-- Every quotient coordinate in component 3. -/
private def block2 : Prop :=
    checkWitness 8 = true ∧
    checkWitness 9 = true ∧
    checkWitness 10 = true ∧
    checkWitness 11 = true ∧
    checkWitness 12 = true
private theorem block2Verified : block2 :=
  ⟨w8, w9, w10, w11, w12⟩

private theorem w13 : checkWitness 13 = true := by decide +kernel
private theorem w14 : checkWitness 14 = true := by decide +kernel
private theorem w15 : checkWitness 15 = true := by decide +kernel
private theorem w16 : checkWitness 16 = true := by decide +kernel

/-- Every quotient coordinate in component 4. -/
private def block3 : Prop :=
    checkWitness 13 = true ∧
    checkWitness 14 = true ∧
    checkWitness 15 = true ∧
    checkWitness 16 = true
private theorem block3Verified : block3 :=
  ⟨w13, w14, w15, w16⟩

private theorem w17 : checkWitness 17 = true := by decide +kernel
private theorem w18 : checkWitness 18 = true := by decide +kernel
private theorem w19 : checkWitness 19 = true := by decide +kernel
private theorem w20 : checkWitness 20 = true := by decide +kernel

/-- Every quotient coordinate in component 5. -/
private def block4 : Prop :=
    checkWitness 17 = true ∧
    checkWitness 18 = true ∧
    checkWitness 19 = true ∧
    checkWitness 20 = true
private theorem block4Verified : block4 :=
  ⟨w17, w18, w19, w20⟩

private theorem w21 : checkWitness 21 = true := by decide +kernel
private theorem w22 : checkWitness 22 = true := by decide +kernel
private theorem w23 : checkWitness 23 = true := by decide +kernel

/-- Every quotient coordinate in component 6. -/
private def block5 : Prop :=
    checkWitness 21 = true ∧
    checkWitness 22 = true ∧
    checkWitness 23 = true
private theorem block5Verified : block5 :=
  ⟨w21, w22, w23⟩

private theorem w24 : checkWitness 24 = true := by decide +kernel
private theorem w25 : checkWitness 25 = true := by decide +kernel

/-- Every quotient coordinate in component 7. -/
private def block6 : Prop :=
    checkWitness 24 = true ∧
    checkWitness 25 = true
private theorem block6Verified : block6 :=
  ⟨w24, w25⟩

private theorem w26 : checkWitness 26 = true := by decide +kernel
private theorem w27 : checkWitness 27 = true := by decide +kernel

/-- Every quotient coordinate in component 8. -/
private def block7 : Prop :=
    checkWitness 26 = true ∧
    checkWitness 27 = true
private theorem block7Verified : block7 :=
  ⟨w26, w27⟩

/-- Each source column image equals its displayed sparse vector. For every
k other than 21 and 29 the accompanying scaled left-inverse row enforces
v_k=−j_k v_21 on the kernel. Consequently v=−v_21 j+v_29 n. -/
theorem harmonic_quotient_left_inverse :
    covered = true ∧ allImages ∧ block0 ∧ block1 ∧ block2 ∧ block3 ∧
    block4 ∧ block5 ∧ block6 ∧ block7 :=
  ⟨allCovered, allImagesVerified, block0Verified, block1Verified, block2Verified,
   block3Verified, block4Verified, block5Verified, block6Verified, block7Verified⟩

end TernaryScalarObstructions
