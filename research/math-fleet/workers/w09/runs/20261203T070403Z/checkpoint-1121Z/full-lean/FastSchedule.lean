import ActivePartitions

namespace MO121687.FiniteGrid
open MO121687.TopBox

/-- A list fold for the finite adjacent-ratio tests. -/
def sliceTest (n s g a h : ℕ) (r : Array ℕ) : Bool :=
  (List.range h).all (fun j => decide (0<MO121687.TopBox.weight r j)) &&
    (List.range (h-1)).all fun j =>
      let i := a+j
      decide (g-i≤n-s → MO121687.TopBox.weight r (j+1)*((i+1)*(n-s-(g-i)+1)) ≤
        MO121687.TopBox.weight r j*((s-i)*(g-i)))

theorem sliceTest_true {n s g a h : ℕ} {r : Array ℕ} :
    sliceTest n s g a h r=true ↔ SliceOK n s g a h r := by
  simp only [sliceTest,SliceOK,Bool.and_eq_true,List.all_eq_true,List.mem_range,Finset.mem_range,decide_eq_true_eq]

def testSegment (g k : ℕ) (seg : Segment) : Bool :=
  let r := recordAt g seg.idx
  let L := seg.low
  let H := seg.high
  let b := 2*k-2
  decide (seg.idx<(recordsFor g).size ∧ r.g=g ∧ L≤H ∧ k≤L ∧ b≤L ∧
    0<r.h ∧ 0<r.w ∧ r.a+r.h≤g+1 ∧ r.c+r.w≤g+1 ∧
    r.a≤g-k ∧ r.c≤g-(H-b) ∧ (min g (H-k)<r.a+r.h ∨ r.capU<r.a+r.h) ∧
    (min g b<r.c+r.w ∨ r.capV<r.c+r.w)) &&
    (r.pointwise || (sliceTest L (L-k) g r.a r.h r.us && sliceTest H b g r.c r.w r.vs))

theorem testSegment_eq (g k : ℕ) (seg : Segment) : testSegment g k seg=segmentOK g k seg := by
  apply Bool.eq_iff_iff.mpr
  cases h : (recordAt g seg.idx).pointwise <;>
    simp [testSegment,segmentOK,h,sliceTest_true,and_assoc]

def testPacked (g k hi : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => decide (hi<lo)
  | fuel+1, lo, code =>
    if hi<lo then true else
    let d := code%8192-1
    let idx := d/256
    let upper := d%256
    decide (code%8192≠0 ∧ Active g idx) && testSegment g k ⟨idx,lo,upper⟩ &&
      testPacked g k hi fuel (upper+1) (code/8192)

theorem testPacked_eq (g k hi fuel lo code : ℕ) :
    testPacked g k hi fuel lo code=checkPacked g k hi fuel lo code := by
  induction fuel generalizing lo code with
  | zero => rfl
  | succ fuel ih => simp only [testPacked,checkPacked,testSegment_eq,ih]

def testRow (g k : ℕ) : Bool :=
  if activeHigh g k<lowerDim g k then true else
    testPacked g k (activeHigh g k) 13 (lowerDim g k) ((packedFor g)[k]?.getD 0)

def testChunk (g j : ℕ) := (List.range 4).all fun t =>
  if 4*j+t<115 then testRow g (4*j+t) else true

theorem testChunk_eq (g j : ℕ) : testChunk g j=activeChunk g j := by
  simp only [testChunk,activeChunk,testRow,rowOK,testPacked_eq]

end MO121687.FiniteGrid
