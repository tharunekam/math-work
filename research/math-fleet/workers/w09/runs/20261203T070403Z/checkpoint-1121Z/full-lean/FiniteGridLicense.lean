import CoreBox
import FiniteGridRecords

namespace MO121687.FiniteGrid
open MO121687.TopBox

/-- Geometric support and ratio conditions on a reference rectangle. -/
structure License (n k g : ℕ) (r : Record) : Prop where
  group : r.g=g
  hpos : 0<r.h
  wpos : 0<r.w
  htop : r.a+r.h≤g+1
  wtop : r.c+r.w≤g+1
  lowU : r.a≤g-k
  lowV : r.c≤g-(n-(2*k-2))
  highU : min g (n-k)<r.a+r.h ∨ r.capU<r.a+r.h
  highV : min g (2*k-2)<r.c+r.w ∨ r.capV<r.c+r.w
  ratio : r.pointwise=false →
    SliceOK n (n-k) g r.a r.h r.us ∧ SliceOK n (2*k-2) g r.c r.w r.vs

structure Segment where
  idx : ℕ
  low : ℕ
  high : ℕ
  deriving Inhabited

/-- Every geometry or ratio test is made at the extremal endpoint where
the condition is weakest throughout the recorded dimension interval. -/
def segmentOK (g k : ℕ) (seg : Segment) : Bool :=
  let r := recordAt g seg.idx
  let L := seg.low
  let H := seg.high
  let b := 2*k-2
  decide (seg.idx<(recordsFor g).size ∧ r.g=g ∧ L≤H ∧ k≤L ∧ b≤L ∧
    0<r.h ∧ 0<r.w ∧ r.a+r.h≤g+1 ∧ r.c+r.w≤g+1 ∧
    r.a≤g-k ∧ r.c≤g-(H-b) ∧ (min g (H-k)<r.a+r.h ∨ r.capU<r.a+r.h) ∧
    (min g b<r.c+r.w ∨ r.capV<r.c+r.w) ∧
    (r.pointwise=false → SliceOK L (L-k) g r.a r.h r.us ∧ SliceOK H b g r.c r.w r.vs))

theorem license_of_segment (g k n : ℕ) (seg : Segment) (h : segmentOK g k seg=true)
    (hl : seg.low≤n) (hh : n≤seg.high) : seg.idx<(recordsFor g).size ∧
      License n k g (recordAt g seg.idx) := by
  let r := recordAt g seg.idx
  have HS := of_decide_eq_true h
  obtain ⟨hidx,hg,_,hk,hb,hhp,hwp,hg₁,hg₂,hl₁,hl₂,hu₁,hu₂,hr⟩ := HS
  refine ⟨hidx,hg,hhp,hwp,hg₁,hg₂,hl₁,?_,?_,hu₂,?_⟩
  · exact hl₂.trans (Nat.sub_le_sub_left (Nat.sub_le_sub_right hh _) _)
  · rcases hu₁ with H|H
    · exact Or.inl ((min_le_min_left _ (Nat.sub_le_sub_right hh k)).trans_lt H)
    · exact Or.inr H
  · intro hfalse
    obtain ⟨hu,hv⟩ := hr hfalse
    exact ⟨sliceU_interval hl hk hu,sliceV_interval hh (hb.trans hl) hv⟩

def lowerDim (g k : ℕ) := max 5 (max (2*k-1) (min 40 (g+2)))
def upperDim (k : ℕ) := min 228 ((34*k+2)/3)

/-- Verifier for the ordered dimension intervals at fixed group and k=n-s. -/
def checkSegments (g k hi : ℕ) : ℕ → List Segment → Bool
  | lo, [] => decide (hi<lo)
  | lo, seg::rest => decide (seg.low=lo) && segmentOK g k seg &&
    checkSegments g k hi (seg.high+1) rest

theorem selected_of_check (g k hi : ℕ) (segs : List Segment) (lo n : ℕ)
    (hc : checkSegments g k hi lo segs=true) (hlo : lo≤n) (hhi : n≤hi) :
    ∃ i<(recordsFor g).size, License n k g (recordAt g i) := by
  induction segs generalizing lo with
  | nil => have h : hi<lo := of_decide_eq_true hc; omega
  | cons seg rest ih =>
    simp only [checkSegments,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hlo',hs⟩,ht⟩ := hc
    by_cases hn : n≤seg.high
    · exact ⟨seg.idx,license_of_segment g k n seg hs (hlo' ▸ hlo) hn⟩
    · exact ih (seg.high+1) ht (by omega)

theorem dimension_bounds (n g s : ℕ) (hn : 5≤n) (hn' : n≤228) (hg : 2≤g) (hg' : g<40)
    (hgn : g≤n) (hcut : n<40 → 2≤n-g) (hs : s<n)
    (hb : 2*(n-1-s)<n) (hdense : 34*(s-1)<31*(n-1)) :
    0<n-s ∧ n-s<115 ∧ lowerDim g (n-s)≤n ∧ n≤upperDim (n-s) := by
  dsimp [lowerDim,upperDim]
  omega

#print axioms selected_of_check
end MO121687.FiniteGrid
