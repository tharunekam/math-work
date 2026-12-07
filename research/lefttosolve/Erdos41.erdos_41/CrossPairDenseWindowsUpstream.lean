module
prelude
public import CrossPairAnchorCount
public import CrossPairCountingDirect

@[expose] public section
namespace Erdos41.CrossPairCountingDirect
open Filter Set CrossPairProgressions

/-- Arbitrary windows of pair sums with unbounded normalized cardinality
force the original counting liminf to vanish. The physical location of every
window and the choice of witnesses for its labels are unrestricted. -/
theorem dense_windows (A : Set ℕ) (B : NtupleCondition A 3) (infinite : A.Infinite)
    (rich : ∀K : ℕ,∃m y W : ℕ,∃s : ℕ→ℕ,
      K*(W+1)^2<m^3 ∧
      (∀i,i<m → InTwo (fun a => a∈A) (s i) ∧ y≤s i ∧ s i≤y+W) ∧
      (∀i j,i<m → j<m → s i=s j → i=j)) :
    atTop.liminf (fun N : ℕ => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 := by
  classical
  let f := Nat.nth (·∈A)
  have inc : StrictMono f := Nat.nth_strictMono infinite
  have ran : range f=A := Nat.range_nth_of_infinite infinite
  have sites (i : ℕ) : f i∈A := ran ▸ (show f i∈range f from ⟨i,rfl⟩)
  have listB : ListTripleBridge.Unique (fun a => a∈A) :=
    (list_B3_iff_upstream (fun a => a∈A)).mpr B
  apply zero_of_all_integer_bounds A
  intro p pp n
  have high (k : ℕ) : ∃j,k<j ∧ p*(j+1)^3<f j := by
    by_contra! bounded
    let D := max p (f k)
    have deadline (i : ℕ) : f i≤D*(i+1)^3 := by
      by_cases late : k<i
      · exact (bounded i late).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
      · have le : f i≤D := (inc.monotone (by omega : i≤k)).trans (le_max_right _ _)
        exact le.trans (Nat.le_mul_of_pos_right _ (by positivity))
    obtain ⟨m,y,W,s,tall,pairs,distinct⟩ := rich (343*D)
    have cap := CrossPairAnchorCount.cubic listB D f sites (fun _ _ h => inc.injective h)
      deadline m y W s pairs distinct
    omega
  exact (by simpa only [Nat.one_mul] using CountingPriceBridge.counts A infinite p 1 pp
    (fun m => by simpa only [Nat.one_mul] using high m) n)

end Erdos41.CrossPairCountingDirect
#print axioms Erdos41.CrossPairCountingDirect.dense_windows
