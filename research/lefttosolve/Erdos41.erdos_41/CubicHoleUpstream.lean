module

public import StructuralUpstream
public import CubicHoleLowerDensity
public import CubicHeightExcess

@[expose] public section
namespace Erdos41.CubicHoleUpstream

/-- The number of starting cube-root indices giving empty runs through T
is at least a fixed positive fraction of T, for every upstream B₃ set. -/
theorem positive_lower_density (A : Set ℕ) (hA : NtupleCondition A 3) {h T : ℕ}
    (hp : 0<h) (late : 2*CubicHoleMultiplicative.factor h≤T) :
    ∃S : Finset ℕ,S⊆Finset.Icc 1 T ∧
      (∀k∈S,∀x∈A,k^3≤x → (k+h)^3≤x) ∧
      T≤(2*CubicHoleMultiplicative.factor h*CubicDeletionBox.cost h)*S.card := by
  classical
  let P := fun x : ℕ => x∈A
  have unique : ListTripleBridge.Unique P := (list_B3_iff_upstream P).2 hA
  let xs := CubicHoleLowerDensity.upTo P h T
  have nd : xs.Nodup := CubicDeletionBox.pick_nodup _ List.nodup_range
  refine ⟨xs.toFinset,?_,?_,?_⟩
  · intro k hk
    have bounds := CubicHoleLowerDensity.prefix_mem.mp (List.mem_toFinset.mp hk)
    exact Finset.mem_Icc.mpr ⟨bounds.1,bounds.2.1⟩
  · intro k hk
    exact (CubicHoleLowerDensity.prefix_mem.mp (List.mem_toFinset.mp hk)).2.2
  · rw [List.toFinset_card_of_nodup nd]
    exact CubicHoleLowerDensity.lower_density P unique hp late

/-- Any increasing enumeration of an upstream B₃ set has macroscopic
excess of its floor cube-root heights on intervals at every integer slope. -/
theorem height_excess (f : ℕ → ℕ) (inc : StrictMono f) (hA : NtupleCondition (Set.range f) 3) (L : ℕ) :
    ∃q,0<q ∧ ∀N,∃i j,N≤j ∧ i≤j ∧
      j<q*(CubicHeightExcess.height (f j)-(CubicHeightExcess.height (f i)+(j-i)*L)) := by
  let P := fun x : ℕ => ∃i,f i=x
  have unique : ListTripleBridge.Unique P := (list_B3_iff_upstream P).2 hA
  exact CubicHeightExcess.macroscopic f (fun _ _ lt => inc lt) unique L

end Erdos41.CubicHoleUpstream
#print axioms Erdos41.CubicHoleUpstream.positive_lower_density
#print axioms Erdos41.CubicHoleUpstream.height_excess
