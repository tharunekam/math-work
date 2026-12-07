module
prelude
public import ListTripleBridge
public import Init.ByCases
public import Init.Data.List.Range
public import Init.Data.List.Nat.Range
public import Init.Data.List.Pairwise

@[expose] public section
namespace Erdos41.DisjointPairTranslations
open ListTripleBridge

private theorem three {P : Nat → Prop} {i j k : Nat} (hi : P i) (hj : P j) (hk : P k) :
    ∀ x∈[i,j,k],P x := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

/-- Distinct edges of a vertex-disjoint ordinary matching have disjoint translates
by the entire original row, including sites outside the matching. -/
theorem separate {P : Nat → Prop} (B : Unique P) {i j k l x y : Nat}
    (hi : P i) (hj : P j) (hk : P k) (hl : P l) (hx : P x) (hy : P y)
    (ij : i≠j) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) :
    i+j+x≠k+l+y := by
  intro equal
  have perm := B [i,j,x] [k,l,y] (three hi hj hx) (three hk hl hy) rfl rfl
    (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have ihit := perm.mem_iff.mp (show i∈[i,j,x] from .head _)
  have jhit := perm.mem_iff.mp (show j∈[i,j,x] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ihit jhit
  omega

/-- The sum of a selected matched edge plus an original site determines both records. -/
theorem recover {P : Nat → Prop} (B : Unique P) {ι : Type} (low high : ι → Nat)
    (old : ∀ i,P (low i) ∧ P (high i)) (distinct : ∀ i,low i≠high i)
    (apart : ∀ i j,i≠j → low i≠low j ∧ low i≠high j ∧ high i≠low j ∧ high i≠high j)
    {i j : ι} {x y : Nat} (hx : P x) (hy : P y)
    (eq : low i+high i+x=low j+high j+y) : i=j ∧ x=y := by
  by_cases same : i=j
  · subst j
    exact ⟨rfl,by omega⟩
  · obtain ⟨ll,lh,hl,hh⟩ := apart i j same
    exact False.elim (separate B (old i).1 (old i).2 (old j).1 (old j).2 hx hy
      (distinct i) ll lh hl hh eq)

/-- Count any distinct finite family of these records with a common pair-sum range.
The offset is removed before comparison with the finite interval of possible outputs. -/
theorem packing {P : Nat → Prop} (B : Unique P) {ι : Type} (low high : ι → Nat)
    (old : ∀ i,P (low i) ∧ P (high i)) (distinct : ∀ i,low i≠high i)
    (apart : ∀ i j,i≠j → low i≠low j ∧ low i≠high j ∧ high i≠low j ∧ high i≠high j)
    (records : List (ι × Nat)) (unique : records.Nodup) (base width X : Nat)
    (within : ∀ r∈records,P r.2 ∧ 0<r.2 ∧ r.2≤X ∧ base≤low r.1+high r.1 ∧
      low r.1+high r.1≤base+width) : records.length≤width+X := by
  let code (r : ι × Nat) := low r.1+high r.1+r.2-(base+1)
  have ns : (records.map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ unique
    intro r s hr hs ne same
    obtain ⟨pr,positiveR,_,lowerR,_⟩ := within r hr
    obtain ⟨ps,positiveS,_,lowerS,_⟩ := within s hs
    change low r.1+high r.1+r.2-(base+1)=low s.1+high s.1+s.2-(base+1) at same
    obtain ⟨eqI,eqX⟩ := recover B low high old distinct apart pr ps
      (by omega : low r.1+high r.1+r.2=low s.1+high s.1+s.2)
    exact ne (Prod.ext eqI eqX)
  have cover : records.map code ⊆ List.range (width+X) := by
    intro z hz
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    obtain ⟨_,positive,upper,lower,cap⟩ := within r hr
    apply List.mem_range.mpr
    dsimp only [code]
    omega
  simpa only [List.length_map,List.length_range] using ns.length_le_of_subset cover

end Erdos41.DisjointPairTranslations
#print axioms Erdos41.DisjointPairTranslations.separate
#print axioms Erdos41.DisjointPairTranslations.recover
#print axioms Erdos41.DisjointPairTranslations.packing
