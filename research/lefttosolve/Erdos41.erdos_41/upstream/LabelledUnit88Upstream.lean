module

public import StructuralUpstream
public import FiniteIndexedViolation
public import RoundedUnitGrid

/-! A cubic violation for an injective finite labelling of an upstream B₃ set. -/

@[expose] public section
namespace Erdos41.PrefixSearch
open Set

/-- The list triple condition for every range contained in an upstream
multiset B₃ set. The index type and the labelling can be arbitrary. -/
theorem indexed_unique {ι : Type} (A : Set ℕ) (B : NtupleCondition A 3)
    (v : ι → ℕ) (sites : ∀i,v i∈A) :
    ListTripleBridge.Unique (fun x => ∃i,v i=x) := by
  have whole : ListTripleBridge.Unique (fun x => x∈A) :=
    (list_B3_iff_upstream (fun x => x∈A)).mpr B
  have included (x : ℕ) (hx : ∃i,v i=x) : x∈A := by
    obtain ⟨i,rfl⟩ := hx
    exact sites i
  intro l r hl hr
  exact whole l r (fun x hx => included x (hl x hx)) (fun x hx => included x (hr x hx))

/-- Every injective labelling of 2^88 sites in a B₃ set has a cubic
violation strictly past one-based index 2^69. No ordering hypothesis
on the labels is needed. -/
theorem labelled_unit_violation_88 (A : Set ℕ) (B : NtupleCondition A 3)
    (v : Fin (2^88) → ℕ) (inj : Function.Injective v) (sites : ∀i,v i∈A) :
    ∃i : Fin (2^88), 2^69 < i.val+1 ∧ (i.val+1)^3<v i := by
  exact FiniteIndexedDeadline.locate (2^69) (2^88) (fun i => i^3) RoundedUnitGrid.explicit
    v (fun _ _ e => inj e) (indexed_unique A B v sites)

/-- A strict gap below the zero-based enumeration bounds the original
positive counting function by its zero-based index. -/
theorem count_le_index (A : Set ℕ) (inf : A.Infinite) (i N : ℕ)
    (outside : N<Nat.nth (·∈A) i) : (A∩Set.Icc 1 N).ncard ≤ i := by
  classical
  let f := Nat.nth (·∈A)
  have up : StrictMono f := Nat.nth_strictMono inf
  have cover : A ∩ Set.Icc 1 N ⊆ Set.range (fun k : Fin i => f k.val) := by
    rintro x ⟨hx,band⟩
    have hr : Set.range f = A := Nat.range_nth_of_infinite inf
    have hxrange : x ∈ Set.range f := hr.symm ▸ hx
    obtain ⟨j,rfl⟩ := hxrange
    exact ⟨⟨j,up.lt_iff_lt.mp (lt_of_le_of_lt band.2 outside)⟩,rfl⟩
  have small := Set.ncard_le_ncard cover (Set.finite_range _)
  have fi : Function.Injective (fun k : Fin i => f k.val) := fun x y e => Fin.ext (up.injective e)
  rw [Set.ncard_range_of_injective fi] at small
  simpa using small

/-- A local violating rank produces a shortfall for the original
positive counting function at the specified integer threshold. -/
theorem counting_of_window (lo top : ℕ) (bound : ℕ → ℕ)
    (violation : ∀a : ℕ → ℕ,
      (∀i j,lo < i → i≤top → lo<j → j≤top → a i=a j → i=j) →
      ListTripleBridge.Unique (fun x => ∃i,lo < i ∧ i≤top ∧ a i=x) →
      ∃i,lo < i ∧ i≤top ∧ bound i<a i)
    (A : Set ℕ) (B : NtupleCondition A 3) (inf : A.Infinite) :
    ∃m : ℕ, lo<m ∧ m≤top ∧ (A∩Set.Icc 1 (bound m)).ncard<m := by
  classical
  let f := Nat.nth (·∈A)
  have up : StrictMono f := Nat.nth_strictMono inf
  let v (i : Fin top) := f i.val
  have inj : Function.Injective v := fun i j h => Fin.ext (up.injective h)
  have sites (i : Fin top) : v i∈A := Nat.nth_mem_of_infinite inf i.val
  obtain ⟨i,low,high⟩ := FiniteIndexedDeadline.locate lo top bound violation v
    (fun _ _ e => inj e) (indexed_unique A B v sites)
  have card := count_le_index A inf i.val (bound (i.val+1)) high
  exact ⟨i.val+1,low,i.isLt,Nat.lt_succ_of_le card⟩

/-- In the original positive counting convention, some cube in this
finite universal window contains fewer sites than its cube root. -/
theorem counting_cube_window_88 (A : Set ℕ) (B : NtupleCondition A 3) (inf : A.Infinite) :
    ∃m : ℕ, 2^69<m ∧ m≤2^88 ∧ (A∩Set.Icc 1 (m^3)).ncard<m :=
  counting_of_window (2^69) (2^88) (fun m => m^3) RoundedUnitGrid.explicit A B inf

end Erdos41.PrefixSearch
#print axioms Erdos41.PrefixSearch.indexed_unique
#print axioms Erdos41.PrefixSearch.labelled_unit_violation_88
#print axioms Erdos41.PrefixSearch.count_le_index
#print axioms Erdos41.PrefixSearch.counting_of_window
#print axioms Erdos41.PrefixSearch.counting_cube_window_88
