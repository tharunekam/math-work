module

public import UnitDeadline88Upstream
public import LabelledUnit88Upstream
public import AdditiveUnit45Window

/-! The 2^45 additive grid for the original B₃ counting function and finite-prefix test. -/

@[expose] public section
namespace Erdos41.PrefixSearch

theorem no_unit_prefix_45 : ¬ Nonempty (Prefix (fun i => (i+1)^3) (2^45)) :=
  false_of_window 0 (2^45) (fun i => i^3) AdditiveUnit45Window.unit

theorem unit_deadline_false_45 : prefixExists (fun i => (i+1)^3) (2^45)=false := by
  cases eq : prefixExists (fun i => (i+1)^3) (2^45) with
  | false => rfl
  | true => exact (no_unit_prefix_45 ((prefixExists_spec _ _).mp eq)).elim

/-- Some shifted cube contains fewer positive sites than the unshifted index. -/
theorem counting_shifted_cube_45 (A : Set ℕ) (B : NtupleCondition A 3) (inf : A.Infinite) :
    ∃m : ℕ, 0<m ∧ m≤2^45 ∧ (A∩Set.Icc 1 ((m+17769884893)^3)).ncard<m := by
  classical
  let f := Nat.nth (·∈A)
  have up : StrictMono f := Nat.nth_strictMono inf
  let v (i : Fin (2^45)) := f i.val
  have inj : Function.Injective v := fun i j h => Fin.ext (up.injective h)
  have sites (i : Fin (2^45)) : v i∈A := Nat.nth_mem_of_infinite inf i.val
  obtain ⟨i,low,high⟩ := FiniteIndexedDeadline.locate 0 (2^45) (fun i => (i+17769884893)^3)
    AdditiveUnit45Window.shifted v (fun _ _ e => inj e) (indexed_unique A B v sites)
  have card := count_le_index A inf i.val ((i.val+1+17769884893)^3) high
  exact ⟨i.val+1,low,i.isLt,Nat.lt_succ_of_le card⟩

end Erdos41.PrefixSearch
#print axioms Erdos41.PrefixSearch.no_unit_prefix_45
#print axioms Erdos41.PrefixSearch.unit_deadline_false_45
#print axioms Erdos41.PrefixSearch.counting_shifted_cube_45
