module
prelude
public import AdditiveGrid2048

@[expose] public section
namespace Erdos41.AdditiveUnit45Window
open AdditiveGrid2048

/-- Restrict the verified shifted 2^45 grid to its actual finite range. -/
theorem shifted (image : Nat → Nat)
    (inj : ∀i j,0<i → i≤2^45 → 0<j → j≤2^45 → image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,0<i ∧ i≤2^45 ∧ image i=x)) :
    ∃i,0<i ∧ i≤2^45 ∧ (i+17769884893)^3<image i := by
  have h := grid.offsetViolation 1 1 1 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) separates image
    (by simpa only [endpoints.1,endpoints.2.1,Nat.one_mul] using inj)
    (by simpa only [endpoints.1,endpoints.2.1,Nat.one_mul] using unique)
  simpa only [endpoints.1,endpoints.2.1,endpoints.2.2,Nat.one_mul] using h

theorem unit (image : Nat → Nat)
    (inj : ∀i j,0<i → i≤2^45 → 0<j → j≤2^45 → image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,0<i ∧ i≤2^45 ∧ image i=x)) :
    ∃i,0<i ∧ i≤2^45 ∧ i^3<image i := by
  obtain ⟨i,lo,hi,ex⟩ := shifted image inj unique
  exact ⟨i,lo,hi,Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_add_right _ _) 3) ex⟩

end Erdos41.AdditiveUnit45Window
#print axioms Erdos41.AdditiveUnit45Window.shifted
#print axioms Erdos41.AdditiveUnit45Window.unit
