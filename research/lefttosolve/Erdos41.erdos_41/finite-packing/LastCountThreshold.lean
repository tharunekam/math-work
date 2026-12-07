module
prelude
public import Init.Omega
public import Init.RCases
public import Init.Data.Nat.MinMax

@[expose] public section
namespace Erdos41.LastCountThreshold

/-- The position immediately before the next positive site closes each
constant-count interval. Positions start at zero, and the count includes
all positive sites through the specified position. -/
structure Inverse (count last : Nat → Nat) : Prop where
  mono : ∀x y, x≤y → count x≤count y
  exactAt : ∀i, count (last i)=i
  nextAt : ∀x, x≤last (count x)

/-- A physical threshold at any point can be tested at the end of the
same constant-count interval without changing its integer numerator. -/
theorem exists_iff {count last : Nat → Nat} (inv : Inverse count last)
    (P : Nat → Nat → Prop) (up : ∀i x y, x≤y → P i x → P i y) (L : Nat) :
    (∃N, L≤N ∧ P (count N) N) ↔ (∃i, L≤last i ∧ P i (last i)) := by
  constructor
  · intro h
    obtain ⟨N,lo,test⟩ := h
    exact ⟨count N,Nat.le_trans lo (inv.nextAt N),up _ _ _ (inv.nextAt N) test⟩
  · intro h
    obtain ⟨i,lo,test⟩ := h
    exact ⟨last i,lo,by simpa only [inv.exactAt i] using test⟩

/-- Finite windows can cap each endpoint at the given physical upper
bound. A threshold test decreases when the count increases. -/
theorem window_iff {count last : Nat → Nat} (inv : Inverse count last)
    (P : Nat → Nat → Prop) (up : ∀i x y, x≤y → P i x → P i y)
    (down : ∀i j x, i≤j → P j x → P i x) (L U : Nat) :
    (∃N, L≤N ∧ N≤U ∧ P (count N) N) ↔
    (∃i, L≤min U (last i) ∧ P i (min U (last i))) := by
  constructor
  · intro h
    obtain ⟨N,lo,hi,test⟩ := h
    have wider : N≤min U (last (count N)) := Nat.le_min.mpr ⟨hi,inv.nextAt N⟩
    exact ⟨count N,Nat.le_trans lo wider,up _ _ _ wider test⟩
  · intro h
    obtain ⟨i,lo,test⟩ := h
    have hi := inv.mono _ _ (Nat.min_le_right U (last i))
    rw [inv.exactAt] at hi
    exact ⟨min U (last i),lo,Nat.min_le_left _ _,down _ _ _ hi test⟩

/-- A property decreasing with the physical coordinate holds eventually
at all physical times iff it holds eventually at the last times of the
constant-count intervals. The physical coordinate zero is unrestricted. -/
theorem eventual_iff {count last : Nat → Nat} (inv : Inverse count last)
    (P : Nat → Nat → Prop) (down : ∀i x y, 0<x → x≤y → P i y → P i x) :
    (∃N, ∀x, N≤x → P (count x) x) ↔
    (∃j, ∀i, j≤i → P i (last i)) := by
  constructor
  · intro h
    obtain ⟨N,after⟩ := h
    refine ⟨count N+1,?_⟩
    intro i later
    have lo : N≤last i := by
      cases Nat.le_total N (last i) with
      | inl h => exact h
      | inr h =>
        have cmp := inv.mono _ _ h
        rw [inv.exactAt] at cmp
        omega
    simpa only [inv.exactAt] using after _ lo
  · intro h
    obtain ⟨j,after⟩ := h
    refine ⟨last j+1,?_⟩
    intro x later
    have cmp := inv.mono (last j) x (by omega)
    rw [inv.exactAt] at cmp
    exact down _ _ _ (by omega) (inv.nextAt x) (after (count x) cmp)

end Erdos41.LastCountThreshold
#print axioms Erdos41.LastCountThreshold.exists_iff
#print axioms Erdos41.LastCountThreshold.window_iff
#print axioms Erdos41.LastCountThreshold.eventual_iff
