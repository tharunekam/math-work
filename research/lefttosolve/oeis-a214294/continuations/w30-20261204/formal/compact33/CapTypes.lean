import Compact33

/-! The cap-six alternative admits a representative of one of these three
hole types even when the initially chosen cap has the (2,2;2) pattern. -/
namespace Packing33Pilot.Budget

def sixType (a b spine : Nat) : Prop :=
  (a=2 ∧ b=4 ∧ spine=0) ∨ (a=4 ∧ b=2 ∧ spine=0) ∨
  (a=3 ∧ b=3 ∧ spine=0) ∨ (a=2 ∧ b=3 ∧ spine=1) ∨
  (a=3 ∧ b=2 ∧ spine=1)

instance (a b spine : Nat) : Decidable (sixType a b spine) := by
  unfold sixType
  infer_instance

theorem five_type (a b spine : Nat) (ha : 2≤a) (hb : 2≤b)
    (sum : a+spine+b=5) :
    (a=2 ∧ b=2 ∧ spine=1) ∨
      (a=2 ∧ b=3 ∧ spine=0) ∨ (a=3 ∧ b=2 ∧ spine=0) := by omega

theorem six_type_or_double_spine (a b spine : Nat) (ha : 2≤a) (hb : 2≤b)
    (sum : a+spine+b=6) :
    sixType a b spine ∨ (a=2 ∧ b=2 ∧ spine=2) := by
  unfold sixType
  omega

theorem sixType_symm (a b spine : Nat) : sixType a b spine ↔ sixType b a spine := by
  unfold sixType
  tauto

/-- Once a six-hole cap has two holes in each corner and two on its spine,
the opposite side budgets force another six-hole cap with an asymmetric corner pair. -/
theorem double_spine_replacement (c d u v middle spine : Nat)
    (hc : 2 ≤ c) (hd : 2 ≤ d)
    (total : u+v+middle+c+spine+d=8)
    (left : 4 ≤ u+c) (right : 4 ≤ v+d) (opposite : 6 ≤ c+spine+d) :
    sixType 2 c u ∨ sixType 2 d v := by
  have halves : u+c=4 ∧ v+d=4 ∧ middle=0 ∧ spine=0 := by omega
  by_cases high : 3 ≤ c
  · left
    have cases : c=3 ∨ c=4 := by omega
    rcases cases with rfl | rfl
    · have hu : u=1 := by omega
      subst u
      decide
    · have hu : u=0 := by omega
      subst u
      decide
  · right
    have cases : d=3 ∨ d=4 := by omega
    rcases cases with rfl | rfl
    · have hv : v=1 := by omega
      subst v
      decide
    · have hv : v=0 := by omega
      subst v
      decide

theorem representative_six_type (q : Counts) (holes : total q=14)
    (corners : cornersAtLeastTwo q) (caps : capsAtLeast q 6) (attained : hasCap q 6) :
    sixType q.nw q.ne q.north ∨ sixType q.sw q.se q.south ∨
      sixType q.nw q.sw q.west ∨ sixType q.ne q.se q.east := by
  obtain ⟨hnw,hne,hsw,hse⟩ := corners
  obtain ⟨top,bottom,left,right⟩ := caps
  dsimp [total] at holes
  rcases attained with atTop | atBottom | atLeft | atRight
  · rcases six_type_or_double_spine q.nw q.ne q.north hnw hne atTop with good | ⟨a,b,s⟩
    · exact Or.inl good
    · have replacement := double_spine_replacement q.sw q.se q.west q.east q.center q.south
        hsw hse (by omega) (by omega) (by omega) bottom
      rcases replacement with good | good
      · exact Or.inr (Or.inr (Or.inl (by simpa only [a] using good)))
      · exact Or.inr (Or.inr (Or.inr (by simpa only [b] using good)))
  · rcases six_type_or_double_spine q.sw q.se q.south hsw hse atBottom with good | ⟨a,b,s⟩
    · exact Or.inr (Or.inl good)
    · have replacement := double_spine_replacement q.nw q.ne q.west q.east q.center q.north
        hnw hne (by omega) (by omega) (by omega) top
      rcases replacement with good | good
      · have good' := (sixType_symm 2 q.nw q.west).mp good
        exact Or.inr (Or.inr (Or.inl (by simpa only [a] using good')))
      · have good' := (sixType_symm 2 q.ne q.east).mp good
        exact Or.inr (Or.inr (Or.inr (by simpa only [b] using good')))
  · rcases six_type_or_double_spine q.nw q.sw q.west hnw hsw atLeft with good | ⟨a,b,s⟩
    · exact Or.inr (Or.inr (Or.inl good))
    · have replacement := double_spine_replacement q.ne q.se q.north q.south q.center q.east
        hne hse (by omega) (by omega) (by omega) right
      rcases replacement with good | good
      · exact Or.inl (by simpa only [a] using good)
      · exact Or.inr (Or.inl (by simpa only [b] using good))
  · rcases six_type_or_double_spine q.ne q.se q.east hne hse atRight with good | ⟨a,b,s⟩
    · exact Or.inr (Or.inr (Or.inr good))
    · have replacement := double_spine_replacement q.nw q.sw q.north q.south q.center q.west
        hnw hsw (by omega) (by omega) (by omega) left
      rcases replacement with good | good
      · have good' := (sixType_symm 2 q.nw q.north).mp good
        exact Or.inl (by simpa only [a] using good')
      · have good' := (sixType_symm 2 q.sw q.south).mp good
        exact Or.inr (Or.inl (by simpa only [b] using good'))

end Packing33Pilot.Budget
