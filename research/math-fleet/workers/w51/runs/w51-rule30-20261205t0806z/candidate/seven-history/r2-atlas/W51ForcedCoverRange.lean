import W51ForcedCover

namespace W51.ForcedCoverRange

def Window (first length : Nat) : Prop :=
  ∀ i : Fin length, W51.ForcedCover.accepts (first+i.val) 450=true

theorem append (a m n : Nat) (left : Window a m) (right : Window (a+m) n) :
    Window a (m+n) := by
  intro i
  by_cases small : i.val<m
  · exact left ⟨i.val,small⟩
  · have rest : i.val-m<n := by have below := i.isLt; omega
    have hit := right ⟨i.val-m,rest⟩
    change W51.ForcedCover.accepts (a+m+(i.val-m)) 450=true at hit
    rwa [show a+m+(i.val-m)=a+i.val by omega] at hit

#print axioms append
end W51.ForcedCoverRange
