module
prelude
public import Init

@[expose] public section
namespace Erdos41.SlowMinorant

def envelope (t : Nat → Nat) (L : Nat) : Nat → Nat
  | 0 => t 0
  | n+1 => min (t (n+1)) (envelope t L n+L)

def Sublinear (h : Nat → Nat) : Prop := ∀q,∃C,∀j,q*h j≤j+C

theorem below (t : Nat → Nat) (L j : Nat) : envelope t L j≤t j := by
  cases j with
  | zero => exact Nat.le_refl _
  | succ j => exact Nat.min_le_left _ _

theorem rise (t : Nat → Nat) (L j : Nat) : envelope t L (j+1)≤envelope t L j+L :=
  Nat.min_le_right _ _

theorem monotone_step {t : Nat → Nat} (mon : ∀i,t i≤t (i+1)) (L j : Nat) :
    envelope t L j≤envelope t L (j+1) := by
  change _≤min _ _
  exact Nat.le_min.mpr ⟨Nat.le_trans (below t L j) (mon j),Nat.le_add_right _ _⟩

theorem cone (t : Nat → Nat) (L : Nat) {i j : Nat} (le : i≤j) :
    envelope t L j≤t i+(j-i)*L := by
  induction j with
  | zero =>
    obtain rfl : i=0 := by omega
    simp [envelope]
  | succ j ih =>
    by_cases h : i=j+1
    · subst i
      simpa using below t L (j+1)
    · have before : i≤j := by omega
      have prev := ih before
      have step := rise t L j
      have eq : j+1-i=(j-i)+1 := by omega
      rw [eq,Nat.add_mul,Nat.one_mul]
      omega

theorem attained (t : Nat → Nat) (L j : Nat) :
    ∃i,i≤j ∧ envelope t L j=t i+(j-i)*L := by
  induction j with
  | zero => exact ⟨0,Nat.le_refl _,by simp [envelope]⟩
  | succ j ih =>
    by_cases small : t (j+1)≤envelope t L j+L
    · exact ⟨j+1,Nat.le_refl _,by simp [envelope,Nat.min_eq_left small]⟩
    · obtain ⟨i,le,eq⟩ := ih
      refine ⟨i,by omega,?_⟩
      have lt : envelope t L j+L≤t (j+1) := by omega
      have sub : j+1-i=(j-i)+1 := by omega
      rw [envelope,Nat.min_eq_right lt,eq,sub,Nat.add_mul,Nat.one_mul,Nat.add_assoc]

/-- Sublinear lag of the minorant is precisely uniform sublinear excess
over every interval with the given linear slope. -/
theorem sublinear_iff (t : Nat → Nat) (L : Nat) :
    Sublinear (fun j => t j-envelope t L j) ↔
    ∀q,∃C,∀i j,i≤j → q*(t j-(t i+(j-i)*L))≤j+C := by
  constructor
  · intro h q
    obtain ⟨C,bound⟩ := h q
    refine ⟨C,fun i j le => ?_⟩
    have c := cone t L le
    exact Nat.le_trans (Nat.mul_le_mul_left q (show t j-(t i+(j-i)*L)≤t j-envelope t L j by omega)) (bound j)
  · intro h q
    obtain ⟨C,bound⟩ := h q
    refine ⟨C,fun j => ?_⟩
    obtain ⟨i,le,eq⟩ := attained t L j
    simpa only [eq] using bound i j le

end Erdos41.SlowMinorant
#print axioms Erdos41.SlowMinorant.sublinear_iff
#print axioms Erdos41.SlowMinorant.monotone_step
