import CyclicRuler

/-! Explicit integer Sidon rulers for all k, independently of prime-gap estimates. -/
namespace Ramsey552.RulerArithmetic

/-- The first two power sums determine an unordered pair of naturals. -/
theorem two_roots {a b c d : Nat} (s : a+b=c+d) (q : a*a+b*b=c*c+d*d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have sZ : (a:Int)+b=c+d := by omega
  have qZ : (a:Int)*a+(b:Int)*b=(c:Int)*c+(d:Int)*d := by exact_mod_cast q
  have factor : ((a:Int)-c)*(a-d)=0 := by grind
  rcases Int.mul_eq_zero.mp factor with h|h
  · left;constructor <;> omega
  · right;constructor <;> omega

/-- With base 2k², the low digit can never carry when two marks are added. -/
theorem base_split {B a b c d : Nat} (low1 : b<B) (low2 : d<B)
    (eq : B*a+b=B*c+d) : a=c ∧ b=d := by
  have first : a=c := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt;intro bad
      have h := Nat.mul_le_mul_left B (show c+1≤a by omega)
      simp only [Nat.mul_add,Nat.mul_one] at h
      omega
    · apply Nat.le_of_not_gt;intro bad
      have h := Nat.mul_le_mul_left B (show a+1≤c by omega)
      simp only [Nat.mul_add,Nat.mul_one] at h
      omega
  exact ⟨first,by subst c;omega⟩

def mark (k i : Nat) := 2*(k*k)*i+i*i

theorem square_lt {k : Nat} (i : Fin k) : i.val*i.val<k*k := by
  exact Nat.mul_self_lt_mul_self i.isLt

def ruler (k : Nat) : CyclicRuler.Ruler k (2*(k*k)*k+(k*k)) where
  mark i := mark k i.val
  bound i := by
    have big := Nat.mul_le_mul_left (2*(k*k)) (Nat.le_of_lt i.isLt)
    have sq := square_lt i
    dsimp [mark];omega
  injective := by
    intro i j eq
    apply Fin.ext
    have sqi := square_lt i
    have sqj := square_lt j
    exact (base_split (B:=2*(k*k)) (by omega) (by omega) eq).1
  sidon := by
    intro i j h t eq
    have si := square_lt i
    have sj := square_lt j
    have sh := square_lt h
    have st := square_lt t
    have eq' : 2*(k*k)*(i.val+j.val)+(i.val*i.val+j.val*j.val) =
        2*(k*k)*(h.val+t.val)+(h.val*h.val+t.val*t.val) := by
      dsimp [mark] at eq
      simp only [Nat.mul_add];omega
    obtain ⟨same,sq⟩ := base_split (by omega) (by omega) eq'
    rcases two_roots same sq with ⟨hi,hj⟩|⟨hi,hj⟩
    · exact Or.inl ⟨Fin.ext hi, Fin.ext hj⟩
    · exact Or.inr ⟨Fin.ext hi, Fin.ext hj⟩

#print axioms two_roots
#print axioms base_split
#print axioms ruler
end Ramsey552.RulerArithmetic
