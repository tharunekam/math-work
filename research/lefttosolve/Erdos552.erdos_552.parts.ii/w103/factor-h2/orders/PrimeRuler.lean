import RulerArithmetic

/-! The Erdős–Turán integer Sidon ruler, with Euclid's lemma as its prime interface. -/
namespace Ramsey552.PrimeRuler

def mark (p i : Nat) : Nat := 2*p*i + (i*i)%p

/-- Euclid's prime-divisor property over the integers. -/
def PrimeDivisor (p : Nat) : Prop :=
  ∀ a b : Int, (p : Int) ∣ a*b → (p : Int) ∣ a ∨ (p : Int) ∣ b

private theorem square_decomposition (p x : Nat) :
    ((((x*x)%p : Nat) : Int) + (p : Int) * (((x*x)/p : Nat) : Int)) =
      (x : Int)*x := by exact_mod_cast Nat.mod_add_div (x*x) p

private theorem eq_of_div_difference {p x y : Nat} (hx : x<p) (hy : y<p)
    (d : (p : Int) ∣ (x : Int) - y) : x=y := by
  have same := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd d)
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at same
  omega

private theorem twice_difference (a b c d : Int) (s : a+b=c+d) :
    2*((a-c)*(a-d))=a*a+b*b-c*c-d*d := by grind

theorem unordered {p a b c d : Nat} (big : 2<p) (prime : PrimeDivisor p)
    (ha : a<p) (hc : c<p) (hd : d<p)
    (sum : a+b=c+d)
    (squares : (a*a)%p+(b*b)%p=(c*c)%p+(d*d)%p) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have sumZ : (a : Int)+b=c+d := by omega
  have squaresZ : (((a*a)%p : Nat) : Int)+((b*b)%p : Nat)=
      ((c*c)%p : Nat)+((d*d)%p : Nat) := by exact_mod_cast squares
  have decomp (x : Nat) := square_decomposition p x
  have divides : (p : Int) ∣ 2*(((a:Int)-c)*(a-d)) := by
    refine ⟨(((a*a)/p : Nat) : Int)+((b*b)/p : Nat)-((c*c)/p : Nat)-((d*d)/p : Nat),?_⟩
    rw [twice_difference _ _ _ _ sumZ, Int.mul_sub, Int.mul_sub, Int.mul_add]
    have da := decomp a;have db := decomp b;have dc := decomp c;have dd := decomp d
    omega
  rcases prime _ _ divides with two|product
  · have small := Int.le_of_dvd (by decide : (0:Int)<2) two
    omega
  · rcases prime _ _ product with left|right
    · have eq := eq_of_div_difference ha hc left
      exact Or.inl ⟨eq,by omega⟩
    · have eq := eq_of_div_difference ha hd right
      exact Or.inr ⟨eq,by omega⟩

def ruler {k p : Nat} (big : 2<p) (prime : PrimeDivisor p) (region : k≤p) :
    CyclicRuler.Ruler k (2*p*k) where
  mark i := mark p i.val
  bound i := by
    have next := Nat.mul_le_mul_left (2*p) (show i.val+1≤k from i.isLt)
    have low := Nat.mod_lt (i.val*i.val) (show 0<p by omega)
    simp only [Nat.mul_add,Nat.mul_one] at next
    dsimp [mark];omega
  injective := by
    intro i j eq
    have low (x : Fin k) := Nat.mod_lt (x.val*x.val) (show 0<p by omega)
    apply Fin.ext
    exact (RulerArithmetic.base_split (B:=2*p) (by have := low i;omega) (by have := low j;omega) eq).1
  sidon := by
    intro i j h t eq
    have low (x : Fin k) := Nat.mod_lt (x.val*x.val) (show 0<p by omega)
    have sumlow (x y : Fin k) : (x.val*x.val)%p+(y.val*y.val)%p<2*p := by
      have := low x;have := low y;omega
    have eq' : 2*p*(i.val+j.val)+((i.val*i.val)%p+(j.val*j.val)%p) =
        2*p*(h.val+t.val)+((h.val*h.val)%p+(t.val*t.val)%p) := by
      dsimp [mark] at eq
      simp only [Nat.mul_add];omega
    obtain ⟨same,sq⟩ := RulerArithmetic.base_split (sumlow i j) (sumlow h t) eq'
    have lt (x : Fin k) := Nat.lt_of_lt_of_le x.isLt region
    rcases unordered big prime (lt i) (lt h) (lt t) same sq with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨Fin.ext a,Fin.ext b⟩
    · exact Or.inr ⟨Fin.ext a,Fin.ext b⟩

#print axioms unordered
#print axioms ruler
end Ramsey552.PrimeRuler
