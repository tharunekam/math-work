prelude
import Init.Omega
import Init.Data.AC

namespace A154258.ShiftRecurrence

def coefficients : Nat → Nat × Nat
  | 0 => (1,0)
  | k+1 => ((coefficients k).2,(coefficients k).1+(coefficients k).2)

theorem translate (f : Nat → Nat) (rec : ∀ n, f (n+2)=f n+f (n+1)) (n k : Nat) :
    f (n+k) = (coefficients k).1*f n+(coefficients k).2*f (n+1) ∧
    f (n+k+1) = (coefficients k).2*f n+
      ((coefficients k).1+(coefficients k).2)*f (n+1) := by
  induction k with
  | zero => simp [coefficients]
  | succ k ih =>
    obtain ⟨lo,hi⟩ := ih
    constructor
    · exact hi
    · rw [show n+(k+1)+1=(n+k)+2 by omega,rec,lo,hi]
      simp only [coefficients,Nat.add_mul]
      omega

private theorem square_eq (x : Nat) : x^2=x*x := by
  simp [Nat.pow_succ]

private theorem square_form (a b x y : Nat) :
    (a*x+b*y)^2 = (a*a)*(x*x)+(2*a*b)*(x*y)+(b*b)*(y*y) := by
  simp only [square_eq,Nat.add_mul,Nat.mul_add,Nat.two_mul]
  ac_rfl

/-- Translation by six of a Fibonacci-like sequence satisfies this recurrence. -/
theorem linear (f : Nat → Nat) (rec : ∀ n, f (n+2)=f n+f (n+1)) (s : Nat) :
    f (s+24)+18*f (s+6)=18*f (s+18)+f s := by
  rw [(translate f rec s 24).1,(translate f rec s 6).1,(translate f rec s 18).1]
  change (28657*f s+46368*f (s+1))+18*(5*f s+8*f (s+1)) =
    18*(1597*f s+2584*f (s+1))+f s
  omega

/-- Squared terms of a Fibonacci-like sequence translated by three obey the
same fourth-order recurrence. This identity is polynomial in its initial data. -/
theorem square (f : Nat → Nat) (rec : ∀ n, f (n+2)=f n+f (n+1)) (t : Nat) :
    f (t+12)^2+18*f (t+3)^2=18*f (t+9)^2+f t^2 := by
  rw [(translate f rec t 12).1,(translate f rec t 3).1,(translate f rec t 9).1]
  change (89*f t+144*f (t+1))^2+18*(1*f t+2*f (t+1))^2 =
    18*(21*f t+34*f (t+1))^2+f t^2
  rw [square_form,square_form,square_form,square_eq]
  change 7921*(f t*f t)+25632*(f t*f (t+1))+20736*(f (t+1)*f (t+1))+
    18*(1*(f t*f t)+4*(f t*f (t+1))+4*(f (t+1)*f (t+1))) =
    18*(441*(f t*f t)+1428*(f t*f (t+1))+1156*(f (t+1)*f (t+1)))+f t*f t
  omega

theorem translated_shift (f : Nat → Nat) (rec : ∀ n, f (n+2)=f n+f (n+1))
    (s t j : Nat) :
    (f (s+6*(j+4))+f (t+3*(j+4))^2)+18*(f (s+6*(j+1))+f (t+3*(j+1))^2) =
    18*(f (s+6*(j+3))+f (t+3*(j+3))^2)+(f (s+6*j)+f (t+3*j)^2) := by
  have h := linear f rec (s+6*j)
  have k := square f rec (t+3*j)
  rw [show s+6*(j+4)=(s+6*j)+24 by omega,
      show t+3*(j+4)=(t+3*j)+12 by omega,
      show s+6*(j+1)=(s+6*j)+6 by omega,
      show t+3*(j+1)=(t+3*j)+3 by omega,
      show s+6*(j+3)=(s+6*j)+18 by omega,
      show t+3*(j+3)=(t+3*j)+9 by omega]
  omega

#print axioms translate
#print axioms linear
#print axioms square
#print axioms translated_shift
end A154258.ShiftRecurrence

