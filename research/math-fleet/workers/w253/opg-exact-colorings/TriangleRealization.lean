import TriangleSizing
import LeastMissing
import SieveParameters
import FiniteTriangle

namespace OMA.EricksonBoundary

/-- Exactly the arithmetic input of the finite-to-infinite triangle transfer. -/
def TriangleGoal (c m : Nat) : Prop :=
  ∃ p L e d : Nat, 0 < p ∧ L%2=1 ∧ d ≤ L ∧ c=p*(3*L+e)+d+1 ∧
    3*L+e+d+1 < m ∧ p*(L+e)+d+1 < m ∧ ∀ i, 2 ≤ i → i ≤ p → ¬i ∣ m-1-d

private theorem factorial_eq (n : Nat) : factorial n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n h => simp only [factorial,Nat.factorial_succ,h]

theorem finite_gives_triangle {c m p d : Nat} (valid : triangleParams c m p d) :
    TriangleGoal c m := by
  let b := (c-1-d)/p
  let L := 2*((b/3-1)/2)+1
  let e := b-3*L
  change 2 ≤ p ∧ 0 < L ∧ L % 2 = 1 ∧ d ≤ L ∧ e ≤ 5 ∧ b = 3*L+e ∧
    c = p*b+d+1 ∧ b+d+1 < m ∧ p*(L+e)+d+1 < m ∧
    (m-1-d).gcd (factorial p) = 1 at valid
  obtain ⟨hp,_,odd,markers,_,division,colors,fewL,fewR,co⟩ := valid
  refine ⟨p,L,e,d,by omega,odd,markers,?_,by omega,fewR,?_⟩
  · simpa only [← division] using colors
  · intro i two top hit
    have fi : i ∣ factorial p := by
      rw [factorial_eq]
      exact Nat.dvd_factorial (by omega) top
    have both := Nat.dvd_gcd hit fi
    rw [co] at both
    have := Nat.le_of_dvd (by decide : 0 < 1) both
    omega

theorem triangle_of_sieve {p N m c g : Nat} (least : LeastMissing g p)
    (cfg : SieveParameters p N) (big : 4*p^2*(N+1) ≤ g)
    (cg : c=m+g) (twice : 2*g ≤ c) (near : c ≤ 2*m) (gm : g ≤ m) :
    TriangleGoal c m := by
  obtain ⟨prime,odd,missing,_⟩ := least
  have p3 : 3 ≤ p := by have := prime.two_le; omega
  let r := (c-1)%p
  obtain ⟨h,hN,sifted⟩ := sifted_markers cfg r m
  let d := r+p*h
  obtain ⟨b,L,e,_,odd,_,markers,dm,divides,decomp,palette,left,right⟩ :=
    realize_sieved_marker p3 big twice near gm hN
  refine ⟨p,L,e,d,by omega,odd,markers,?_,?_,right,?_⟩
  · simpa only [← decomp] using palette
  · simpa only [← decomp] using left
  · exact no_divisor missing cg dm divides sifted

#print axioms finite_gives_triangle
#print axioms triangle_of_sieve
end OMA.EricksonBoundary
