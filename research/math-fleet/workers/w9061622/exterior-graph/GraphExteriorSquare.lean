module

public import ExteriorDegreeBudget
public import LinearExteriorSize
public import LowRankEighteen
public import FiniteRankCertificate

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

/-- The exact squared exterior two-walk inequality, including the 4p
unordered exterior pairs occupied by the actual core vertices. -/
theorem graph_exterior_pair_bound (F : Family p s q) (hp : 0<p) : QuotientSpectrum.ExteriorPairBound q p s := by
  let m := outerMass F
  let t := (q+1)*(s-2*q-2)
  have raw := exterior_mass_lower F hp
  have low : t≤m := by
    by_cases enough : 2*q+2≤s
    · let d := s-2*q-2
      have split : s=2*(q+1)+d := by dsimp [d]; omega
      have formula : (q+1)*s=2*(q+1)^2+t := by
        change (q+1)*s=2*(q+1)^2+(q+1)*d
        rw [split]; grind only
      change (q+1)*s≤2*(q+1)^2+m at raw
      omega
    · have zero : s-2*q-2=0 := by omega
      simp [t,zero]
  have wedge := exterior_wedge_moment F
  have cauchy := vertex_sum_square (outerDegree F)
  change m^2≤s*finiteSum (fun i => (outerDegree F i)^2) at cauchy
  have scaled := Nat.mul_le_mul_left s wedge
  simp only [Nat.mul_add] at scaled
  change _ ≤ _+s*m at scaled
  have main : m^2+s*(8*p)+s*s≤s*(s*s)+s*m := by omega
  have mass := principal_mass_cauchy F hp
  have pos : 0<s := by cases s <;> simp_all <;> omega
  have right : s^2*(4*s-3)+3*s^2=4*(s*(s*s)) := by
    have enough : 3≤4*s := by omega
    have split : 4*s-3+3=4*s := by omega
    calc _ = s^2*((4*s-3)+3) := by grind only
         _ = _ := by rw [split]; grind only
  change (2*(q+1)*(s-2*q-2)-s)^2+32*p*s≤s^2*(4*s-3)
  rw [Nat.mul_assoc 2 (q+1)]
  change (2*t-s)^2+32*p*s≤s^2*(4*s-3)
  by_cases enough : s≤2*m
  · have shift : 2*m=(2*m-s)+s := by omega
    have sq : (2*m-s)^2+4*(s*m)=4*m^2+s^2 := by
      let a := 2*m-s
      have id : a*a+2*((a+s)*s)=(a+s)*(a+s)+s*s := by grind only
      change (2*m-s)*(2*m-s)+2*((2*m-s+s)*s)=(2*m-s+s)*(2*m-s+s)+s*s at id
      rw [←shift] at id
      have form : 2*((2*m)*s)=4*(s*m) := by grind only
      have sm : (2*m)*(2*m)=4*(m*m) := by grind only
      simpa only [form,sm,Nat.pow_two] using id
    have norm : 32*p*s=4*(s*(8*p)) := by grind only
    have s2 : s*s=s^2 := (Nat.pow_two _).symm
    rw [s2] at main
    have inc : 2*t-s≤2*m-s := Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 low) s
    have le := Nat.pow_le_pow_left inc 2
    omega
  · have z : 2*t-s=0 := by omega
    rw [z]
    simp only [Nat.zero_pow (by decide : 0<2),Nat.zero_add]
    have absent := exterior_absent_pairs F
    have lift := Nat.mul_le_mul_left (4*s) absent
    have eq : (4*s)*(8*p)=32*p*s := by grind only
    have less : (4*s)*(s*(s-1))≤s^2*(4*s-3) := by
      have diff : s-1+1=s := by omega
      have form : (4*s)*(s*(s-1))+4*s^2=4*(s*(s*s)) := by
        calc _ = 4*(s*s)*(s-1+1) := by grind only
             _ = _ := by rw [diff]; grind only
      omega
    exact Nat.le_trans (eq ▸ lift) less

/-- Both exterior size hypotheses used by the independent arithmetic
certificates follow directly from a nonempty raw family. -/
theorem graph_exterior_bound (F : Family p s q) (hp : 0<p) (even : q%2=0) : QuotientSpectrum.ExteriorBound q s :=
  ⟨exterior_size_linear F even hp,Nat.le_trans (Nat.le_add_right ..) (graph_exterior_pair_bound F hp)⟩

#print axioms graph_exterior_pair_bound
#print axioms graph_exterior_bound

end Erdos552.ExteriorGraph
