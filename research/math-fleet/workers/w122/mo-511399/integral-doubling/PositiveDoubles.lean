import BoundsSmall
import UnitEnd
namespace SixInputs.PositiveDoubles
open SixInputs.DoubleBounds

/-- The tangent-doubling formula with its positive denominator cleared. -/
def doubles (a b c u v : Nat) : Prop :=
  4*A a b c*F a b c u*(v:Int)=N a b c u

theorem exceptional_coefficients (u:Int) (hu:5≤u) :
    N 2 3 4 u≠(u-1)*A 2 3 4*F 2 3 4 u ∧
    N 2 3 5 u≠(u-1)*A 2 3 5*F 2 3 5 u := by
  have h2:=Int.mul_le_mul_of_nonneg_right hu (show 0≤u by omega)
  have p2:=sq u
  have h3:=Int.mul_le_mul_of_nonneg_right hu p2
  unfold N A B C F
  constructor <;> grind

theorem slope_and_input (a b c u v:Int) (ha:0<a) (hb:a<b) (hc:b<c)
    (hu:0<u) (hv:0<v) (eqn:4*A a b c*F a b c u*v=N a b c u) :
    a=1 ∧ u=4*v+1 ∧ b<5*u := by
  have ⟨lower,upper⟩ := ordinary_bounds a b c u v ha hb hc hu eqn
  have ab:=Int.mul_pos ha (show 0<b by omega)
  have bc:=Int.mul_pos (show 0<b by omega) (show 0<c by omega)
  have ac:=Int.mul_pos ha (show 0<c by omega)
  have K : 0<A a b c := Int.mul_pos ab (by omega)
  have L (t:Int) (h:t≤a) : t*(b*c)≤A a b c := by
    have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt bc)
    unfold A; grind
  have M (t:Int) (h:t≤b) : t*(a*c)≤A a b c := by
    have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt ac)
    unfold A; grind
  have R (t:Int) (h:t≤c) : t*(a*b)≤A a b c := by
    have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt ab)
    unfold A; grind
  have ratio : 6*B a b c≤11*A a b c := by
    have l:=L 1 (by omega)
    have m:=M 2 (by omega)
    have r:=R 3 (by omega)
    unfold B
    grind
  have gap : u=4*v+1 := by
    by_cases yes : u=4*v+1
    · exact yes
    · have h := Int.mul_le_mul_of_nonneg_left (show 2≤u-4*v by omega) (Int.le_of_lt K)
      omega
  have bigger : A a b c < B a b c := by
    simpa [show u-4*v=1 by omega] using upper
  have uu : 5≤u := by omega
  have eq' : N a b c u=(u-1)*A a b c*F a b c u := by grind
  have aone : a=1 := by
    by_cases three : 3≤a
    · have l:=L 3 three
      have m:=M 3 (by omega)
      have r:=R 3 (by omega)
      unfold B at bigger
      grind
    · by_cases one : a=1
      · exact one
      · have two : a=2 := by omega
        have l := L 2 (by omega)
        by_cases four : 4≤b
        · have m:=M 4 four
          have r:=R 4 (by omega)
          unfold B at bigger
          grind
        · have threeb : b=3 := by omega
          have m:=M 3 (by omega)
          by_cases six : 6≤c
          · have r:=R 6 six
            unfold B at bigger
            grind
          · have ex := exceptional_coefficients u uu
            have cases : c=4 ∨ c=5 := by omega
            rcases cases with fourc | fivec
            · rw [two,threeb,fourc] at eq'
              exact False.elim (ex.1 eq')
            · rw [two,threeb,fivec] at eq'
              exact False.elim (ex.2 eq')
  refine ⟨aone,gap,?_⟩
  by_cases yes : b<5*u
  · exact yes
  · rw [aone] at eq'
    exact False.elim (large_b_impossible b c u uu (by omega) (by omega) eq'.symm)

theorem integral_doubling_iff (a b c u v : Nat)
    (ha : 0<a) (hab : a<b) (hbc : b<c) (hu : 0<u) (hv : 0<v) :
    doubles a b c u v ↔ a=1 ∧ b=4*v+4 ∧ c=(4*v+3)^2 ∧ u=4*v+1 := by
  constructor
  · intro H
    obtain ⟨a1,uv,small⟩:=slope_and_input a b c u v (by omega) (by omega) (by omega)
      (by omega) (by omega) H
    have aone : a=1 := by omega
    subst a
    have t := quadratic_at_unit (b:Int) c u
    unfold doubles N A B C F at H
    have zero : coeff₂ (b:Int) u*(c:Int)^2+coeff₁ b u*c+coeff₀ b=0 := by grind
    obtain ⟨bb,cc⟩ := finish_unit b c u v hab hbc hv (by omega) (by omega) zero
    exact ⟨rfl,bb,cc,by omega⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    unfold doubles N A B C F
    simp
    grind

theorem section_ordinates (v : Nat) :
    let u := 4*v+1
    let b := 4*v+4
    let c := (4*v+3)^2
    (1+u)*(1+b*u)*(1+c*u) = ((u+1)*(u^2+3*u+1))^2 ∧
    (1+v)*(1+b*v)*(1+c*v) = ((v+1)*(2*v+1)*(4*v+1))^2 := by
  dsimp
  constructor <;> grind

#print axioms integral_doubling_iff
#print axioms section_ordinates
end SixInputs.PositiveDoubles
