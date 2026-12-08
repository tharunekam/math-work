import PrimitiveJointBudget

/-! The total integer charge of signed primitive sectors determines a residue
class for the total valuation. This sharpens both primitive-inventory estimates. -/

namespace Erdos1052.Prime41PrimitiveChargeCongruence

open PrimitiveJointBudget RotationSectorCut
open JointSectorBudget (delta remainder capExponent)

private theorem oneCharge {s : Sector} (ok : Admissible s) :
    3317*s.r + 7702*s.minus + plain s ≤ 17771*s.v + 7701*s.plus + 3317*s.B := by
  have h := sectorCharge s ok
  dsimp only [numExp, denExp, S, H, L, delta, remainder] at h
  omega

private theorem totals {xs : List Sector} (ok : ∀ s ∈ xs, Admissible s) :
    sumBy plain xs + sumBy Sector.plus xs + sumBy Sector.minus xs = xs.length ∧
    3317*sumBy Sector.r xs + 7702*sumBy Sector.minus xs + sumBy plain xs ≤
      17771*sumBy Sector.v xs + 7701*sumBy Sector.plus xs + 3317*sumBy Sector.B xs ∧
    sumBy numExp xs = (2*S+H)*sumBy Sector.plus xs + S*sumBy Sector.B xs +
      (5*S+L)*sumBy Sector.v xs ∧
    sumBy denExp xs = (2*S+H)*sumBy Sector.minus xs + S*sumBy Sector.r xs := by
  induction xs with
  | nil => simp [sumBy]
  | cons s xs ih =>
    have valid := ok s (by simp)
    have bit := valid.bits
    have one : plain s + s.plus + s.minus = 1 := by unfold plain; omega
    have charge := oneCharge valid
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (fun t ht => ok t (by simp [ht]))
    simp only [sumBy, List.length_cons]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · dsimp only [numExp, S, H, L] at h₃ ⊢
      omega
    · dsimp only [denExp, S, H] at h₄ ⊢
      omega

private theorem numerical {n p i u v B r : Nat} (count : u+p+i=n)
    (charge : 3317*r+7702*i+u ≤ 17771*v+7701*p+3317*B)
    (budget : (S-3317)*u+(remainder-3317)*p+(S-remainder-6634)*i ≤
      delta*v+3317*(capExponent+1))
    (joint : (2*S+H)*p+S*B+(5*S+L)*v ≤ (2*S+H)*i+S*r+i+n+(capExponent+1)) :
    (3 ≤ n → 2 ≤ u+p → 2305577 ≤ v) ∧ (7 ≤ n → 4 ≤ u+p → 5240076 ≤ v) := by
  dsimp only [S,H,L,remainder,delta,capExponent] at budget joint
  constructor
  · intro hn hnplus
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨hn', hu, hp, hi, old⟩ :
        n=3 ∧ u=0 ∧ p=2 ∧ i=1 ∧ 2304900 ≤ v := by omega
    subst n; subst u; subst p; subst i
    have eqn : 17771*v + 7701*2 + 3317*B = 3317*r + 7702 := by omega
    let j : Int := 2794*((r:Int)-(B:Int))-14969*(v:Int)-6486
    have residue : (v:Int) = 3317*j+262 := by dsimp [j]; omega
    omega
  · intro hn hnplus
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨hn', hu, hp, hi, old⟩ :
        n=7 ∧ u=0 ∧ p=4 ∧ i=3 ∧ 5238242 ≤ v := by omega
    subst n; subst u; subst p; subst i
    have eqn : 17771*v + 7701*4 + 3317*B = 3317*r + 7702*3 := by omega
    let j : Int := 2794*((r:Int)-(B:Int))-14969*(v:Int)-6485
    have residue : (v:Int) = 3317*j+2533 := by dsimp [j]; omega
    omega

/-- Both valuation improvements retain the original counts on all rows and on
rows whose factor of five is outside the denominator. -/
theorem primitive_valuation_bounds {rows : List Sector}
    (ok : ∀ s ∈ rows, Admissible s) (ambient : Ambient rows) :
    (3 ≤ rows.length → 2 ≤ sumBy plain rows + sumBy Sector.plus rows →
      2305577 ≤ sumBy Sector.v rows) ∧
    (7 ≤ rows.length → 4 ≤ sumBy plain rows + sumBy Sector.plus rows →
      5240076 ≤ sumBy Sector.v rows) := by
  obtain ⟨count,charge,num,den⟩ := totals ok
  have joint := jointExponent ok ambient
  rw [num,den] at joint
  exact numerical count charge (aggregate ok ambient) joint

private theorem binary {D b t s : Nat} (hs : s ≠ 0) (step : 2^t ≤ (41:Nat)^s)
    (bound : 41^D < 2^b) : t*D < b*s := by
  have hi := Nat.pow_lt_pow_left bound hs
  have eqn : ((41:Nat)^D)^s = (41^s)^D := by rw [← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
  rw [eqn] at hi
  have lo := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left step D) hi
  rw [← Nat.pow_mul,← Nat.pow_mul] at lo
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).1 lo

theorem square_times_prime {rows : List Sector} {D a b : Nat}
    (ok : ∀ s ∈ rows, Admissible s) (ambient : Ambient rows)
    (all : 3 ≤ rows.length) (noninverse : 2 ≤ sumBy plain rows + sumBy Sector.plus rows)
    (split : sumBy Sector.v rows ≤ D) (bounds : 41^D < 2^b)
    (gap : b+2 ≤ a) (cong : a%4=2) : 2305577 ≤ D ∧ 12352254 ≤ a := by
  have dv := Nat.le_trans ((primitive_valuation_bounds ok ambient).1 all noninverse) split
  have ex := binary (s:=S) (by decide) RotationSectorBounds.certifiedCells.stepLo bounds
  dsimp only [S,L] at ex
  exact ⟨dv,by omega⟩

theorem squarefree_three {rows : List Sector} {D a b : Nat}
    (ok : ∀ s ∈ rows, Admissible s) (ambient : Ambient rows)
    (all : 7 ≤ rows.length) (noninverse : 4 ≤ sumBy plain rows + sumBy Sector.plus rows)
    (split : sumBy Sector.v rows ≤ D) (bounds : 41^D < 2^b)
    (gap : b+2 ≤ a) (cong : a%4=2) : 5240076 ≤ D ∧ 28073982 ≤ a := by
  have dv := Nat.le_trans ((primitive_valuation_bounds ok ambient).2 all noninverse) split
  have ex := binary (s:=S) (by decide) RotationSectorBounds.certifiedCells.stepLo bounds
  dsimp only [S,L] at ex
  exact ⟨dv,by omega⟩

#print axioms primitive_valuation_bounds
#print axioms square_times_prime
#print axioms squarefree_three

end Erdos1052.Prime41PrimitiveChargeCongruence
