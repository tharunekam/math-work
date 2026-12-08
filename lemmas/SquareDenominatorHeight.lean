import lemmas.SquareAdditiveFactorPairs

namespace SquareAdditiveSearch

/-- Elimination of the maximum root; r,s are downward offsets and D,E are
the corresponding positive column gaps. -/
theorem downwardOffsetIdentity (H r s D E Q : Int)
    (one : H^2-(H-r)^2=D*Q) (two : H^2-(H-s)^2=E*Q) :
    Q*(E*r-D*s)=r*s*(r-s) := by
  calc
    Q*(E*r-D*s)=(E*Q)*r-(D*Q)*s := by grind
    _ = (H^2-(H-s)^2)*r-(H^2-(H-r)^2)*s := by rw [one,two]
    _ = r*s*(r-s) := by grind

/-- Every lower root lies within four times the column span of a maximum
cleared root H satisfying q² ≤ 4H. -/
theorem boundedDownwardOffset {q H u D E : Nat} (hq : 0<q) (hu : u<H)
    (hd : 0<D) (span : D≤E) (height : q^2≤4*H) (eq : H^2=u^2+D*q^2) :
    H-u≤4*E := by
  have hn := Nat.mul_pos hd (Nat.pow_pos hq (n:=2))
  have pair := (canonicalFactors hn).mp (show H^2-u^2=D*q^2 by omega)
  have prod := (mem_factorPairs.mp pair).2.2.1
  have h : (H-u)*H ≤ (4*E)*H := by
    calc (H-u)*H ≤ (H-u)*(H+u) := Nat.mul_le_mul_left _ (by omega)
         _ = D*q^2 := prod
         _ ≤ E*(4*H) := Nat.mul_le_mul span height
         _ = (4*E)*H := by ac_rfl
  exact Nat.le_of_mul_le_mul_right h (by omega)

/-- Once q² ≤ 4H at the highest cleared root, two distinct lower roots at
integer column gaps in [1,E] force a denominator bound that depends only on E. -/
theorem denominatorHeightBound {q H u v D F E : Nat}
    (hq : 0<q) (uv : u<v) (vh : v<H) (hD : 0<D) (hF : 0<F)
    (dspan : D≤E) (fspan : F≤E) (height : q^2≤4*H)
    (one : H^2=u^2+D*q^2) (two : H^2=v^2+F*q^2) :
    q^2 ≤ (4*E)^3 := by
  let r := H-u
  let s := H-v
  have rmax : r≤4*E := boundedDownwardOffset hq (Nat.lt_trans uv vh) hD dspan height one
  have smax : s≤4*E := boundedDownwardOffset hq vh hF fspan height two
  have rs : s<r := by dsimp [r,s]; omega
  have spos : 0<s := by dsimp [s]; omega
  have ru : (H:Int)-(r:Int)=(u:Int) := by dsimp [r]; omega
  have sv : (H:Int)-(s:Int)=(v:Int) := by dsimp [s]; omega
  have lift {a G : Nat} (h : H^2=a^2+G*q^2) :
      (H:Int)^2-(a:Int)^2=(G:Int)*((q^2:Nat):Int) := by
    have e := congrArg (fun t : Nat => (t:Int)) h
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at e ⊢
    omega
  have det := downwardOffsetIdentity (H:Int) (r:Int) (s:Int) D F (q^2:Nat)
    (by rw [ru]; exact lift one) (by rw [sv]; exact lift two)
  have divides : q^2∣r*s*(r-s) := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨(F:Int)*r-(D:Int)*s,?_⟩
    simpa only [Int.natCast_mul,Int.natCast_sub (Nat.le_of_lt rs)] using det.symm
  have pos := Nat.mul_pos (Nat.mul_pos (show 0<r by omega) spos) (Nat.sub_pos_of_lt rs)
  calc
    q^2 ≤ r*s*(r-s) := Nat.le_of_dvd pos divides
    _ ≤ (4*E)*(4*E)*(4*E) := Nat.mul_le_mul (Nat.mul_le_mul rmax smax) (Nat.le_trans (Nat.sub_le r s) rmax)
    _ = (4*E)^3 := by simp [Nat.pow_succ]

/-- Distinct roots colliding in a global sign class force the height hypothesis.
This permits the maximum to be a third, different root. -/
theorem highRootOfCollision {q M x y H : Nat} (xy : x≠y) (xH : x≤H) (yH : y≤H)
    (scale : q^2≤2*M) (sign : (M:Int)∣(x:Int)-y ∨ (M:Int)∣(x:Int)+y) :
    q^2≤4*H := by
  have bound : M≤2*H := by
    rcases sign with h|h
    · have hd := Int.natAbs_dvd_natAbs.mpr h
      rw [Int.natAbs_natCast] at hd
      by_cases le : y≤x
      · rw [← Int.natCast_sub le, Int.natAbs_natCast] at hd
        have := Nat.le_of_dvd (by omega : 0<x-y) hd
        omega
      · have neg : -((x:Int)-y)=(↑(y-x):Int) := by rw [Int.natCast_sub (by omega)]; omega
        have other := Int.dvd_neg.mpr h
        rw [neg] at other
        have := Nat.le_of_dvd (by omega : 0<y-x) (Int.natCast_dvd_natCast.mp other)
        omega
    · rw [← Int.natCast_add] at h
      have := Nat.le_of_dvd (by omega : 0<x+y) (Int.natCast_dvd_natCast.mp h)
      omega
  omega

#print axioms downwardOffsetIdentity
#print axioms denominatorHeightBound
#print axioms highRootOfCollision

end SquareAdditiveSearch
