import ThirdGradeGeometry

namespace Erdos132.ThirdGradeGeometry
open Erdos132.PlanarGram Erdos132.ThirdGradeKernel

private theorem abs_cast (n : ℤ) : ((n.natAbs:ℤ):ℝ)=|(n:ℝ)| := by
  rw [Int.natCast_natAbs,Int.cast_abs]

private theorem abs_signed (t : ℝ) : |t*|t||=t^2 := by
  calc |t*|t|| = |t|^2 := by rw [abs_mul,abs_abs,pow_two]
       _ = t^2 := sq_abs t

private theorem sign_pos (t : ℝ) : 0<t ↔ 0<t*|t| := by
  by_cases z : t=0
  · simp [z]
  · exact (mul_pos_iff_of_pos_right (abs_pos.mpr z)).symm

private theorem sign_neg (t : ℝ) : t<0 ↔ t*|t|<0 := by
  by_cases z : t=0
  · simp [z]
  · exact (mul_neg_iff_of_pos_right (abs_pos.mpr z)).symm

/-- Every actual pair at squared distance d satisfies the integer test
used to prune the finite search. This is the direction needed by the
coverage proof and by the upper bound for target-colored pairs. -/
theorem actual_match {a b x y : Plane} {m d : Nat} {p q : Pin}
    (hm : sqDist a b=m) (hd : sqDist x y=d)
    (hp : Encodes p (horizontal a b x) (vertical a b x))
    (hq : Encodes q (horizontal a b y) (vertical a b y)) : matches m d p q=true := by
  let X := horizontal a b x
  let U := horizontal a b y
  let Y := vertical a b x
  let V := vertical a b y
  have prod : (p.radical:ℝ)*(q.radical:ℝ)=(Y*V)*|Y*V| := by
    rw [hp.signed_square,hq.signed_square,abs_mul]
    dsimp [Y,V]
    ring
  have plus : 0<Y*V ↔ 0<(p.radical:ℝ)*(q.radical:ℝ) := by
    rw [prod]
    exact sign_pos _
  have minus : Y*V<0 ↔ (p.radical:ℝ)*(q.radical:ℝ)<0 := by
    rw [prod]
    exact sign_neg _
  have hy : Y^2=|(p.radical:ℝ)| := by rw [hp.signed_square,abs_signed]
  have hv : V^2=|(q.radical:ℝ)| := by rw [hq.signed_square,abs_signed]
  have edge : ((p.horizontal:ℝ)-(q.horizontal:ℝ))^2+(Y-V)^2=4*(m:ℝ)*d := by
    rw [hp.xcoord,hq.xcoord,←hm,←hd]
    exact pair_identity a b x y
  have real := actual_radical hy hv plus minus edge
  let k : ℤ := (p.horizontal-q.horizontal)^2 + (p.radical.natAbs:ℤ) +
    (q.radical.natAbs:ℤ) - 4*(m:ℤ)*d
  let z := p.radical*q.radical
  have ck : (k:ℝ) = ((p.horizontal:ℝ)-(q.horizontal:ℝ))^2 +
      |(p.radical:ℝ)| + |(q.radical:ℝ)| - 4*(m:ℝ)*d := by
    dsimp [k]
    rw [Int.cast_sub,Int.cast_add,Int.cast_add,Int.cast_pow,Int.cast_sub,
      abs_cast,abs_cast]
    push_cast
    <;> rfl
  have cz : (z:ℝ)=(p.radical:ℝ)*(q.radical:ℝ) := Int.cast_mul _ _
  dsimp only at real
  rw [←ck, ←cz, ←abs_cast] at real
  change (decide (k^2=4*(z.natAbs:ℤ)) &&
    decide ((0<k ↔ 0<z) ∧ (k<0 ↔ z<0)))=true
  apply Bool.and_eq_true.mpr
  constructor
  · apply decide_eq_true
    exact_mod_cast real.1
  · apply decide_eq_true
    exact_mod_cast real.2

#print axioms actual_match
end Erdos132.ThirdGradeGeometry
