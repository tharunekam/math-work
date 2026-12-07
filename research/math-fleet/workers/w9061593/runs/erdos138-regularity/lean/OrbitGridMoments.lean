import BoundedOrbitBox
import OrbitGridProducts

namespace E138Regularity.Higher

open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem sum_zero {I : Type} (xs : List I) : orbitSum xs (fun _ => (0:R))=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 0+orbitSum xs (fun _ => (0:R))=0
    rw [ih,Semiring.add_zero]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem orbitSum_exchange {I J : Type} (xs : List I) (ys : List J) (f : I → J → R) :
    orbitSum xs (fun x => orbitSum ys (f x)) = orbitSum ys (fun y => orbitSum xs (fun x => f x y)) := by
  have p := orbit_grid_transpose xs ys f
  have e := p.foldr_eq' (f:=(·+·)) (fun a _ b _ z => by
    rw [← Semiring.add_assoc,Semiring.add_comm b a,Semiring.add_assoc]) (0:R)
  change orbitTotal _=orbitTotal _ at e
  simpa only [orbitTotal_flatMap,orbitSum] using e

private theorem square_mean {I : Type} (xs : List I) (f : I → R) :
    (orbitSum xs f)^2 ≤ orbitCard (R:=R) xs * orbitSum xs (fun i => (f i)^2) := by
  have cs := finite_complex_cauchy_schwarz xs (fun _ => ((1,0):R×R)) (fun i => (f i,0))
  have val (i : I) : orbitProductRe ((1,0):R×R) (f i,0)=f i := by dsimp [orbitProductRe]; grind
  have imag (i : I) : orbitProductIm ((1,0):R×R) (f i,0)=0 := by dsimp [orbitProductIm]; grind
  have a : orbitNormSq ((1,0):R×R)=1 := by dsimp [orbitNormSq]; grind
  have b (i : I) : orbitNormSq (f i,(0:R))=(f i)^2 := by dsimp [orbitNormSq]; grind
  have z : (0:R)^2=0 := by grind
  simpa only [val,imag,a,b,sum_zero,z,Semiring.add_zero,orbitCard] using cs

def orbitGridMoment {X Y : Type} (A : X → Y → R) (U : List (List X)) (V : List (List Y)) : R :=
  orbitSum U (fun u => orbitSum V (orbitGridWeight A u))

theorem double_orbit_columns {X Y : Type} (A : X → Y → R) (U : List (List X)) (V : List (List Y)) :
    (orbitGridMoment A U V)^2 ≤ orbitCard (R:=R) U * orbitGridMoment A U (doubleOrbitTuples V) := by
  have h := square_mean U (fun u => orbitSum V (orbitGridWeight A u))
  have col (u : List X) := orbitSum_double_tuples V (orbitGridWeight A u) (orbitGridWeight_cols A u)
  simpa only [orbitGridMoment,col] using h

theorem double_orbit_rows {X Y : Type} (A : X → Y → R) (U : List (List X)) (V : List (List Y)) :
    (orbitGridMoment A U V)^2 ≤ orbitCard (R:=R) V * orbitGridMoment A (doubleOrbitTuples U) V := by
  have h := square_mean V (fun v => orbitSum U (fun u => orbitGridWeight A u v))
  have row (v : List Y) := orbitSum_double_tuples U (fun u => orbitGridWeight A u v)
    (fun a b => orbitGridWeight_rows A a b v)
  unfold orbitGridMoment
  rw [orbitSum_exchange U V,orbitSum_exchange (doubleOrbitTuples U) V]
  simpa only [row] using h

/-- Doubling both tuple families raises the normalized real grid moment
to the fourth power. In particular a positive 2-by-2 rectangle density
implies a quantitative 4-by-4, sixteen-edge grid density. -/
theorem double_orbit_grid_moment {X Y : Type} (A : X → Y → R) (U : List (List X)) (V : List (List Y)) :
    (orbitGridMoment A U V)^4 ≤ (orbitCard (R:=R) U)^2*(orbitCard (R:=R) V)^2 *
      orbitGridMoment A (doubleOrbitTuples U) (doubleOrbitTuples V) := by
  let t := orbitGridMoment A U V
  let b := orbitGridMoment A U (doubleOrbitTuples V)
  let e := orbitGridMoment A (doubleOrbitTuples U) (doubleOrbitTuples V)
  let n := orbitCard (R:=R) U
  let k := orbitCard (R:=R) V
  have first : t^2 ≤ n*b := double_orbit_columns A U V
  have card : orbitCard (R:=R) (doubleOrbitTuples V)=k^2 :=
    orbitSum_double_tuples V (fun _ => (1:R)) (fun _ _ => (Semiring.one_mul _).symm)
  have second : b^2 ≤ k^2*e := by
    have h := double_orbit_rows A U (doubleOrbitTuples V)
    rwa [card] at h
  have t0 : 0 ≤ t^2 := OrderedRing.sq_nonneg
  have ub0 := Std.le_trans t0 first
  have sq1 := OrderedRing.mul_le_mul_of_nonneg_left first t0
  have sq2 := OrderedRing.mul_le_mul_of_nonneg_right first ub0
  have sq := Std.le_trans sq1 sq2
  have n2 : 0 ≤ n^2 := OrderedRing.sq_nonneg
  have mult := OrderedRing.mul_le_mul_of_nonneg_left second n2
  change t^4 ≤ n^2*k^2*e
  calc
    _ = t^2*t^2 := by grind
    _ ≤ (n*b)*(n*b) := sq
    _ = n^2*b^2 := by grind
    _ ≤ n^2*(k^2*e) := mult
    _ = _ := (Semiring.mul_assoc _ _ _).symm

end E138Regularity.Higher
