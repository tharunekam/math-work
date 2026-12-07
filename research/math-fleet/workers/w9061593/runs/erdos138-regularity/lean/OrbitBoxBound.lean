import OrbitCoordinateModel

namespace E138Regularity.Higher

open Lean.Grind Std

def orbitPairs {X : Type} (xs : List X) : List (X × X) :=
  xs.flatMap (fun x => xs.map (fun y => (x,y)))

theorem orbitSum_pairs {X R : Type} [CommSemiring R] (xs : List X) (f : X × X → R) :
    orbitSum (orbitPairs xs) f = orbitSum xs (fun x => orbitSum xs (fun y => f (x,y))) := by
  unfold orbitPairs orbitSum
  rw [List.map_flatMap,orbitTotal_flatMap]
  simp only [List.map_map,Function.comp_def]

variable {C R : Type} [CommSemiring C] [CommRing R]
  [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem square_mono {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b) : a^2 ≤ b^2 := by
  rw [Semiring.pow_two,Semiring.pow_two]
  exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left h ha)
    (OrderedRing.mul_le_mul_of_nonneg_right h hb)

/-- The rank-one observation is bounded by the fourth corner moment,
with unnormalized finite sums and the actual norms of the two weights.
No finite-dimensional spectral theorem or positivity of the tests is assumed. -/
theorem finite_weighted_orbit_box_bound {X Y : Type} (m : OrbitCoordinateModel C R)
    (xs : List X) (ys : List Y) (u : X → C) (v : Y → C) (A : X → Y → C) :
    let B (x : X) := orbitSum ys (fun y => v y*A x y)
    let W (p : Y × Y) := m.star (v p.1)*v p.2
    let T := orbitSum xs (fun x => u x*B x)
    (m.normSq T)^2 ≤ (orbitSum xs (fun x => m.normSq (u x)))^2 *
      orbitSum (orbitPairs ys) (fun p => m.normSq (W p)) *
      orbitSum ys (fun y => orbitSum ys (fun z => orbitSum xs (fun x => orbitSum xs (fun x' =>
        (m.pair (A x y*m.star (A x z)*m.star (A x' y)*A x' z)).1)))) := by
  intro B W T
  let J := orbitPairs ys
  let Q (p : Y × Y) := orbitSum xs (fun x => m.star (A x p.1)*A x p.2)
  let S := orbitSum J (fun p => W p*Q p)
  let a := orbitSum xs (fun x => m.normSq (u x))
  let b := orbitSum xs (fun x => m.normSq (B x))
  let c := orbitSum J (fun p => m.normSq (W p))
  let d := orbitSum J (fun p => m.normSq (Q p))
  have first : m.normSq T ≤ a*b := m.complex_cs xs u B
  have second : m.normSq S ≤ c*d := m.complex_cs J W Q
  have firstNonnegative : 0 ≤ a*b := OrderedRing.mul_nonneg (m.sum_nonneg xs u) (m.sum_nonneg xs B)
  have h : (m.normSq T)^2 ≤ a^2*b^2 := by
    have l := square_mono (m.normSq_nonneg T) firstNonnegative first
    have e : (a*b)^2=a^2*b^2 := by grind
    rwa [e] at l
  have gram : b=(m.pair S).1 := by
    dsimp only [b,S,J]
    rw [m.normSq_sum,orbitSum_pairs]
    apply congrArg (fun z => (m.pair z).1)
    exact weighted_orbit_gram_identity m.star m.star_zero m.star_add m.star_mul xs ys v A
  have realBound : (m.pair S).1^2 ≤ m.normSq S := by
    have hi : 0 ≤ (m.pair S).2^2 := OrderedRing.sq_nonneg
    dsimp [OrbitCoordinateModel.normSq,orbitNormSq]
    grind
  have bBound : b^2 ≤ c*d := by rw [gram]; exact Std.le_trans realBound second
  have a2 : 0 ≤ a^2 := OrderedRing.sq_nonneg
  have product : a^2*b^2 ≤ a^2*(c*d) := OrderedRing.mul_le_mul_of_nonneg_left bBound a2
  have expand : d = orbitSum ys (fun y => orbitSum ys (fun z => orbitSum xs (fun x => orbitSum xs
      (fun x' => (m.pair (A x y*m.star (A x z)*m.star (A x' y)*A x' z)).1)))) := by
    dsimp only [d,J]
    rw [m.normSq_sum,orbitSum_pairs]
    have eq := orbit_rectangle_expansion m.star m.star_zero m.star_add m.star_mul m.star_invol xs ys A
    change (m.pair (orbitSum ys (fun y => orbitSum ys (fun z =>
      m.star (Q (y,z)) * Q (y,z))))).1 = _
    rw [show orbitSum ys (fun y => orbitSum ys (fun z => m.star (Q (y,z))*Q (y,z))) = _ from eq]
    simp only [m.pair_sum]
  have g := Std.le_trans h product
  rw [← Semiring.mul_assoc,expand] at g
  exact g

end E138Regularity.Higher
