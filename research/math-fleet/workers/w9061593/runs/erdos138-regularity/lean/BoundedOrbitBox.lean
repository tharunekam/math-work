import OrbitBoxBound

namespace E138Regularity.Higher

open Lean.Grind Std

/-- Cardinality as a sum of ones in the coefficient ring. -/
def orbitCard {X R : Type} [CommSemiring R] (xs : List X) : R := orbitSum xs (fun _ => 1)

private theorem pairs_card {X R : Type} [CommSemiring R] (xs : List X) :
    (orbitCard (R:=R) (orbitPairs xs))=orbitCard (R:=R) xs ^ 2 := by
  rw [orbitCard,orbitSum_pairs]
  let N := orbitCard (R:=R) xs
  change orbitSum xs (fun _ => N)=N^2
  have h := orbitTotal_map_mul_left xs (fun _ => (1:R)) N
  change orbitSum xs (fun _ => N*1)=N*N at h
  simpa only [Semiring.mul_one,Semiring.pow_two] using h

private theorem bounded_sum {X R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (xs : List X) (f : X → R) (cap : ∀ x, f x ≤ 1) :
    orbitSum xs f ≤ orbitCard (R:=R) xs := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons x xs ih => exact OrderedAdd.add_le_add (cap x) ih

variable {C R : Type} [CommSemiring C] [CommRing R]
  [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem star_product_normSq (m : OrbitCoordinateModel C R) (a b : C) :
    m.normSq (m.star a*b)=m.normSq a*m.normSq b := by
  dsimp [OrbitCoordinateModel.normSq]
  rw [m.mul_pair,m.star_pair]
  dsimp [orbitNormSq,orbitProductRe,orbitProductIm]
  grind

/-- Finite box inequality for arbitrary bounded weights. For a uniform
average this is exactly |E u(x)v(y)A(x,y)|^4 bounded above by the real
four-corner average of A. -/
theorem finite_bounded_orbit_box {X Y : Type} (m : OrbitCoordinateModel C R)
    (xs : List X) (ys : List Y) (u : X → C) (v : Y → C) (A : X → Y → C)
    (hu : ∀ x, m.normSq (u x) ≤ 1) (hv : ∀ y, m.normSq (v y) ≤ 1) :
    let T := orbitSum xs (fun x => u x*orbitSum ys (fun y => v y*A x y))
    let E := orbitSum ys (fun y => orbitSum ys (fun z => orbitSum xs (fun x => orbitSum xs (fun x' =>
      (m.pair (A x y*m.star (A x z)*m.star (A x' y)*A x' z)).1))))
    (m.normSq T)^2 ≤ (orbitCard (R:=R) xs*orbitCard (R:=R) ys)^2*E := by
  intro T E
  let J := orbitPairs ys
  let Q (p : Y × Y) := orbitSum xs (fun x => m.star (A x p.1)*A x p.2)
  let W (p : Y × Y) := m.star (v p.1)*v p.2
  let a := orbitSum xs (fun x => m.normSq (u x))
  let c := orbitSum J (fun p => m.normSq (W p))
  let n := orbitCard (R:=R) xs
  let k := orbitCard (R:=R) ys
  have raw : (m.normSq T)^2 ≤ a^2*c*E := finite_weighted_orbit_box_bound m xs ys u v A
  have a0 : 0 ≤ a := m.sum_nonneg xs u
  have c0 : 0 ≤ c := m.sum_nonneg J W
  have acap : a ≤ n := bounded_sum xs _ hu
  have n0 : 0 ≤ n := Std.le_trans a0 acap
  have cc : c ≤ k^2 := by
    rw [← pairs_card]
    apply bounded_sum
    intro p
    change m.normSq (m.star (v p.1)*v p.2) ≤ 1
    rw [star_product_normSq]
    have h := OrderedRing.mul_le_mul_of_nonneg_right (hv p.1) (m.normSq_nonneg (v p.2))
    rw [Semiring.one_mul] at h
    exact Std.le_trans h (hv p.2)
  have e0 : 0 ≤ E := by
    have eq := orbit_rectangle_expansion m.star m.star_zero m.star_add m.star_mul m.star_invol xs ys A
    have expansion : orbitSum J (fun p => m.normSq (Q p))=E := by
      rw [m.normSq_sum,show J=orbitPairs ys from rfl,orbitSum_pairs]
      change (m.pair (orbitSum ys (fun y => orbitSum ys (fun z => m.star (Q (y,z))*Q (y,z))))).1 = _
      rw [show orbitSum ys (fun y => orbitSum ys (fun z => m.star (Q (y,z))*Q (y,z))) = _ from eq]
      simp only [m.pair_sum,E]
    rw [← expansion]
    exact m.sum_nonneg J Q
  have aa : a^2 ≤ n^2 := by
    rw [Semiring.pow_two,Semiring.pow_two]
    exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left acap a0)
      (OrderedRing.mul_le_mul_of_nonneg_right acap n0)
  have coeff : a^2*c ≤ (n*k)^2 := by
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_right aa c0
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left cc (show 0 ≤ n^2 from OrderedRing.sq_nonneg)
    have h := Std.le_trans h₁ h₂
    have eq : n^2*k^2=(n*k)^2 := by grind
    rwa [eq] at h
  exact Std.le_trans raw (OrderedRing.mul_le_mul_of_nonneg_right coeff e0)

end E138Regularity.Higher
