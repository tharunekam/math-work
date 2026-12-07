import SixteenOrbitGrid
import CyclicOrbitTransport

namespace E138Regularity.Higher

open Lean.Grind Std

/-- The real part of a complex orbit model preserves the complete real
derivative correlation, including every starting point and each zero. -/
theorem real_projection_preserves_orbit_test {I C R : Type} [CommSemiring C] [CommRing R]
    (m : OrbitCoordinateModel C R) (realEmbed : R → C) (embed : ∀ r, m.pair (realEmbed r)=(r,0))
    (xs : List I) (F : I → R) (K : I → C) :
    (m.pair (orbitSum xs (fun x => realEmbed (F x)*K x))).1 =
      orbitSum xs (fun x => F x*(m.pair (K x)).1) := by
  rw [m.pair_sum]
  apply congrArg (orbitSum xs)
  funext x
  rw [m.mul_pair,embed]
  dsimp [orbitProductRe]
  grind

/-- A change of variables identifies the derivative correlation over (h,x)
with a rank-one edge correlation over independent cyclic positions (x,y). -/
theorem cyclic_derivative_shear {n : Nat} [NeZero n] {R : Type} [CommSemiring R]
    (g : Fin n → R) (K : Fin n → Fin n → R) :
    let xs := List.finRange n
    orbitSum xs (fun h => orbitSum xs (fun x => g x*g (x+h)*K h x)) =
      orbitSum xs (fun x => g x*orbitSum xs (fun y => g y*K (y-x) x)) := by
  intro xs
  have swap :
      orbitSum xs (fun h => orbitSum xs (fun x => g x*g (x+h)*K h x)) =
      orbitSum xs (fun x => orbitSum xs (fun h => g x*g (x+h)*K h x)) := by
    have p := orbit_grid_transpose xs xs (fun h x => g x*g (x+h)*K h x)
    have e := p.foldr_eq' (f:=(·+·)) (fun a _ b _ z => by
      rw [← Semiring.add_assoc,Semiring.add_comm b a,Semiring.add_assoc]) (0:R)
    change orbitTotal _=orbitTotal _ at e
    simpa only [orbitTotal_flatMap,orbitSum] using e
  rw [swap]
  apply congrArg (orbitSum xs)
  funext x
  have p := (cyclic_translation_perm n x).map (fun y => g x*(g y*K (y-x) x))
  have e := p.foldr_eq' (f:=(·+·)) (fun a _ b _ z => by
    rw [← Semiring.add_assoc,Semiring.add_comm b a,Semiring.add_assoc]) (0:R)
  have sub (h : Fin n) : (x+h)-x=h := by grind
  have add (h : Fin n) : h+x=x+h := by grind
  change orbitTotal _=orbitTotal _ at e
  simp only [List.map_map,Function.comp_def,sub,add] at e
  change orbitSum xs (fun h => g x*g (x+h)*K h x) = _
  have f : (fun h => g x*g (x+h)*K h x)=(fun h => g x*(g (x+h)*K h x)) := by
    funext h
    exact Semiring.mul_assoc _ _ _
  rw [f]
  exact e.trans (orbitTotal_map_mul_left xs (fun y => g y*K (y-x) x) (g x))

/-- For any bounded real g on the actual finite cyclic group, the
sixteenth power of its derivative-test signal controls the 4-by-4 grid
of the same tests. The row directions of the orbit models may vary. -/
theorem cyclic_derivative_sixteen_grid {n : Nat} [NeZero n] {R : Type} [CommRing R]
    [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (g : Fin n → R) (K : Fin n → Fin n → R) (hg : ∀ x, (g x)^2 ≤ 1) :
    let xs := List.finRange n
    let signal := orbitSum xs (fun h => orbitSum xs (fun x => g x*g (x+h)*K h x))
    signal^16 ≤ (orbitCard (R:=R) xs * orbitCard (R:=R) xs)^12 *
      orbitGridMoment (fun x y => K (y-x) x) (orbitRowQuads xs) (orbitRowQuads xs) := by
  intro xs signal
  have h := sixteen_orbit_grid_bound xs xs g g (fun x y => K (y-x) x) hg hg
  have e : signal=orbitSum xs (fun x => g x*orbitSum xs (fun y => g y*K (y-x) x)) :=
    cyclic_derivative_shear g K
  rwa [e]

end E138Regularity.Higher
