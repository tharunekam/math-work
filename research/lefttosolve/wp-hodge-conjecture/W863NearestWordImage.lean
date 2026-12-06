import W863NearestCoordinateFormula
import W863PlanePresentation
import W863RealConeParameters

/-! # Scaled pivot-column images of polynomial nearest words

Real matrix coordinates range over all complex matrices. A universal real
coordinate block therefore tests every competitor in the nearest-word formula. -/

namespace W863NearestWordImage

open OMA.S_wp_hodge_conjecture W863RealEquations W863ProjectiveEuclidean
open W863PlanePresentation W863VertexRounding W863RealConeParameters
open W863NearestRepresentatives W863NearestCoordinateFormula
open W863PolynomialPullback W863PolynomialClosure MvPolynomial

variable {n j m : ℕ}

private def matrix (b : Index n → ℝ) : HSpace n := fun i => ⟨b (false,i), b (true,i)⟩

private theorem coordinates_matrix (b : Index n → ℝ) : realCoordinates (matrix b) = b := by
  funext i
  rcases i with ⟨flag,i⟩
  cases flag <;> rfl

private theorem matrix_coordinates (B : HSpace n) : matrix (realCoordinates B) = B := by
  funext i
  exact Complex.ext rfl rfl

private theorem affine_coordinates (v : Fin (j+1) → HSpace n) (t : BarySimplex j) :
    realCoordinates (affineSimplex v t) = query v t.val := by
  funext i
  let L : HSpace n →ₗ[ℝ] ℝ :=
    (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Index n => ℝ) i).comp (e n).toContinuousLinearMap.toLinearMap
  change L (∑ h, t.val h • v h) = ∑ h, t.val h * L (v h)
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem column_coordinate (B : HSpace n) (p : Fin (n+1)) (a : Bool × Fin (n+1)) :
    realCoordinates (column B p) a = realCoordinates B (columnIndex p a) := by
  obtain ⟨flag,i⟩ := a
  cases flag <;> rfl

private theorem distance_coordinates (v : Fin (j+1) → HSpace n) (t : BarySimplex j)
    (B : HSpace n) :
    W863ProjectiveNearest.squaredDistance (affineSimplex v t) B =
      distance (query v t.val) (realCoordinates B) := by
  unfold W863ProjectiveNearest.squaredDistance distance
  rw [affine_coordinates]

private theorem nearest_coordinates {P : Finset (MvPolynomial (Index n) ℝ)}
    {v : Fin (j+1) → HSpace n} {s : Simplex j (HSpace n)} (hs : IsNearestWord P v s)
    (t : BarySimplex j) (b : Index n → ℝ) :
    locus P b ∧ minimum P (query v t.val) b ↔ matrix b = s t := by
  rw [hs t (matrix b)]
  constructor
  · rintro ⟨hb, hmin⟩
    refine ⟨?_, fun C hC => ?_⟩
    · change locus P (realCoordinates (matrix b))
      rwa [coordinates_matrix]
    · rw [distance_coordinates, distance_coordinates, coordinates_matrix]
      exact hmin (realCoordinates C) hC
  · rintro ⟨hb, hmin⟩
    refine ⟨?_, fun c hc => ?_⟩
    · change locus P (realCoordinates (matrix b)) at hb
      rwa [coordinates_matrix] at hb
    · have mem : matrix c ∈ W863ClosestTube.equationLocus P := by
        change locus P (realCoordinates (matrix c))
        rwa [coordinates_matrix]
      have bound := hmin (matrix c) mem
      simpa only [distance_coordinates, coordinates_matrix] using bound

private abbrev Witness (n j : ℕ) := Fin (j+1) ⊕ (Index n ⊕ Unit)

theorem tupleImage_presented {P : Finset (MvPolynomial (Index n) ℝ)}
    {v : Fin (j+1) → HSpace n} {s : Simplex j (HSpace n)} (hs : IsNearestWord P v s)
    (p : Fin (n+1)) (a : Fin m → Bool × Fin (n+1)) :
    Presented (fun x => x ∈ tupleImage (fun t : BarySimplex j => column (s t) p) a) := by
  let xvar (i : Fin m) : MvPolynomial (Fin m ⊕ Witness n j) ℝ := X (.inl i)
  let tvar (i : Fin (j+1)) : MvPolynomial (Fin m ⊕ Witness n j) ℝ := X (.inr (.inl i))
  let bvar (i : Index n) : MvPolynomial (Fin m ⊕ Witness n j) ℝ := X (.inr (.inr (.inl i)))
  let lvar : MvPolynomial (Fin m ⊕ Witness n j) ℝ := X (.inr (.inr (.inr ())))
  have eqs := feasible_presented P v p a xvar tvar bvar lvar
  apply (exists_finiteCoordinates eqs).congr
  intro x
  simp only [xvar, tvar, bvar, lvar, eval_X, Sum.elim_inl, Sum.elim_inr]
  change (∃ w : Witness n j → ℝ, feasible P v p a x (fun i => w (.inl i))
    (fun i => w (.inr (.inl i))) (w (.inr (.inr ())))) ↔ _
  constructor
  · rintro ⟨w,hpos,hsum,hb,hmin,hx⟩
    let t : BarySimplex j := ⟨fun i => w (.inl i), hpos, hsum⟩
    let b := fun i : Index n => w (.inr (.inl i))
    have same : matrix b = s t := (nearest_coordinates hs t b).mp ⟨hb,hmin⟩
    refine ⟨(t,w (.inr (.inr ()))), funext fun i => ?_⟩
    change w (.inr (.inr ())) * realCoordinates (column (s t) p) (a i) = x i
    rw [← same, column_coordinate, coordinates_matrix]
    exact (hx i).symm
  · rintro ⟨⟨t,l⟩,rfl⟩
    let w : Witness n j → ℝ := Sum.elim t.val (Sum.elim (realCoordinates (s t)) (fun _ => l))
    have nearest := (nearest_coordinates hs t (realCoordinates (s t))).mpr (matrix_coordinates _)
    refine ⟨w, t.property.1, t.property.2, nearest.1, nearest.2, fun i => ?_⟩
    change l * realCoordinates (column (s t) p) (a i) = l * realCoordinates (s t) (columnIndex p (a i))
    rw [column_coordinate]

end W863NearestWordImage
