import ProjectionSpecialization
import AffineLatticeRare

namespace Erdos132.ProjectionRare

open Finset Erdos132.PlanarGram Erdos132.GaussianDyadic
open OMA.S_erdos_132 (rareDistances)

private theorem norm_zero {x y : Site} (h : normSq x y = 0) : x = y := by
  change (x.1-y.1)^2+(x.2-y.2)^2=0 at h
  have h1 : (x.1-y.1)^2=0 := by linarith [sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]
  have h2 : (x.2-y.2)^2=0 := by linarith [sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]
  apply Prod.ext
  · rcases mul_eq_zero.mp (by simpa only [pow_two] using h1) with q|q <;> exact sub_eq_zero.mp q
  · rcases mul_eq_zero.mp (by simpa only [pow_two] using h2) with q|q <;> exact sub_eq_zero.mp q

/-- An arbitrary finite real coordinate system for which each distance fixes
both absolute gaps transfers to a Gaussian-integer distance-equality model. -/
theorem reflected_coordinates (A : Finset Plane) (X Y : Plane → ℝ)
    (sep : ∀ p ∈ A, ∀ q ∈ A, X p=X q → Y p=Y q → p=q)
    (fold : ∀ p ∈ A, ∀ q ∈ A, ∀ u ∈ A, ∀ v ∈ A, dist p q=dist u v →
      (X p-X q)^2=(X u-X v)^2 ∧ (Y p-Y q)^2=(Y u-Y v)^2) :
    A.card ≤ 2^(rareDistances A).card := by
  classical
  let S := A.image X ∪ A.image Y
  have mx (p : Plane) (hp : p∈A) : X p∈S := mem_union_left _ (mem_image_of_mem _ hp)
  have my' (p : Plane) (hp : p∈A) : Y p∈S := mem_union_right _ (mem_image_of_mem _ hp)
  obtain ⟨f,inj⟩ := ProjectionSpecialization.finite_coordinates S
  let Q := S.image (fun x => f x)
  let T := ∏ q ∈ Q, q.den
  have pos : 0<T := Finset.prod_pos (fun q _ => q.den_pos)
  have tne : (T : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  have lift (q : ℚ) (hq : q ∈ Q) : ∃ z : ℤ, (z : ℚ)=(T : ℚ)*q := by
    have div : q.den ∣ T := dvd_prod_of_mem Rat.den hq
    obtain ⟨m,hm⟩ := div
    refine ⟨q.num*(m : ℤ),?_⟩
    have real_eq : ((q.num*(m : ℤ) : ℤ) : ℝ)=(T : ℝ)*(q : ℝ) := by
      rw [Rat.cast_def,hm]
      push_cast
      have nz : (q.den : ℝ)≠0 := Nat.cast_ne_zero.mpr q.den_ne_zero
      field_simp [nz]
    exact_mod_cast real_eq
  let Z (x : ℝ) : ℤ := if hx : f x∈Q then (lift (f x) hx).choose else 0
  have ez (x : ℝ) (hx : x∈S) : (Z x : ℚ)=(T : ℚ)*f x := by
    have hh : f x∈Q := mem_image_of_mem _ hx
    simpa only [Z,dif_pos hh] using (lift (f x) hh).choose_spec
  let site (p : Plane) : Site := (Z (X p),Z (Y p))
  have sameAxis {x y : ℝ} (hx : x∈S) (hy : y∈S) (same : Z x=Z y) : x=y := by
    apply inj hx hy
    have e := congrArg (fun z : ℤ => (z : ℚ)) same
    change (Z x : ℚ)=(Z y : ℚ) at e
    rw [ez x hx,ez y hy] at e
    exact mul_left_cancel₀ tne e
  have square (p q : Plane) (hp : p∈A) (hq : q∈A) :
      ((normSq (site p) (site q) : ℤ) : ℚ)=(T:ℚ)^2*
      ((f (X p)-f (X q))^2+(f (Y p)-f (Y q))^2) := by
    simp only [normSq,site,Int.cast_add,Int.cast_pow,Int.cast_sub,
      ez _ (mx p hp), ez _ (mx q hq), ez _ (my' p hp), ez _ (my' q hq)]
    ring
  apply AffineLatticeRare.of_equal_lengths A site
  · intro p hp q hq ne hz
    have eq := norm_zero hz
    exact ne (sep p hp q hq (sameAxis (mx p hp) (mx q hq) (congrArg Prod.fst eq))
      (sameAxis (my' p hp) (my' q hq) (congrArg Prod.snd eq)))
  · intro p hp q hq u hu v hv eq
    obtain ⟨ex,ey⟩ := fold p hp q hq u hu v hv eq
    have h : ((normSq (site p) (site q) : ℤ) : ℚ)=((normSq (site u) (site v) : ℤ) : ℚ) := by
      rw [square p q hp hq,square u v hu hv,
        ProjectionSpecialization.projected_square f ex,
        ProjectionSpecialization.projected_square f ey]
    exact_mod_cast h

/-- Only the first gap must be supplied in physical Cartesian coordinates.
The other gap follows from the canonical squared Euclidean distance. -/
theorem horizontal_gap (A : Finset Plane)
    (fixed : ∀ p ∈ A, ∀ q ∈ A, ∀ u ∈ A, ∀ v ∈ A, dist p q=dist u v →
      (p 0-q 0)^2=(u 0-v 0)^2) : A.card ≤ 2^(rareDistances A).card := by
  apply reflected_coordinates A (fun p => p 0) (fun p => p 1)
  · intro p _ q _ ex ey
    apply dist_eq_zero.mp
    have z : dist p q^2=(p 0-q 0)^2+(p 1-q 1)^2 := PlanarGram.sqDist_coords p q
    rw [ex,ey] at z
    have zz : dist p q*dist p q=0 := by simpa [pow_two] using z
    rcases mul_eq_zero.mp zz with h|h <;> exact h
  · intro p hp q hq u hu v hv e
    have ex := fixed p hp q hq u hu v hv e
    have h₁ : dist p q^2=(p 0-q 0)^2+(p 1-q 1)^2 := PlanarGram.sqDist_coords p q
    have h₂ : dist u v^2=(u 0-v 0)^2+(u 1-v 1)^2 := PlanarGram.sqDist_coords u v
    rw [e] at h₁
    exact ⟨ex,by linarith only [h₁,h₂,ex]⟩

#print axioms reflected_coordinates
#print axioms horizontal_gap
end Erdos132.ProjectionRare
