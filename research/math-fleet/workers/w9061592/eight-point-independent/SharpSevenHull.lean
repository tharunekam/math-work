import SharpSevenGeometry

/-! The integer witness gives an actual convex-hull obstruction in the real plane. -/

namespace EightPentagon.SharpSeven

def point (i : Fin 7) : ℝ × ℝ := ((i.val : ℝ), (y i : ℝ))

private theorem barycentric_coord (A B C x y z p : ℝ) (hab : 0 < A+B) (h : 0 < A+B+C)
    (eqn : (A+B+C)*p = A*x+B*y+C*z) :
    (A+B)/(A+B+C)*(A/(A+B)*x+B/(A+B)*y) + C/(A+B+C)*z = p := by
  calc
    _ = (A*x+B*y+C*z)/(A+B+C) := by field_simp [ne_of_gt hab, ne_of_gt h] <;> ring
    _ = p := (div_eq_iff (ne_of_gt h)).2 (by linarith)

/-- Every five-subset contains a point in the real convex hull of its other four points. -/
theorem every_five_fails_convex_position (S : Finset (Fin 7)) (hS : S.card = 5) :
    ∃ p ∈ S, point p ∈ convexHull ℝ (point '' (↑(S.erase p) : Set (Fin 7))) := by
  obtain ⟨p,hp,a,ha,b,hb,c,hc,hpa,hpb,hpc,A,B,C,hA,hB,hC,hx,hy⟩ :=
    every_five_has_interior_point S hS
  refine ⟨p,hp,?_⟩
  let K := convexHull ℝ (point '' (↑(S.erase p) : Set (Fin 7)))
  have mem (i : Fin 7) (hi : i ∈ S) (hne : i ≠ p) : point i ∈ K :=
    (subset_convexHull ℝ _) ⟨i, Finset.mem_erase.mpr ⟨hne,hi⟩, rfl⟩
  have hconv : Convex ℝ K := convex_convexHull ℝ _
  have apos : 0 < (A:ℝ) := by exact_mod_cast hA
  have bpos : 0 < (B:ℝ) := by exact_mod_cast hB
  have cpos : 0 < (C:ℝ) := by exact_mod_cast hC
  have hab : 0 < (A:ℝ)+B := by positivity
  have habc : 0 < (A:ℝ)+B+C := by positivity
  let α : ℝ := A / ((A:ℝ)+B)
  let β : ℝ := B / ((A:ℝ)+B)
  let γ : ℝ := ((A:ℝ)+B) / ((A:ℝ)+B+C)
  let δ : ℝ := C / ((A:ℝ)+B+C)
  have mid : α • point a + β • point b ∈ K :=
    hconv (mem a ha hpa.symm) (mem b hb hpb.symm)
      (by dsimp [α]; positivity) (by dsimp [β]; positivity)
      (by dsimp [α,β]; rw [← add_div, div_self (ne_of_gt hab)])
  have combo : γ • (α • point a + β • point b) + δ • point c ∈ K :=
    hconv mid (mem c hc hpc.symm)
      (by dsimp [γ]; positivity) (by dsimp [δ]; positivity)
      (by dsimp [γ,δ]; rw [← add_div, div_self (ne_of_gt habc)])
  have eqp : γ • (α • point a + β • point b) + δ • point c = point p := by
    apply Prod.ext
    · apply barycentric_coord (A:ℝ) B C a.val b.val c.val p.val hab habc
      exact_mod_cast hx
    · apply barycentric_coord (A:ℝ) B C (y a) (y b) (y c) (y p) hab habc
      exact_mod_cast hy
  exact eqp ▸ combo

#print axioms every_five_fails_convex_position

end EightPentagon.SharpSeven
