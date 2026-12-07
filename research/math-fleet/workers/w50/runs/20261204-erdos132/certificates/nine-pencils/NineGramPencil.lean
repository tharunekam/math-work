import NineRhombus
import MixedGram

namespace Erdos132.NineGramPencil
open Erdos132.NineRhombus (Site key Realizes)
open Erdos132.RhombusPolarization (Plane)
open Erdos132.MixedGram (det3 entry minor_zero)

/-- The squared lengths on three row and three column sites of the doubled Gram matrix. -/
def cofactor (a b c d e f g h i : ℝ) : ℝ :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

noncomputable def term (w : ℕ) (v : ℕ → ℝ) (a b : Site) : ℝ :=
  v (key w 0 a)+v (key w 0 b)-v (key w a b)

theorem minor {w : ℕ} {points : Site ↪ Plane} {v : ℕ → ℝ}
    (real : Realizes w points v) (a b c d e f : Site) :
    cofactor (term w v a d) (term w v a e) (term w v a f)
      (term w v b d) (term w v b e) (term w v b f)
      (term w v c d) (term w v c e) (term w v c f)=0 := by
  let r : Fin 3 → Site := fun i => if i=0 then a else if i=1 then b else c
  let s : Fin 3 → Site := fun i => if i=0 then d else if i=1 then e else f
  have eqv (x y : Site) : entry (points 0) (points x) (points y)=term w v x y := by
    simp only [entry,Erdos132.PlanarGram.sqDist,term,real]
  have h := minor_zero (points 0) (fun i => points (r i)) (fun i => points (s i))
  simpa [det3,cofactor,eqv,r,s] using h

theorem positive {w : ℕ} {points : Site ↪ Plane} {v : ℕ → ℝ} (real : Realizes w points v)
    {i j : Site} (ij : i≠j) : 0<v (key w i j) := by
  rw [←real i j]
  exact sq_pos_of_pos (dist_pos.mpr (points.injective.ne ij))

end Erdos132.NineGramPencil
#print axioms Erdos132.NineGramPencil.minor
#print axioms Erdos132.NineGramPencil.positive
