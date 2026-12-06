import Apex
import ThreeSigns
import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1

/-! A positive apex below the distinguished sixteen-point configuration gives
an actual six-gon whenever the coloring is realized by planar determinants.
The four-point support and Carathéodory arguments are the canonical ones. -/

namespace E107Joint

open E107Geometry EuclideanGeometry
open scoped Classical EuclideanGeometry

theorem convex_six_of_apex_three_signs {n : Nat} (e : Fin 16 ↪o Fin n)
    {g : Coloring n} (hp : Packet g) {v : Fin n} (below : ∀ i, v < e i)
    (apex : ∀ b c, v < b → b < c → g v b c = true)
    (first : g (e 6) (e 7) (e 8) = true) (second : g (e 6) (e 7) (e 9) = false)
    (third : g (e 4) (e 5) (e 6) = true) :
    ∃ S : Finset (Fin n), S.card = 6 ∧ ConvexOrder g S :=
  convex_six_of_apex_and_outcomes e hp below apex
    (three_sign_classification (restrict e g) (packet_restrict e hp) first second third)

theorem polygon_of_convex_order {n k : Nat} {g : Coloring n} {P : Set ℝ²}
    (p : Fin n ↪ ℝ²) (inside : ∀ i, p i ∈ P) (gp : NonTrilinear P)
    (x y : ℝ² →ₗ[ℝ] ℝ) (D : ℝ² → ℝ² → ℝ² → ℝ)
    (det : ∀ a b c, D a b c = (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a))
    (realized : ∀ i j l, i < j → j < l →
      D (p i) (p j) (p l) ≠ 0 ∧ g i j l = decide (0 < D (p i) (p j) (p l)))
    {U : Finset (Fin n)} (size : U.card = k) (order : ConvexOrder g U) :
    HasConvexNGon k P := by
  apply E107Image.polygon_of_ordered_four p U size (fun i _ => inside i) gp
  intro a ha b hb c hc d hd ab bc cd
  have abc := realized a b c ab bc
  have abd := realized a b d ab (bc.trans cd)
  have acd := realized a c d (ab.trans bc) cd
  have bcd := realized b c d bc cd
  obtain ⟨left, right⟩ := order a ha b hb c hc d hd ab bc cd
  exact E107Signs.convex_of_signs x y D det (p a) (p b) (p c) (p d)
    (p.injective.ne ab.ne) (p.injective.ne cd.ne) abc.1 abd.1 acd.1 bcd.1
    (decide_eq_decide.mp (abc.2.symm.trans (left.trans abd.2)))
    (decide_eq_decide.mp (acd.2.symm.trans (right.trans bcd.2)))

theorem planar_hexagon_of_apex_three_signs {n : Nat} (e : Fin 16 ↪o Fin n)
    {g : Coloring n} (hp : Packet g) {v : Fin n} (below : ∀ i, v < e i)
    (apex : ∀ b c, v < b → b < c → g v b c = true)
    (first : g (e 6) (e 7) (e 8) = true) (second : g (e 6) (e 7) (e 9) = false)
    (third : g (e 4) (e 5) (e 6) = true)
    {P : Set ℝ²} (p : Fin n ↪ ℝ²) (inside : ∀ i, p i ∈ P) (gp : NonTrilinear P)
    (x y : ℝ² →ₗ[ℝ] ℝ) (D : ℝ² → ℝ² → ℝ² → ℝ)
    (det : ∀ a b c, D a b c = (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a))
    (realized : ∀ i j l, i < j → j < l →
      D (p i) (p j) (p l) ≠ 0 ∧ g i j l = decide (0 < D (p i) (p j) (p l))) :
    HasConvexNGon 6 P := by
  obtain ⟨S, size, order⟩ := convex_six_of_apex_three_signs e hp below apex first second third
  exact polygon_of_convex_order p inside gp x y D det realized size order

end E107Joint

#print axioms E107Joint.convex_six_of_apex_three_signs
#print axioms E107Joint.polygon_of_convex_order
#print axioms E107Joint.planar_hexagon_of_apex_three_signs
