import FormalConjectures.ErdosProblems.«661»

namespace W32ThinFrontierWitness

def A : Finset (ℤ × ℤ) := {(7,-1),(-5,-9),(9,8),(-6,9),(17,6),(-8,-18),(17,19),(2,-19),(-22,-18),(-24,-15),(23,19),(-24,-6),(24,6),(-25,-15),(1,23),(-24,-22),(15,-12),(-25,-22),(-3,22),(16,-12),(-24,1),(-9,-28),(-2,-26),(24,26)}
def B : Finset (ℤ × ℤ) := {(-4,-9),(6,9),(8,-1),(9,9),(11,8),(10,-1),(-12,-9),(11,-1),(0,-15),(-7,-18),(-17,-1),(-18,-1),(16,19),(-1,-19),(-21,-18),(22,6),(22,19),(-14,12),(22,26),(-7,21),(21,28),(-1,-26),(9,-20),(-11,19)}
def sq (a b : ℤ × ℤ) : ℤ :=
  (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2
def labels : Finset ℤ := (A.product B).image (fun z => sq z.1 z.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem exact_palette : A.card=24 ∧ B.card=24 ∧ Disjoint A B ∧
    labels.card=276 ∧ 823 ∈ labels := by decide

theorem strict_product : (5:ℕ)^5 * 823^6 < 7^20 * 13^4 := by norm_num

end W32ThinFrontierWitness
