import Std

namespace TernaryHostGram

/-- Count symbols for the intersection of a vector host with a fixed
projective solid. The right-hand multiplicity term counts the short cap. -/
theorem disjoint_host_identity (n0 n1 n2 n3 w : Int)
    (hosts : n0 + n1 + n2 + n3 = 109)
    (incidences : n1 + 4 * n2 + 13 * n3 = 40 + 3 * w) :
    n0 = 3 * (23 + n2 + 4 * n3 - w) := by omega

theorem three_dvd_disjoint_hosts (n0 n1 n2 n3 w : Int)
    (hosts : n0 + n1 + n2 + n3 = 109)
    (incidences : n1 + 4 * n2 + 13 * n3 = 40 + 3 * w) : 3 ∣ n0 :=
  ⟨23 + n2 + 4 * n3 - w, disjoint_host_identity n0 n1 n2 n3 w hosts incidences⟩

def basis : List (List Nat) :=
  [[1,0,0,1,0,0,2,2,2,1], [0,1,0,2,0,0,0,1,0,2],
   [0,0,1,1,0,0,0,2,2,0], [0,0,0,0,1,0,2,2,0,1],
   [0,0,0,0,0,1,1,1,1,0]]

def dot (u v : List Nat) : Nat :=
  (List.zipWith (fun a b => a * b) u v).sum % 3

theorem complementary_gram :
    basis.map (fun v => basis.map (fun w => dot v w)) =
      [[0,0,0,0,0], [0,1,1,1,1], [0,1,1,1,1], [0,1,1,1,1], [0,1,1,1,1]] := by decide

def annihilates (coeff : List Nat) : Bool :=
  (basis.map (fun v => basis.map (fun w => dot v w))).all (fun row => dot coeff row == 0)

/-- The five coordinates in the product basis have a four-dimensional
orthogonal radical. The first coordinate is free. -/
theorem complementary_radical :
    ∀ a b c d e : Fin 3,
      annihilates [a.val,b.val,c.val,d.val,e.val] =
        decide ((b.val + c.val + d.val + e.val) % 3 = 0) := by decide

end TernaryHostGram

#print axioms TernaryHostGram.disjoint_host_identity
#print axioms TernaryHostGram.three_dvd_disjoint_hosts
#print axioms TernaryHostGram.complementary_gram
#print axioms TernaryHostGram.complementary_radical
