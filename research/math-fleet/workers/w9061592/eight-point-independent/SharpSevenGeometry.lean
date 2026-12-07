import SharpSeven

/-! Strict integer barycentric certificates for every five-subset of the seven points. -/

namespace EightPentagon.SharpSeven

private structure Triangle where
  p : Fin 7
  a : Fin 7
  b : Fin 7
  c : Fin 7
deriving DecidableEq

private def triangles : List Triangle :=
  [⟨2,0,1,4⟩, ⟨2,0,1,5⟩, ⟨3,0,1,5⟩, ⟨3,0,2,5⟩, ⟨3,0,4,6⟩,
   ⟨2,1,4,3⟩, ⟨2,1,6,3⟩, ⟨5,1,4,6⟩, ⟨5,2,4,6⟩]

private def certifies (S : Finset (Fin 7)) (q : Triangle) : Bool := decide
  (q.p ∈ S ∧ q.a ∈ S ∧ q.b ∈ S ∧ q.c ∈ S ∧ q.p ≠ q.a ∧ q.p ≠ q.b ∧ q.p ≠ q.c ∧
     0 < det q.b q.c q.p ∧ 0 < det q.c q.a q.p ∧ 0 < det q.a q.b q.p)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem triangles_cover : ∀ S ∈ (Finset.univ : Finset (Fin 7)).powerset, S.card = 5 →
    triangles.any (certifies S) = true := by decide

/-- In every five-subset one point is a strictly positive barycentric combination
of three other points. The two equalities are the cleared coordinate equations. -/
theorem every_five_has_interior_point (S : Finset (Fin 7)) (hS : S.card = 5) :
    ∃ p ∈ S, ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, p ≠ a ∧ p ≠ b ∧ p ≠ c ∧
      ∃ A B C : ℤ, 0 < A ∧ 0 < B ∧ 0 < C ∧
        (A + B + C) * (p.val : ℤ) = A * a.val + B * b.val + C * c.val ∧
        (A + B + C) * y p = A * y a + B * y b + C * y c := by
  have hs := triangles_cover S (Finset.mem_powerset.mpr (Finset.subset_univ S)) hS
  obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hs
  simp only [certifies, decide_eq_true_eq] at hq
  obtain ⟨hp, ha, hb, hc, hpa, hpb, hpc, hA, hB, hC⟩ := hq
  refine ⟨q.p, hp, q.a, ha, q.b, hb, q.c, hc, hpa, hpb, hpc,
    det q.b q.c q.p, det q.c q.a q.p, det q.a q.b q.p, hA, hB, hC, ?_, ?_⟩
  all_goals unfold det; ring

#print axioms every_five_has_interior_point

end EightPentagon.SharpSeven
