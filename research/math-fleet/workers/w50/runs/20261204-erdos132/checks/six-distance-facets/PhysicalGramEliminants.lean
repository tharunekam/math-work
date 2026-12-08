import PositiveGramPacketSoundness
import Mathlib.Tactic.NormNum

namespace Erdos132.PositiveGramPacket
open Erdos132.ReflectedSparse
open Erdos132.ReflectedPattern (digit)
open Erdos132.PlanarGram (Plane sqDist)

noncomputable def variables (r : Nat → ℝ) (k : Nat) : ℝ :=
  if k=2 then r 1 else if k=3 then r 2 else if k=5 then r 3 else
  if k=7 then r 4 else if k=11 then r 5 else 0

theorem eval_hue_of_lt_six (r : Nat → ℝ) (unit : r 0=1) (c : Nat) (hc : c<6) :
    eval (variables r) (hue c)=r c := by
  have poss : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 := by omega
  rcases poss with rfl | rfl | rfl | rfl | rfl | rfl
  · change eval (variables r) (constant 1) = r 0
    simpa only [eval_constant,Int.cast_one] using unit.symm
  · change eval (variables r) (indeterminate 2) = r 1
    rw [eval_variable,monomial_prime _ (by decide : Nat.Prime 2)] <;> simp [variables]
  · change eval (variables r) (indeterminate 3) = r 2
    rw [eval_variable,monomial_prime _ (by decide : Nat.Prime 3)] <;> simp [variables]
  · change eval (variables r) (indeterminate 5) = r 3
    rw [eval_variable,monomial_prime _ (by decide : Nat.Prime 5)] <;> simp [variables]
  · change eval (variables r) (indeterminate 7) = r 4
    rw [eval_variable,monomial_prime _ (by decide : Nat.Prime 7)] <;> simp [variables]
  · change eval (variables r) (indeterminate 11) = r 5
    rw [eval_variable,monomial_prime _ (by decide : Nat.Prime 11)] <;> simp [variables]

/-- An ordinary unnormalized real planar equality word satisfies every
univariate constraint emitted by its accepted positive Gram packet. -/
theorem actual_palette_goal (packet : Packet) (grade : valid packet = true)
    (hn : 0 < packet.n) (hk : 0 < packet.k) (hb : packet.k ≤ 6)
    (sites : Nat → Plane) (radius : Nat → ℝ)
    (pos : ∀ c, c < packet.k → 0 < radius c)
    (distinct : ∀ c d, c < packet.k → d < packet.k → c ≠ d → radius c ≠ radius d)
    (edges : ∀ i j, i < packet.n → j < packet.n → i ≠ j →
      sqDist (sites i) (sites j) = radius (digit packet.n packet.word i j % packet.k))
    (index : Nat) (target : Poly) (member : (index,target) ∈ packet.goals) :
    eval (variables (fun c => (radius 0)⁻¹ * radius c)) target = 0 := by
  let a : ℝ := (radius 0)⁻¹
  let norm : Nat → ℝ := fun c => a * radius c
  have base : radius 0 ≠ 0 := ne_of_gt (pos 0 hk)
  have na : a ≠ 0 := inv_ne_zero base
  have unit : norm 0 = 1 := inv_mul_cancel₀ base
  have hue_value (c : Nat) (h : c<packet.k) :
      eval (variables norm) (hue c) = norm c :=
    eval_hue_of_lt_six norm unit c (lt_of_lt_of_le h hb)
  apply physical_goal packet grade (variables norm) (fun i => sites (i % packet.n))
    a _ _ index target member
  · intro i j
    change eval (variables norm) (if i%packet.n=j%packet.n then [] else
      hue (digit packet.n packet.word (i%packet.n) (j%packet.n) % packet.k)) = _
    by_cases h : i%packet.n=j%packet.n
    · rw [if_pos h,h]
      simp [eval,sqDist]
    · rw [if_neg h,hue_value _ (Nat.mod_lt _ hk)]
      exact congrArg (fun z : ℝ => a*z)
        (edges _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h).symm
  · intro f hf
    obtain ⟨j,hj,inside⟩ := List.mem_flatMap.mp hf
    have jlim := List.mem_range.mp hj
    have below : j+1 < packet.k := by omega
    rcases List.mem_cons.mp inside with direct | difference
    · rw [direct,hue_value _ below]
      exact mul_ne_zero na (ne_of_gt (pos _ below))
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp difference
      have ilim := List.mem_range.mp hi
      have ib : i < packet.k := by omega
      rw [eval_sub,hue_value _ below,hue_value _ ib]
      change a * radius (j+1) - a * radius i ≠ 0
      rw [← mul_sub]
      exact mul_ne_zero na (sub_ne_zero.mpr (distinct _ _ below ib (by omega)))

end Erdos132.PositiveGramPacket
#print axioms Erdos132.PositiveGramPacket.actual_palette_goal
