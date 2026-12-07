import Mathlib

namespace Erdos132.RobustPencilIncidence
open Finset
open scoped Classical

/-- Each incidence above the first at a site can be charged to two distinct
ordered centre pairs. -/
private theorem row_inequality (m : ℕ) : 2*m ≤ 2+m*(m-1) := by
  cases m with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ t =>
      change 2*(t+2)≤2+(t+2)*(t+1)
      nlinarith

/-- Uniformly bounded common fibres control the cost of all incidences. -/
theorem degree_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (W : Finset β) (hit : α→β→Prop) (c : ℕ)
    (common : ∀p∈W.offDiag,(A.filter (fun x=>hit x p.1 ∧ hit x p.2)).card≤2*c) :
    (∑x∈A,(W.filter (hit x)).card)≤A.card+c*(W.card*(W.card-1)) := by
  classical
  let B (x : α) := W.filter (hit x)
  have row (x : α) : (B x).offDiag=W.offDiag.filter (fun p=>hit x p.1 ∧ hit x p.2) := by
    ext p
    simp only [B,mem_offDiag,mem_filter]
    tauto
  have off {γ : Type*} (S : Finset γ) : S.offDiag.card=S.card*(S.card-1) := by
    rw [Finset.offDiag_card,Nat.mul_sub,Nat.mul_one]
  have paircount : ∑x∈A,(B x).offDiag.card≤(2*c)*W.offDiag.card := by
    calc
      _ = ∑x∈A,∑p∈W.offDiag,if hit x p.1 ∧ hit x p.2 then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro x _
        rw [row]
        exact (Finset.sum_boole _ _).symm
      _ = ∑p∈W.offDiag,∑x∈A,if hit x p.1 ∧ hit x p.2 then (1:ℕ) else 0 := sum_comm
      _ = ∑p∈W.offDiag,(A.filter (fun x=>hit x p.1 ∧ hit x p.2)).card := by
        apply sum_congr rfl
        intro p _
        exact Finset.sum_boole _ _
      _ ≤ ∑_p∈W.offDiag,2*c := sum_le_sum common
      _ = _ := by simp [Nat.mul_comm]
  have double : 2*(∑x∈A,(B x).card) ≤ 2*A.card+(2*c)*W.offDiag.card := by
    calc
      _ = ∑x∈A,2*(B x).card := Finset.mul_sum ..
      _ ≤ ∑x∈A,(2+(B x).offDiag.card) := by
        apply sum_le_sum
        intro x _
        simpa only [off] using row_inequality (B x).card
      _ = 2*A.card+∑x∈A,(B x).offDiag.card := by rw [sum_add_distrib]; simp [Nat.mul_comm]
      _ ≤ _ := Nat.add_le_add_left paircount _
  rw [off W, Nat.mul_assoc 2 c (W.card*(W.card-1))] at double
  change (∑x∈A,(B x).card) ≤ _
  omega

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The two pins give at most two sites for each ordered pair of radii. -/
theorem double_pinned (A : Finset Plane) (P : Finset ℝ) {u v : Plane} (different : u≠v) :
    (A.filter (fun z=>dist z u∈P ∧ dist z v∈P)).card ≤ 2*(P.card*P.card) := by
  classical
  let S := A.filter (fun z=>dist z u∈P ∧ dist z v∈P)
  let f (z : Plane) := (dist z u,dist z v)
  have into : S.image f ⊆ P ×ˢ P := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr (mem_filter.mp hz).2
  have small (p : ℝ×ℝ) (_ : p∈S.image f) : (S.filter (fun z=>f z=p)).card≤2 := by
    by_contra! large
    obtain ⟨a,b,z,ha,hb,hz,ab,az,bz⟩ := two_lt_card_iff.mp large
    have metric (w : Plane) (hw : w∈S.filter (fun q=>f q=p)) :
        dist w u=p.1 ∧ dist w v=p.2 :=
      ⟨congrArg Prod.fst (mem_filter.mp hw).2,congrArg Prod.snd (mem_filter.mp hw).2⟩
    obtain ⟨au,av⟩ := metric a ha
    obtain ⟨bu,bv⟩ := metric b hb
    obtain ⟨zu,zv⟩ := metric z hz
    exact (EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      (V:=Plane) finrank_euclideanSpace_fin different ab au bu zu av bv zv).elim
      (Ne.symm az) (Ne.symm bz)
  have cover := (card_le_mul_card_image S 2 small).trans
    (Nat.mul_le_mul_left 2 (card_le_card into))
  simpa only [card_product] using cover

/-- Two lengths at an arbitrary finite set of centres cost at most n+4c(c−1)
point–centre incidences, including the cases with zero or one centre. -/
theorem two_radii (A W : Finset Plane) (d e : ℝ) :
    (∑x∈A,(W.filter (fun w=>dist x w∈({d,e}:Finset ℝ))).card)≤
      A.card+4*(W.card*(W.card-1)) := by
  classical
  apply degree_sum A W _ 4
  intro p hp
  have h := double_pinned A ({d,e}:Finset ℝ) (mem_offDiag.mp hp).2.2
  have c : ({d,e}:Finset ℝ).card≤2 := card_le_two
  have c2 := Nat.mul_le_mul c c
  exact h.trans (Nat.mul_le_mul_left 2 c2)

end Erdos132.RobustPencilIncidence
#print axioms Erdos132.RobustPencilIncidence.degree_sum
#print axioms Erdos132.RobustPencilIncidence.double_pinned
#print axioms Erdos132.RobustPencilIncidence.two_radii
