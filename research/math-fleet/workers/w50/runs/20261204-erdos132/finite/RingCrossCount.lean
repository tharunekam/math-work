import RingPhase
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos132.RingCrossCount
open Finset Erdos132.RingPhase
open scoped Classical

abbrev Pair (n m : ℕ) := rootsOfUnity n ℂ × rootsOfUnity m ℂ

def angle {n m : ℕ} (p : Pair n m) : ℂˣ := (p.1 : ℂˣ)/(p.2 : ℂˣ)
def direction {n m : ℕ} (t : ℂ) (p : Pair n m) : ℂ := t*(angle p : ℂ)
def reflect (z : ℂ) : ℂ := ⟨z.re,-z.im⟩

theorem unit_direction {n m : ℕ} [NeZero n] [NeZero m] {t : ℂ} (ht : ‖t‖=1) (p : Pair n m) :
    (direction t p).re^2+(direction t p).im^2=1 := by
  have a := Complex.norm_eq_one_of_mem_rootsOfUnity p.1.property
  have b := Complex.norm_eq_one_of_mem_rootsOfUnity p.2.property
  have h : ‖direction t p‖=1 := by
    change ‖t*(((p.1.val : ℂˣ) : ℂ)/((p.2.val : ℂˣ) : ℂ))‖=1
    simp [norm_div,norm_mul,ht,a,b]
  have q := Complex.normSq_eq_norm_sq (direction t p)
  rw [h,Complex.normSq_apply] at q
  nlinarith only [q]

theorem one_direction {n m : ℕ} [NeZero n] [NeZero m] (S : Finset (Pair n m))
    {t : ℂ} (ht : t≠0) (z : ℂ) : (S.filter (fun p => direction t p=z)).card ≤ n.gcd m := by
  classical
  let D := S.filter (fun p => direction t p=z)
  by_cases ne : D.Nonempty
  · obtain ⟨base,hb⟩ := ne
    have hbz : direction t base=z := (mem_filter.mp hb).2
    let F := Fiber (rootsOfUnity n ℂ) (rootsOfUnity m ℂ) (angle base)
    let put : ↥D → F := fun p => ⟨p.val,by
      have eq : direction t p.val=direction t base := (mem_filter.mp p.property).2.trans hbz.symm
      have q : angle p.val=angle base := Units.ext (mul_left_cancel₀ ht eq)
      simpa [angle] using congrArg (fun v : ℂˣ => v*(p.val.2 : ℂˣ)) q⟩
    have inj : Function.Injective put := by
      intro p q h
      exact Subtype.ext (congrArg Subtype.val h)
    letI : Finite F := by dsimp [F,Fiber]; infer_instance
    have small := Nat.card_le_card_of_injective put inj
    have bound : Nat.card F ≤ n.gcd m := phase_bound (angle base)
    change D.card ≤ n.gcd m
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using small.trans bound
  · have empty : D=∅ := not_nonempty_iff_eq_empty.mp ne
    change D.card ≤ n.gcd m
    simp [empty]

/-- In a pair of full concentric polygons, every cross-ring chord length has at
most twice the greatest common divisor of their orders as its multiplicity.
The same bound holds for any subcollection of pairs. -/
theorem two_directions {n m : ℕ} [NeZero n] [NeZero m] (S : Finset (Pair n m))
    {t : ℂ} (ht : ‖t‖=1) {r d : ℝ} (rpos : r≠0)
    (same : ∀ p ∈ S, chordSq r (direction t p)=d) : S.card ≤ 2*(n.gcd m) := by
  classical
  by_cases ne : S.Nonempty
  · obtain ⟨base,hb⟩ := ne
    let D := S.image (direction t)
    let z := direction t base
    have sub : D ⊆ {z,reflect z} := by
      intro v hv
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      rcases equal_chords rpos (unit_direction ht p) (unit_direction ht base)
          ((same p hp).trans (same base hb).symm) with eq|⟨realpart,imagpart⟩
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Complex.ext realpart imagpart)))
    have atMost : D.card ≤ 2 := (card_le_card sub).trans Finset.card_le_two
    have tn : t≠0 := by intro e; simp [e] at ht
    calc
      S.card = ∑ v ∈ D, (S.filter (fun p => direction t p=v)).card :=
        Finset.card_eq_sum_card_image (direction t) S
      _ ≤ ∑ _v ∈ D, n.gcd m := sum_le_sum (fun v _ => one_direction S tn v)
      _ = D.card*(n.gcd m) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ atMost
  · have e := not_nonempty_iff_eq_empty.mp ne
    simp [e]

end Erdos132.RingCrossCount
#print axioms Erdos132.RingCrossCount.unit_direction
#print axioms Erdos132.RingCrossCount.one_direction
#print axioms Erdos132.RingCrossCount.two_directions
