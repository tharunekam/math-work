import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.RootGridHalf
open Finset

private def shift {p : ℕ} (k : ℕ) (hk : k < p) (j : Fin p) : Fin p :=
  ⟨if j.val + k < p then j.val + k else j.val + k - p, by
    split <;> omega⟩

private theorem shift_injective {p k : ℕ} (hk : k < p) :
    Function.Injective (shift k hk) := by
  intro i j eq
  have h := congrArg Fin.val eq
  change (if i.val+k<p then i.val+k else i.val+k-p) =
    (if j.val+k<p then j.val+k else j.val+k-p) at h
  apply Fin.ext
  split at h <;> split at h <;> omega

/-- The strict middle third of an integer circle grid.  The point indexed
by j has lifted coordinate a+j*L on the circle of period p*L. -/
def middle (p L a : ℕ) : Finset (Fin p) :=
  univ.filter fun j => p*L < 3*(a+j.val*L) ∧ 3*(a+j.val*L) < 2*(p*L)

private theorem shift_leaves {p k L a : ℕ} (hk : k<p)
    (first : p≤3*k) (second : p≤3*(p-k)) (j : Fin p)
    (mem : j ∈ middle p L a) : shift k hk j ∉ middle p L a := by
  intro after
  obtain ⟨lo,hi⟩ := (mem_filter.mp mem).2
  obtain ⟨lo',hi'⟩ := (mem_filter.mp after).2
  have aa := Nat.mul_le_mul_right L first
  have bb := Nat.mul_le_mul_right L second
  by_cases unwrap : j.val+k < p
  · have pos : (shift k hk j).val=j.val+k := by simp [shift, unwrap]
    rw [pos] at hi'
    nlinarith only [lo,hi',aa]
  · have pos : (shift k hk j).val + (p-k)=j.val := by
      simp only [shift, if_neg unwrap]
      omega
    have diff := congrArg (fun z : ℕ => z*L) pos
    nlinarith only [lo',hi,bb,diff]

/-- At most half the slots of any p-point grid (p≥2) lie in the open
middle third.  The shift by floor(p/2) has disjoint image. -/
theorem doubled_card (p L a : ℕ) (two : 2 ≤ p) :
    2*(middle p L a).card ≤ p := by
  classical
  let k := p/2
  have hk : k<p := by dsimp [k]; omega
  let e : Fin p ↪ Fin p := ⟨shift k hk, shift_injective hk⟩
  let T := middle p L a
  have d : Disjoint T (T.map e) := by
    refine Finset.disjoint_left.mpr ?_
    intro q hq hm
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hm
    exact shift_leaves hk (by dsimp [k]; omega) (by dsimp [k]; omega) j hj hq
  have bound := Finset.card_le_univ (T ∪ T.map e)
  rw [Finset.card_union_of_disjoint d, Finset.card_map, Fintype.card_fin] at bound
  change 2*T.card ≤ p
  omega

/-- An odd grid can lose one primitive slot and the same halving bound
still holds, with no divisibility requirement on the outer modulus. -/
theorem odd_fiber (p L a : ℕ) (odd : p%2=1) (two : 2≤p) :
    2*(middle p L a).card ≤ p-1 := by
  have h := doubled_card p L a two
  omega

/-- The four Galois turn arguments, written with a common denominator,
always have at most one outside the strict central third. -/
theorem two_outer_impossible (n a b c d : ℕ)
    (sum : a+b+c+d=2*n)
    (side : (3*a<2*n ∧ 3*b<2*n ∧ 3*c<2*n ∧ 3*d<2*n) ∨
            (n<3*a ∧ n<3*b ∧ n<3*c ∧ n<3*d))
    (oa : 3*a≤n ∨ 2*n≤3*a) (ob : 3*b≤n ∨ 2*n≤3*b) : False := by
  rcases side with h|h <;> omega

end Erdos132.RootGridHalf
#print axioms Erdos132.RootGridHalf.doubled_card
#print axioms Erdos132.RootGridHalf.odd_fiber
#print axioms Erdos132.RootGridHalf.two_outer_impossible
