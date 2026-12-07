import Mathlib

namespace Erdos132.CirclePortfolio

open Finset
open scoped BigOperators

/-- An affine cosine law determines its two positive radii up to exchange. -/
theorem radii_of_parameters (r s u v : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hu : 0 < u) (hv : 0 < v) (ha : r^2+s^2=u^2+v^2) (hb : r*s=u*v) :
    (r=u ∧ s=v) ∨ (r=v ∧ s=u) := by
  have hp : ((r+s)-(u+v))*((r+s)+(u+v))=0 := by nlinarith
  have he : r+s=u+v := by
    rcases mul_eq_zero.mp hp with h | h <;> linarith
  have hm : r*(r+s)=r*(u+v) := congrArg (fun z : ℝ => r*z) he
  have hzero : (r-u)*(r-v)=0 := by nlinarith
  rcases mul_eq_zero.mp hzero with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- The loss when adjoining one palette is controlled by its intersections
with the previously admitted palettes. -/
theorem overlap_with_union {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (S : ι → Finset α) (B : Finset α) (bound : ℕ)
    (hp : ∀ i ∈ I, (B ∩ S i).card ≤ bound) :
    (B ∩ I.biUnion S).card ≤ I.card * bound := by
  classical
  have hsub : B ∩ I.biUnion S ⊆ I.biUnion (fun i => B ∩ S i) := by
    intro x hx
    obtain ⟨hB, hU⟩ := Finset.mem_inter.mp hx
    obtain ⟨i,hi,hS⟩ := Finset.mem_biUnion.mp hU
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_inter.mpr ⟨hB,hS⟩⟩
  calc
    (B ∩ I.biUnion S).card ≤ (I.biUnion (fun i => B ∩ S i)).card := card_le_card hsub
    _ ≤ ∑ i ∈ I, (B ∩ S i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, bound := Finset.sum_le_sum hp
    _ = I.card * bound := by simp

/-- A coarse Bonferroni bound sufficient for both the pin and six-anchor arguments. -/
theorem palette_mass {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (S : ι → Finset α) (bound : ℕ)
    (hp : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (S i ∩ S j).card ≤ bound) :
    ∑ i ∈ I, (S i).card ≤ (I.biUnion S).card + I.card^2 * bound := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have old : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (S i ∩ S j).card ≤ bound :=
      fun i hi j hj ne => hp i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) ne
    have cross : ∀ j ∈ I, (S a ∩ S j).card ≤ bound := by
      intro j hj
      exact hp a (mem_insert_self a I) j (mem_insert_of_mem hj) (fun e => ha (e.symm ▸ hj))
    have hcross := overlap_with_union I S (S a) bound cross
    have hcard := Finset.card_union_add_card_inter (S a) (I.biUnion S)
    have hrest := ih old
    rw [Finset.sum_insert ha, Finset.biUnion_insert, Finset.card_insert_of_notMem ha]
    have hpad : I.card^2*bound + I.card*bound ≤ (I.card+1)^2*bound := by
      calc
        I.card^2*bound + I.card*bound ≤ I.card^2*bound + I.card*bound + (I.card+1)*bound :=
          Nat.le_add_right _ _
        _ = (I.card+1)^2*bound := by ring
    omega

/-- Six radii provide disjoint anchor-target types. These constants leave a
positive gap from the global distance budget of three halves of n. -/
theorem six_anchor_contradiction (n targets total loss D : ℕ) (hn : 9 ≤ n)
    (hkeep : 13*n ≤ 20*targets+20)
    (hpin : 3*targets ≤ total)
    (hunion : total ≤ D+loss)
    (herror : 10*loss ≤ n) (hDist : 2*D ≤ 3*n) : False := by omega

/-- Beyond three positive radii the population bound exceeds the rare-distance budget. -/
theorem four_radii_excluded (n positive rare error : ℕ)
    (hcenter : n ≤ positive+1) (hrare : rare ≤ n)
    (hcount : 5*positive ≤ 4*rare+error) (hlarge : error+5 < n) : False := by omega

/-- In the three-radius case the largest and smallest populations are close. -/
theorem three_radii_balance (a b c n center rare error : ℕ)
    (htotal : n=a+b+c+center) (hcenter : center ≤ 1) (hr : rare ≤ n)
    (hcount : 3*a+2*b+c ≤ 2*rare+error) : a ≤ c+error+2 := by omega

#print axioms radii_of_parameters
#print axioms overlap_with_union
#print axioms palette_mass
#print axioms six_anchor_contradiction
#print axioms four_radii_excluded
#print axioms three_radii_balance

end Erdos132.CirclePortfolio
