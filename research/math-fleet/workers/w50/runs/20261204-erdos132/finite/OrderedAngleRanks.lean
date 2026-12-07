import ConsecutiveGridPacking
import PrincipalGapMultiplicity

namespace Erdos132.OrderedAngleRanks

open Finset
open scoped Classical

noncomputable def rank (S : Finset ℝ) (u : ℝ) : ℕ := (S.filter (·<u)).card

theorem rank_lt {S : Finset ℝ} {x y : ℝ} (mem : x∈S) (lt : x<y) :
    rank S x<rank S y := by
  classical
  have sub : S.filter (·<x) ⊆ S.filter (·<y) := by
    intro t h
    obtain ⟨ht,tx⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ht,tx.trans lt⟩
  apply card_lt_card (lt_of_le_of_ne sub ?_)
  intro eq
  have hx : x∈S.filter (·<y) := mem_filter.mpr ⟨mem,lt⟩
  rw [←eq] at hx
  exact (lt_irrefl x) (mem_filter.mp hx).2

theorem rank_lt_card {S : Finset ℝ} {x : ℝ} (mem : x∈S) : rank S x<S.card := by
  classical
  apply card_lt_card (lt_of_le_of_ne (filter_subset _ _) ?_)
  intro eq
  have hx : x∈S.filter (·<x) := by rw [eq]; exact mem
  exact (lt_irrefl x) (mem_filter.mp hx).2

theorem rank_inj {S : Finset ℝ} : Set.InjOn (rank S) (S : Set ℝ) := by
  intro x hx y hy same
  rcases lt_trichotomy x y with less|sameXY|greater
  · exact ((rank_lt hx less).ne same).elim
  · exact sameXY
  · exact ((rank_lt hy greater).ne same.symm).elim

/-- Positive rank increments telescope on a consecutive chain in a finite grid. -/
theorem sum_increments (S : Finset ℝ) (u : ℕ → ℝ) (g : ℕ)
    (inside : ∀ i, i≤g → u i∈S) (inc : ∀ i, i<g → u i<u (i+1)) :
    (∑ i ∈ range g, (rank S (u (i+1)) - rank S (u i))) ≤ S.card := by
  classical
  have tel (k : ℕ) (bound : k≤g) :
      (∑ i ∈ range k, (rank S (u (i+1)) - rank S (u i))) + rank S (u 0) = rank S (u k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have old := ih (by omega)
      have up := rank_lt (inside k (by omega)) (inc k (by omega))
      omega
  have eq := tel g le_rfl
  have cap := rank_lt_card (inside g le_rfl)
  omega

noncomputable def pairCode (X Y : Finset ℝ) (start finish : ℝ×ℝ) : (ℕ×ℕ)×(ℕ×ℕ) :=
  ((rank X start.1,rank Y start.2),
   (rank X finish.1 - rank X start.1 - 1,rank Y finish.2 - rank Y start.2 - 1))

/-- A starting rank and a positive increment uniquely specify both
endpoints along each sorted axis. -/
theorem code_injective (X Y : Finset ℝ) {a b c d : ℝ×ℝ}
    (am : a∈X ×ˢ Y) (bm : b∈X ×ˢ Y) (cm : c∈X ×ˢ Y) (dm : d∈X ×ˢ Y)
    (ab : a.1<b.1 ∧ a.2<b.2) (cd : c.1<d.1 ∧ c.2<d.2)
    (eq : pairCode X Y a b=pairCode X Y c d) : a=c ∧ b=d := by
  have ax : rank X a.1=rank X c.1 := congrArg (fun q => q.1.1) eq
  have ay : rank Y a.2=rank Y c.2 := congrArg (fun q => q.1.2) eq
  have diffx : rank X b.1-rank X a.1-1=rank X d.1-rank X c.1-1 :=
    congrArg (fun q => q.2.1) eq
  have diffy : rank Y b.2-rank Y a.2-1=rank Y d.2-rank Y c.2-1 :=
    congrArg (fun q => q.2.2) eq
  have a1 := (mem_product.mp am).1
  have a2 := (mem_product.mp am).2
  have c1 := (mem_product.mp cm).1
  have c2 := (mem_product.mp cm).2
  have axlt := rank_lt a1 ab.1
  have aylt := rank_lt a2 ab.2
  have cxlt := rank_lt c1 cd.1
  have cylt := rank_lt c2 cd.2
  refine ⟨Prod.ext (rank_inj a1 c1 ax) (rank_inj a2 c2 ay),Prod.ext ?_ ?_⟩
  · exact rank_inj (mem_product.mp bm).1 (mem_product.mp dm).1 (by omega)
  · exact rank_inj (mem_product.mp bm).2 (mem_product.mp dm).2 (by omega)

end Erdos132.OrderedAngleRanks
#print axioms Erdos132.OrderedAngleRanks.rank_inj
#print axioms Erdos132.OrderedAngleRanks.sum_increments
#print axioms Erdos132.OrderedAngleRanks.code_injective
