import GraphToughness
import FactorCut

/-! Verify the Tutte inequality for actual cuts of the original simple graph. -/
namespace Ramsey552.GraphFactorCut

open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The neighbors on the far side of a cut can be counted in either direction. -/
theorem cross_sum (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    (∑ v ∈ T, ((S.filter (fun w => G.Adj w v)).card : Int)) =
      ∑ w ∈ S, ((T.filter (fun v => G.Adj v w)).card : Int) := by
  classical
  calc
    _ = ∑ v ∈ T, ∑ w ∈ S, (if G.Adj w v then (1 : Int) else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      exact (Finset.sum_boole (fun w => G.Adj w v) S).symm
    _ = ∑ w ∈ S, ∑ v ∈ T, (if G.Adj w v then (1 : Int) else 0) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      simp only [G.adj_comm w, Finset.sum_boole]

/-- Delete S from each neighborhood of a vertex in T. The sum of the
remaining degrees is bounded below by d|T| minus the number of crossing edges. -/
theorem residual_lower (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V)
    (d : Nat) (lower : ∀ v, d ≤ G.degree v) :
    (d : Int)*T.card - (∑ w ∈ S, ((T.filter (fun v => G.Adj v w)).card : Int)) ≤
      ∑ v ∈ T, (((G.neighborFinset v) \ S).card : Int) := by
  classical
  rw [← cross_sum G S T]
  have per (v : V) : (d : Int) ≤ ((G.neighborFinset v \ S).card : Int) +
      ((S.filter (fun w => G.Adj w v)).card : Int) := by
    have sets : S.filter (fun w => G.Adj w v) = G.neighborFinset v ∩ S := by
      ext w
      simp only [mem_filter, mem_inter, G.mem_neighborFinset, G.adj_comm w v, and_comm]
    rw [sets, ← Nat.cast_add, Finset.card_sdiff_add_card_inter, G.card_neighborFinset_eq_degree]
    exact_mod_cast lower v
  have summ := Finset.sum_le_sum (s := T) (fun v _ => per v)
  rw [Finset.sum_add_distrib] at summ
  simpa [mul_comm, sub_le_iff_le_add] using summ

/-- For a deletion set of size at least two, every undercount of the actual
connected components satisfies the finite f-factor cut inequality. -/
theorem large_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (free : ¬ (cycleGraph 4).IsContained G) (S T : Finset V) (disj : Disjoint S T)
    (d c b : Nat) (lower : ∀ v, d ≤ G.degree v) (near : Fintype.card V ≤ (d+c)^2)
    (scale : 45*c+240 < d) (mix : (4*b+2)+(3*(2*b+1)+1)*(c+(4*b+2)) ≤ d)
    (large : 2 ≤ S.card+T.card) (f : V → Nat) (fl : ∀ v, 1 ≤ f v) (fu : ∀ v, f v ≤ b)
    (q : Nat) (odd : q ≤ Nat.card (G.induce (↑((S ∪ T)ᶜ : Finset V) : Set V)).ConnectedComponent) :
    (q : Int) ≤ (∑ v ∈ S, (f v : Int)) +
      (∑ v ∈ T, (((G.neighborFinset v) \ S).card : Int)) - ∑ v ∈ T, (f v : Int) := by
  classical
  have union_card : (S ∪ T).card = S.card+T.card := Finset.card_union_of_disjoint disj
  have size : S.card+T.card ≤ Fintype.card V := by
    rw [← union_card]
    exact Finset.card_le_univ _
  have hq : 2*q ≤ S.card + T.card := by
    by_cases h : 2 ≤ Nat.card (G.induce (↑((S ∪ T)ᶜ : Finset V) : Set V)).ConnectedComponent
    · have hc := GraphToughness.component_bound G free d lower (S ∪ T)
          (Erdos552.ExpansionThreshold.threshold scale near) h
      rw [union_card] at hc
      omega
    · omega
  let e : Int := ∑ w ∈ S, ((T.filter (fun v => G.Adj v w)).card : Int)
  let r : Int := ∑ v ∈ T, (((G.neighborFinset v) \ S).card : Int)
  have hs : (S.card : Int) ≤ ∑ v ∈ S, (f v : Int) := by
    simpa using Finset.sum_le_sum (s := S) (fun v _ => (show (1:Int) ≤ f v by exact_mod_cast fl v))
  have ht : (∑ v ∈ T, (f v : Int)) ≤ (b:Int)*T.card := by
    simpa [mul_comm] using Finset.sum_le_sum (s := T) (fun v _ => (show (f v:Int) ≤ b by exact_mod_cast fu v))
  have rn : 0 ≤ r := by dsimp [r]; positivity
  have rl : (d:Int)*T.card-e ≤ r := residual_lower G S T d lower
  have sq : e*e ≤ (S.card:Int)*(e+(T.card:Int)*((T.card:Int)-1)) :=
    GraphExpansion.finset_cut_square G free T S
  have existsP : ∃ p : Nat, S.card < (2*b+1)*T.card → S.card ≤ p*p ∧ p+(4*b+2) ≤ d := by
    by_cases cut : S.card < (2*b+1)*T.card
    · obtain ⟨p, hp, hd⟩ := Erdos552.DegreeThreshold.cutSquare size (Nat.le_of_lt cut) near mix
      exact ⟨p, fun _ => ⟨hp, hd⟩⟩
    · exact ⟨0, fun h => False.elim (cut h)⟩
  obtain ⟨p,hp⟩ := existsP
  have ar := Erdos552.FactorArithmetic.tutteCut S.card T.card e q d b p _ _ r
    (by positivity) (by positivity) (by exact_mod_cast hq) hs ht rn rl sq
  have out := ar (by
    intro h
    have hn : S.card < (2*b+1)*T.card := by exact_mod_cast h
    obtain ⟨a,z⟩ := hp hn
    exact ⟨by positivity, by exact_mod_cast a, by exact_mod_cast z⟩)
  change (q:Int) ≤ _ + r - _
  omega

end Ramsey552.GraphFactorCut

#print axioms Ramsey552.GraphFactorCut.cross_sum
#print axioms Ramsey552.GraphFactorCut.residual_lower
#print axioms Ramsey552.GraphFactorCut.large_cut
