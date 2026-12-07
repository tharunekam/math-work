module
prelude
public import ParetoGreedyRestoration

@[expose] public section
namespace Erdos41.ParetoAllSites
open SuffixPareto ParetoExchange

private theorem retain (q t : List Nat) (x z : Nat) (h : z∈q++t) : z∈q++x::t := by
  rcases List.mem_append.mp h with front|back
  · exact List.mem_append.mpr (Or.inl front)
  · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ back))

private theorem lower (q t : List Nat) (x y : Nat) (yx : y≤x)
    (inc : (q++x::t).Pairwise (· > ·)) : Below (splice y (q++t)) (q++x::t) := by
  induction q with
  | nil => exact below t y x yx inc
  | cons z q ih =>
    obtain ⟨all,rest⟩ := List.pairwise_cons.mp inc
    have xz := all x (List.mem_append.mpr (Or.inr List.mem_cons_self))
    have zy : ¬z<y := by omega
    simp only [List.cons_append,splice,if_neg zy]
    exact ⟨Nat.le_refl _,ih rest⟩

/-- Removing an arbitrary unfixed coordinate of a minimal row makes that
coordinate the least legal fresh insertion above the fixed base. -/
theorem least (base q t : List Nat) (x y : Nat) (m : Minimal base (q++x::t))
    (above : ∀z∈base,z<y) (fresh : y∉(q++t)++base)
    (legal : PrefixTransplant.B3 (fun z => z∈y::((q++t)++base))) : x≤y := by
  by_cases xy : x≤y
  · exact xy
  · obtain ⟨inc,baseOrd,across⟩ := List.pairwise_append.mp m.1.1
    obtain ⟨frontOrd,backOrd,cut⟩ := List.pairwise_append.mp inc
    obtain ⟨down,tailOrd⟩ := List.pairwise_cons.mp backOrd
    have remaining : (q++t).Pairwise (· > ·) :=
      List.pairwise_append.mpr ⟨frontOrd,tailOrd,
        fun z hz a ha => cut z hz a (List.mem_cons_of_mem x ha)⟩
    have newOrd : (splice y (q++t)++base).Pairwise (· > ·) := by
      apply List.pairwise_append.mpr
      refine ⟨ordered _ remaining (fun h => fresh (List.mem_append.mpr (Or.inl h))),baseOrd,?_⟩
      intro z hz a ha
      rcases (mem_splice y z _).mp hz with rfl|old
      · exact above a ha
      · exact across z (retain q t x z old) a ha
    have sub (z : Nat) (hz : z∈splice y (q++t)++base) : z∈y::((q++t)++base) := by
      rcases List.mem_append.mp hz with top|old
      · rcases (mem_splice y z _).mp top with rfl|yes
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl yes))
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr old))
    have valid : Valid base (splice y (q++t)) :=
      ⟨newOrd,fun u v su sv => legal u v (fun z hz => sub z (su z hz)) (fun z hz => sub z (sv z hz))⟩
    have eq := m.2 _ valid (lower q t x y (by omega) inc)
    have here : x∈splice y (q++t) := by
      rw [eq]
      exact List.mem_append.mpr (Or.inr List.mem_cons_self)
    rcases (mem_splice y x _).mp here with same|old
    · omega
    · rcases List.mem_append.mp old with front|back
      · have impossible := cut x front x List.mem_cons_self
        omega
      · have impossible := down x back
        omega

/-- The ordinary global greedy insertion restores any one nonzero site
deleted from a globally Pareto-minimal normalized B₃ row. -/
theorem pick (q t : List Nat) (x : Nat) (m : Minimal [0] (q++x::t)) :
    x=FrontierGreedyGrowth.pick ((q++t)++[0]) := by
  let r := (q++t)++[0]
  have part (z : Nat) (h : z∈r) : z∈(q++x::t)++[0] := by
    rcases List.mem_append.mp h with top|zero
    · exact List.mem_append.mpr (Or.inl (retain q t x z top))
    · exact List.mem_append.mpr (Or.inr zero)
  have old : PrefixTransplant.B3 (fun z => z∈r) :=
    fun u v su sv => m.1.2 u v (fun z hz => part z (su z hz)) (fun z hz => part z (sv z hz))
  have zero : 0∈r := List.mem_append.mpr (Or.inr List.mem_cons_self)
  have spec := FrontierGreedyGrowth.pick_spec zero old
  have nz : FrontierGreedyGrowth.pick r≠0 := fun eq => spec.1.1 (eq.symm ▸ zero)
  have small := least [0] q t x (FrontierGreedyGrowth.pick r) m
      (by intro z hz; simp at hz; omega) spec.1.1 spec.1.2
  have here : x∈q++x::t := List.mem_append.mpr (Or.inr List.mem_cons_self)
  have fresh : x∉r := by
    intro hx
    obtain ⟨inc,_,across⟩ := List.pairwise_append.mp m.1.1
    obtain ⟨_,back,cut⟩ := List.pairwise_append.mp inc
    rcases List.mem_append.mp hx with front|base
    · rcases List.mem_append.mp front with qx|tx
      · have impossible := cut x qx x List.mem_cons_self
        omega
      · have impossible := (List.pairwise_cons.mp back).1 x tx
        omega
    · have impossible := across x here x base
      omega
  have restore (z : Nat) (hz : z∈x::r) : z∈(q++x::t)++[0] := by
    rcases List.mem_cons.mp hz with eq|old
    · exact List.mem_append.mpr (Or.inl (eq.symm ▸ here))
    · exact part z old
  have legal : PrefixTransplant.B3 (fun z => z∈x::r) :=
    fun u v su sv => m.1.2 u v (fun z hz => restore z (su z hz)) (fun z hz => restore z (sv z hz))
  exact Nat.le_antisymm small (spec.2.2 x fresh legal)

end Erdos41.ParetoAllSites
#print axioms Erdos41.ParetoAllSites.least
#print axioms Erdos41.ParetoAllSites.pick

