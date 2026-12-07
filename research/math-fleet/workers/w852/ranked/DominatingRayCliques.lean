import DominatingGraphCompletion

namespace OrdinalRay

open SimpleGraph Set

/-- A countably infinite clique with its vertices explicitly enumerated. -/
def HasInfiniteClique {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i < j → G.Adj (f i) (f j)

/-- The range of any tail of an edge-following sequence is connected. -/
theorem connected_tail_of_walk {V : Type} (G : SimpleGraph V) (f : ℕ → V)
    (edges : ∀ n, G.Adj (f n) (f (n+1))) (k : ℕ) :
    ConnectedCutsOn G (Set.range (fun n : ℕ => f (k+n))) := by
  classical
  intro B sub ne rest
  by_contra no
  have atTail (n : ℕ) : f (k+n) ∈ Set.range (fun i : ℕ => f (k+i)) := ⟨n,rfl⟩
  have adjacent (n : ℕ) : G.Adj (f (k+n)) (f (k+(n+1))) := edges (k+n)
  have step (n : ℕ) : f (k+n) ∈ B ↔ f (k+(n+1)) ∈ B := by
    constructor
    · intro inside
      by_contra outside
      exact no ⟨_,inside,_,⟨atTail (n+1),outside⟩,adjacent n⟩
    · intro inside
      by_contra outside
      exact no ⟨_,inside,_,⟨atTail n,outside⟩,(adjacent n).symm⟩
  have same (n : ℕ) : f (k+n) ∈ B ↔ f (k+0) ∈ B := by
    induction n with
    | zero => rfl
    | succ n ih => exact (step n).symm.trans ih
  obtain ⟨x,hx⟩ := ne
  obtain ⟨i,rfl⟩ := sub hx
  obtain ⟨y,⟨j,rfl⟩,outside⟩ := rest
  exact outside ((same j).mpr ((same i).mp hx))

/-- In a graph with a dominating vertex in every nonempty connected
region, every ray contains a subsequence that spans an infinite clique. -/
theorem ray_subsequence_infinite_clique {V : Type} (G : SimpleGraph V) (dom : DominatedRegionsOn G Set.univ)
    (f : ℕ → V) (inj : Function.Injective f) (edges : ∀ n, G.Adj (f n) (f (n+1))) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i j, i < j → G.Adj (f (g i)) (f (g j)) := by
  classical
  have root (k : ℕ) : ∃ i : ℕ, k ≤ i ∧ ∀ j : ℕ, k ≤ j → i < j → G.Adj (f i) (f j) := by
    let T := Set.range (fun n : ℕ => f (k+n))
    obtain ⟨x,⟨n,rfl⟩,all⟩ := dom T (Set.subset_univ _) ⟨f (k+0),0,rfl⟩
      (connected_tail_of_walk G f edges k)
    refine ⟨k+n,Nat.le_add_right _ _,?_⟩
    intro j large lt
    apply all
    · exact ⟨j-k,congrArg f (by omega)⟩
    · exact fun eq => lt.ne' (inj eq)
  choose a ahead joins using root
  let T : ℕ → ℕ := Nat.rec 0 (fun _ k => a k+1)
  have next (n : ℕ) : T (n+1) = a (T n) + 1 := rfl
  have inc : StrictMono T := strictMono_nat_of_lt_succ (fun n => (ahead (T n)).trans_lt (Nat.lt_succ_self _))
  let g (n : ℕ) := a (T n)
  have strict : StrictMono g := by
    intro i j lt
    have bound : T (i+1) ≤ T j := inc.monotone lt
    exact (Nat.lt_succ_self (g i)).trans_le (bound.trans (ahead (T j)))
  exact ⟨g,strict,fun i j lt => joins (T i) (g j) ((ahead _).trans (strict lt).le) (strict lt)⟩

theorem ray_iff_infinite_clique_of_dominated {V : Type} (G : SimpleGraph V)
    (dom : DominatedRegionsOn G Set.univ) : HasRay G ↔ HasInfiniteClique G := by
  constructor
  · rintro ⟨f,inj,edges⟩
    obtain ⟨g,strict,all⟩ := ray_subsequence_infinite_clique G dom f inj edges
    exact ⟨fun n => f (g n),inj.comp strict.injective,all⟩
  · rintro ⟨f,inj,all⟩
    exact ⟨f,inj,fun n => all n (n+1) (Nat.lt_succ_self n)⟩

end OrdinalRay

#print axioms OrdinalRay.connected_tail_of_walk
#print axioms OrdinalRay.ray_subsequence_infinite_clique
#print axioms OrdinalRay.ray_iff_infinite_clique_of_dominated
