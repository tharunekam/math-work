module

public import ExteriorCoreNorm

public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

private theorem sum_filtered {A : Type} (l : List A) (flag : A → Bool) (weight : A → Nat) :
    onList (fun x => (flag x).toNat*weight x) l = onList weight (l.filter flag) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : flag a <;> simp [onList,h,ih]

private theorem count_filtered {A : Type} (l : List A) (flag : A → Bool) :
    onList (fun x => (flag x).toNat) l = (l.filter flag).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : flag a <;> simp [onList,h,ih,Nat.add_comm]

private theorem two_list {A : Type} (l : List A) (len : l.length=2) : ∃ x y, l=[x,y] := by
  cases l with
  | nil => simp at len
  | cons x l =>
    cases l with
    | nil => simp at len
    | cons y l =>
      have empty : l=[] := List.length_eq_zero_iff.mp (by simpa using len)
      exact ⟨x,y,by rw [empty]⟩

/-- The unordered pair of exterior neighbors has distinct endpoints and a
fixed endpoint-degree sum for every core vertex of the actual host. -/
theorem core_gives_pair (F : Family p s q) (u : Fin (4*p)) :
    ∃ x y : Fin s, x ≠ y ∧ (∀ w, F.adjacent (.inl u) (.inr w) = true ↔ w=x ∨ w=y) ∧
      coreNeighbors F x+coreNeighbors F y = 4*p-(q*q+q+1) := by
  let ns := (List.finRange s).filter (fun w => F.adjacent (.inl u) (.inr w))
  have len : ns.length=2 := (count_filtered (List.finRange s) (fun w => F.adjacent (.inl u) (.inr w))).symm.trans (F.exteriorDegree u)
  obtain ⟨x,y,e⟩ := two_list ns len
  have nodup : ns.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  rw [e] at nodup
  have xy : x ≠ y := by simpa using nodup
  have spec (w : Fin s) : F.adjacent (.inl u) (.inr w)=true ↔ w=x ∨ w=y := by
    have mem : w ∈ ns ↔ F.adjacent (.inl u) (.inr w)=true := by simp [ns]
    rw [e] at mem
    simpa using mem.symm
  have sum := sum_filtered (List.finRange s) (fun w => F.adjacent (.inl u) (.inr w)) (coreNeighbors F)
  change finiteSum (fun w => crossAdj F u w * coreNeighbors F w) = onList (coreNeighbors F) ns at sum
  rw [e,incidence_times_degree] at sum
  exact ⟨x,y,xy,spec,by simpa [onList] using sum.symm⟩

/-- The auxiliary simple graph on exterior vertices joins the endpoints
of each core vertex's exterior pair. -/
def PairAdjacent (F : Family p s q) (x y : Fin s) : Prop :=
  x ≠ y ∧ ∃ u : Fin (4*p), F.adjacent (.inl u) (.inr x)=true ∧ F.adjacent (.inl u) (.inr y)=true

/-- A given unordered exterior pair is contributed by at most one core
vertex of the host. -/
theorem pair_unique_core (F : Family p s q) (x y : Fin s) (neq : x ≠ y) (a b : Fin (4*p))
    (ax : F.adjacent (.inl a) (.inr x)=true) (ay : F.adjacent (.inl a) (.inr y)=true)
    (bx : F.adjacent (.inl b) (.inr x)=true) (by' : F.adjacent (.inl b) (.inr y)=true) : a=b := by
  have diff : (Sum.inr x : Vertex p s) ≠ .inr y := fun h => neq (Sum.inr.inj h)
  apply Sum.inl.inj (α:=Fin (4*p)) (β:=Fin s)
  exact F.squareFree (.inr x) (.inr y) (.inl a) (.inl b) diff
    ((F.symmetric _ _).trans ax) ((F.symmetric _ _).trans ay)
    ((F.symmetric _ _).trans bx) ((F.symmetric _ _).trans by')

theorem pair_weight (F : Family p s q) {x y : Fin s} (adj : PairAdjacent F x y) :
    coreNeighbors F x+coreNeighbors F y = 4*p-(q*q+q+1) := by
  obtain ⟨ne,u,ux,uy⟩ := adj
  obtain ⟨a,b,ab,spec,weight⟩ := core_gives_pair F u
  rcases (spec x).mp ux with e | e <;> rcases (spec y).mp uy with e' | e' <;> grind only

end Erdos552.ExteriorGraph

#print axioms Erdos552.ExteriorGraph.core_gives_pair
#print axioms Erdos552.ExteriorGraph.pair_unique_core
#print axioms Erdos552.ExteriorGraph.pair_weight
