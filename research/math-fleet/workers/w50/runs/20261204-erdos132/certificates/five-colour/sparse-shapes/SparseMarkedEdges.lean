module
public import SparseMarkedAtlas
public section
namespace Erdos132.SparseMarkedAtlas

/-- The undirected graph of a list of unordered pairs in increasing orientation. -/
@[expose] def ofEdges {n : Nat} (E : List (Fin n × Fin n)) : Graph n :=
  fun i j => decide ((i,j)∈E ∨ (j,i)∈E)

theorem ofEdges_cons {n : Nat} (a b : Fin n) (E : List (Fin n × Fin n)) :
    ofEdges ((a,b)::E) = add (ofEdges E) a b := by
  funext i j
  by_cases h : samePair i j a b
  · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [ofEdges,add,samePair]
  · have first : (i,j)≠(a,b) := by
      intro eq; exact h (Or.inl ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩)
    have second : (j,i)≠(a,b) := by
      intro eq; exact h (Or.inr ⟨congrArg Prod.snd eq,congrArg Prod.fst eq⟩)
    simp [ofEdges,add,h,first,second]

theorem history_ofEdges {n : Nat} (E : List (Fin n × Fin n)) (nd : E.Nodup)
    (up : ∀ e∈E, e.1<e.2) : History E.length (ofEdges E) := by
  induction E with
  | nil =>
    have h : ofEdges ([] : List (Fin n × Fin n)) = fun _ _ => false := by
      funext i j; simp [ofEdges]
    rw [h]
    exact History.empty
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    have ab : a<b := up (a,b) (by simp)
    have clean : (a,b)∉es ∧ es.Nodup := List.nodup_cons.mp nd
    have up' : ∀ e∈es, e.1<e.2 := fun e h => up e (List.mem_cons_of_mem _ h)
    have back : (b,a)∉es := by
      intro h; have ba := up' (b,a) h
      exact (show ¬b<a from by omega) ba
    have free : ofEdges es a b=false := by simp [ofEdges,clean.1,back]
    have sep : a≠b := by omega
    rw [ofEdges_cons]
    exact History.step (ih clean.2 up') a b sep free

theorem covers_edge_list {n max : Nat} {level : Nat → List Nat} (init : 0∈level 0)
    (allSteps : Closed (n:=n) max level) (E : List (Fin n×Fin n)) (noDup : E.Nodup)
    (ordered : ∀ e∈E, e.1<e.2) (bound : E.length≤max) :
    ∃ w∈level E.length, Relabel (ofEdges E) (unpack w) :=
  cover init allSteps (history_ofEdges E noDup ordered) bound

end Erdos132.SparseMarkedAtlas
#print axioms Erdos132.SparseMarkedAtlas.covers_edge_list
