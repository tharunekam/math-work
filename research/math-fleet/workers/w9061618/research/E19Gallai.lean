import GallaiCritical

/-! Specialize Gallai's critical-graph decomposition to the ordinary function
colorings that occur in the Erdős 19 finite-line problem. The general theorem
is due to Gallai; the Lean implementation is due to Lluís Eriksson (MIT). -/
namespace E19Gallai
open SimpleGraph TihanyBookColoring TihanyJoinSplit GallaiCritical

theorem six_critical_join {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (bound : Fintype.card V ≤ 10)
    (hard : ¬ ∃ c : V → Fin 5, ∀ x y, G.Adj x y → c x ≠ c y)
    (delete : ∀ v : V, ∃ c : {x : V // x ≠ v} → Fin 5,
      ∀ x y, G.Adj x.val y.val → c x ≠ c y) :
    ∃ A : Finset V, A.Nonempty ∧ (Finset.univ \ A).Nonempty ∧ IsJoinCut G A := by
  classical
  apply gallai_join_of_critical_le (k := 6) (by decide) _ bound
  constructor
  · rintro ⟨c⟩
    exact hard ⟨fun x => c x,fun _ _ h => c.valid h⟩
  · intro v
    obtain ⟨c,proper⟩ := delete v
    let omit (x : ↥((Finset.univ.erase v : Finset V) : Set V)) : {x : V // x ≠ v} :=
      ⟨x.val,(Finset.mem_erase.mp x.property).1⟩
    exact ⟨mkColoring (fun x => c (omit x)) (fun x y h => proper (omit x) (omit y) h)⟩

end E19Gallai
#print axioms E19Gallai.six_critical_join
