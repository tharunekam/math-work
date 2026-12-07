module
prelude
public import W868Draft.CoverThresholdHost
import W868Draft.SixCover

@[expose] public section
namespace W868.CoverThreshold
universe u v

private def matching (a b : Fin 4) : Fin 3 :=
  let rows : List (List (Fin 3)) := [[0,0,1,2],[0,0,2,1],[1,2,0,0],[2,1,0,0]]
  (rows.getD a.val []).getD b.val 0

private theorem comm : ∀ a b, matching a b = matching b a := by decide
private theorem matched : ∀ i j k : Fin 4, i≠j → j≠k → k≠i →
    matching i j≠matching j k ∧ matching j k≠matching k i ∧ matching k i≠matching i j := by decide

/-- Six vertices meeting all host edges always suffice to fold every requested
triangle to a single triangle, even if the labels repeat host edges. -/
theorem fold_of_six {X : Type u} {V : Type v} {T : X → X → X → Prop}
    (H : Host V T) (cover : H.Cover 6) : Folds T := by
  obtain ⟨ix,unique,meet⟩ := cover
  obtain ⟨c,proper⟩ := SixCover.colour_of_indexed_cover H.adj ix H.symm H.irr H.noFour unique meet
  let f (i : X) := matching (c (H.endpoints i).1) (c (H.endpoints i).2)
  have value (i : X) (x y : V) (h : Joins (H.endpoints i) x y) : f i=matching (c x) (c y) := by
    rcases h with h | h
    · simp only [f,h]
    · simpa only [f,h] using comm (c y) (c x)
  have yes (i : X) (x y : V) (h : Joins (H.endpoints i) x y) : H.adj x y := by
    rcases h with h | h
    · simpa only [h] using H.present i
    · exact H.symm y x (by simpa only [h] using H.present i)
  refine ⟨f, ?_⟩
  intro a b e triple
  obtain ⟨x,y,z,hx,hy,hz⟩ := H.realizes a b e triple
  rw [value a x y hx,value b y z hy,value e z x hz]
  exact matched _ _ _ (proper _ _ (yes _ _ _ hx)) (proper _ _ (yes _ _ _ hy)) (proper _ _ (yes _ _ _ hz))

end W868.CoverThreshold

#print axioms W868.CoverThreshold.fold_of_six
