import E19ProceduralOrder
import E19AffineGreedy
import E19PartialChild

namespace E19NoCutsChild
open E19CensusInduction E19LayerWitness E19CensusAdvance E19PrunedTail E19Unordered
open E19PaletteTransport E19ProceduralCensus

/-- The partial-family children ask for twelve colors even on geometries admitting
five large-line colors. Consequently every candidate continuation is generated. -/
def next (xs : Pool) : Pool :=
  dedup (xs.flatMap fun p => (candidates p).map (child E19ProceduralOrder.order p))

def bank : Nat → Pool
  | 0 => [[]]
  | n+1 => next (bank n)

theorem represented {k : Nat} (good : ∀ j < k, ∀ p ∈ bank j, regular p = true)
    (rows : Family) (legal : Legal rows) (distinct : rows.Nodup) (size : rows.length = k) :
    ∃ p ∈ bank k, Equivalent 12 rows p := by
  induction k generalizing rows with
  | zero =>
    cases rows with
    | nil => exact ⟨[],by simp [bank],equivalent_of_perm (List.Perm.refl _)⟩
    | cons m old => simp at size
  | succ k ih =>
    cases rows with
    | nil => simp at size
    | cons m old =>
      have before : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
      have nold := (List.nodup_cons.mp distinct).2
      have smaller : old.length = k := by simpa only [List.length_cons,Nat.succ.injEq] using size
      obtain ⟨p,hp,iso⟩ := ih (fun j hj => good j (Nat.lt_succ_of_lt hj)) old before nold smaller
      obtain ⟨x,hx,matched⟩ := visit iso nold legal (good k (Nat.lt_succ_self k) p hp)
      refine ⟨child E19ProceduralOrder.order p x,?_,E19Unordered.trans matched (child_equivalent _ _ _)⟩
      exact kept (List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨x,hx,rfl⟩⟩)

def verified (rank : Nat) : Bool :=
  ((List.range rank).all fun j => (bank j).all regular) &&
    (bank rank).all (E19AffineGreedy.accepts E19AffineGreedy.priorities)

theorem complete {k : Nat} (checked : verified k = true) : E19PartialChild.RankComplete k := by
  intro rows geo size
  obtain ⟨numeric,palettes⟩ := Bool.and_eq_true_iff.mp checked
  have good (j : Nat) (hj : j < k) (p : Family) (hp : p ∈ bank j) : regular p = true :=
    List.all_eq_true.mp (List.all_eq_true.mp numeric j (List.mem_range.mpr hj)) p hp
  obtain ⟨ordered,perm,legal⟩ := E19CensusOrder.arrange geo
  obtain ⟨p,hp,iso⟩ := represented good ordered legal (perm.nodup geo.distinct) (perm.length_eq.symm.trans size)
  obtain ⟨code,reorder,ok⟩ := E19AffineGreedy.sound (List.all_eq_true.mp palettes p hp)
  exact ⟨E19TwoPassGreedy.ordered p,code,E19Unordered.trans
    (E19Unordered.trans (equivalent_of_perm perm) iso) (equivalent_of_perm reorder),ok⟩

end E19NoCutsChild
#print axioms E19NoCutsChild.represented
#print axioms E19NoCutsChild.complete
