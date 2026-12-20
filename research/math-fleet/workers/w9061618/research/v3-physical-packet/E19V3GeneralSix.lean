import E19V3FixedBanks
import E19PartialChild

namespace E19V3GeneralSix
open E19ProceduralCensus E19CensusInduction E19CensusAdvance E19LayerWitness
open E19Unordered E19PaletteTransport E19PrunedTail E19V3HintData E19V3FixedBanks

abbrev bank := build allCandidates generalWords

def regularity : Bool := (List.range 6).all (fun j => (bank j).all regular)

theorem represented {k : Nat} (good : ∀ j < k, ∀ p ∈ bank j, regular p = true)
    (rows : Family) (legal : Legal rows) (distinct : rows.Nodup) (size : rows.length = k) :
    ∃ p ∈ bank k, Equivalent 12 rows p := by
  induction k generalizing rows with
  | zero =>
    cases rows with
    | nil => exact ⟨[],by simp [bank,build],equivalent_of_perm (List.Perm.refl _)⟩
    | cons m old => simp at size
  | succ k ih =>
    cases rows with
    | nil => simp at size
    | cons m old =>
      have before : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
      have oldND := (List.nodup_cons.mp distinct).2
      have smaller : old.length = k := by simpa only [List.length_cons,Nat.succ.injEq] using size
      obtain ⟨p,member,iso⟩ := ih (fun j hj => good j (Nat.lt_succ_of_lt hj)) old before oldND smaller
      obtain ⟨x,hx,matched⟩ := visit iso oldND legal (good k (Nat.lt_succ_self k) p member)
      have keep : x ∈ allCandidates p := List.mem_eraseDups.mpr
        ((List.mergeSort_perm (candidates p) (fun a b => decide (a ≤ b))).mem_iff.mpr hx)
      obtain ⟨q,hq,rel⟩ := E19RefinedRowHints.covers allCandidates (generalWords k) member keep
      exact ⟨q,hq,E19Unordered.trans matched rel⟩

theorem rankComplete (packed : regularity = true) (colors : Painted generalSix) :
    E19PartialChild.RankComplete 6 := by
  intro rows geometry count
  have good (j : Nat) (hj : j < 6) (p : Family) (hp : p ∈ bank j) :
      E19CensusAdvance.regular p = true :=
    List.all_eq_true.mp (List.all_eq_true.mp packed j (List.mem_range.mpr hj)) p hp
  obtain ⟨ordered,perm,legal⟩ := E19CensusOrder.arrange geometry
  obtain ⟨p,hp,equiv⟩ := represented good ordered legal (perm.nodup geometry.distinct)
    (perm.length_eq.symm.trans count)
  obtain ⟨q,code,related,passed⟩ := colors p hp
  exact ⟨q,code,E19Unordered.trans (E19Unordered.trans (equivalent_of_perm perm) equiv) related,passed⟩

end E19V3GeneralSix
#print axioms E19V3GeneralSix.represented
#print axioms E19V3GeneralSix.rankComplete
