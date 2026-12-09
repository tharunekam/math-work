import E19ProceduralPaint
import E19SixPriorities
import E19GreedyPaletteBridge
import E19NineParent
import E19RegisteredFresh

namespace E19ProceduralH3
open E19ProceduralCensus E19ProceduralPaint E19CensusAdvance E19CensusInduction
open E19CensusOrder E19PaletteTransport E19SurvivorSafety E19RegisteredFresh

def lowerOK (rows : Family) : Bool :=
  E19PaletteDecision.accepts [] rows .smaller ||
  (((assignment rows 5).any fun code => E19PaletteDecision.fiveOK rows code) ||
    E19TwoPassGreedy.accepts rows)

theorem classified_model {rows : Family} (ok : lowerOK rows = true) :
    E19PaletteDecision.Covered rows := by
  simp only [lowerOK,Bool.or_eq_true] at ok
  rcases ok with small | painted | fresh
  · exact E19PaletteDecision.certified (bank := []) (v := .smaller) rfl small
  · cases eq : assignment rows 5 with
    | none => simp [eq] at painted
    | some code =>
      exact Or.inr (Or.inl (E19PaletteDecision.five_sound (by simpa [eq] using painted)))
  · exact E19GreedyPaletteBridge.covered fresh

def multiplier (i : Nat) : Nat :=
  match i % 4 with
  | 0 => 1
  | 1 => 7
  | 2 => 5
  | _ => 11

def twelveOK (rows : Family) : Bool :=
  (List.range 48).any fun i => E19SixPriorities.accepts rows (multiplier i) (i/4)

theorem twelve_model {rows : Family} (ok : twelveOK rows = true) :
    ∃ target code, E19Unordered.Equivalent 12 rows target ∧ E19Packed.good 12 (target,code) = true := by
  obtain ⟨i,_,success⟩ := List.any_eq_true.mp ok
  obtain ⟨code,perm,good,_⟩ := E19SixPriorities.sound success
  exact ⟨_,code,equivalent_of_perm perm,good⟩

/-- Only per-parent regularity and local palette predicates are finite goals.
All representative transition and orbit-coverage implications are general theorems. -/
def verified : Bool :=
  ((List.range 9).all fun r => (bank r).all regular) &&
    ((([6,7,8,9] : List Nat).all fun r => (bank r).all lowerOK) &&
      (bank 9).all fun p => E19ProceduralCensus.cut hint p || twelveOK p)

private theorem numeric {r : Nat} (ok : verified = true) (depth : r ≤ 9)
    (rows : Family) (legal : Legal rows) (nd : rows.Nodup) (size : rows.length = r) :
    E19ProceduralCensus.Alternative (bank r) rows := by
  apply E19ProceduralCensus.original (rows := rows) (k := r) _ legal nd size
  intro j lt p mem
  have h := (Bool.and_eq_true_iff.mp ok).1
  exact List.all_eq_true.mp (List.all_eq_true.mp h j (List.mem_range.mpr (by omega))) p mem

private theorem lower {r : Nat} (ok : verified = true) (mem : r ∈ [6,7,8,9])
    (depth : r ≤ 9) {rows : Family} (legal : Legal rows) (nd : rows.Nodup) (size : rows.length = r) :
    Classified rows := by
  rcases numeric ok depth rows legal nd size with safe | ⟨p,hp,iso⟩
  · exact Or.inr (Or.inl (safe [] legal))
  · have chunk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1
    exact E19PaletteTransport.classify iso
      (classified_model (List.all_eq_true.mp (List.all_eq_true.mp chunk r mem) p hp))

private theorem nodup_tail {future old : Family} (distinct : (future ++ old).Nodup) : old.Nodup := by
  induction future with
  | nil => exact distinct
  | cons h tail ih => exact ih (List.nodup_cons.mp distinct).2

private theorem upper (ok : verified = true) {rows : Family} (geo : Geometry rows)
    (rank : rows.length = 10 ∨ rows.length = 11) : Restorable rows := by
  obtain ⟨future,old,perm,nine,prior,full,nd,matching⟩ := E19NineParent.decompose geo rank
  have oldND := nodup_tail nd
  rcases numeric ok (r := 9) (Nat.le_refl _) old prior oldND nine with safe | ⟨p,hp,iso⟩
  · exact E19RegisteredFresh.five perm (safe future full)
  · have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h p hp) with cut | ready
    · exact E19RegisteredFresh.five perm ((cut_is_safe prior oldND iso cut) future full)
    · obtain ⟨target,code,edge,good⟩ := twelve_model ready
      exact E19RegisteredFresh.parent perm matching (E19Unordered.trans iso edge) good

theorem restorable (ok : verified = true) : ∀ rows, Geometry rows → Restorable rows := by
  apply E19RegisteredFresh.six_through_eleven
  intro rows geo low high
  by_cases last : rows.length = 10 ∨ rows.length = 11
  · exact upper ok geo last
  · obtain ⟨arranged,perm,legal⟩ := arrange geo
    have eq := perm.length_eq
    have depth : arranged.length ≤ 9 := by omega
    have choices : arranged.length = 6 ∨ arranged.length = 7 ∨ arranged.length = 8 ∨ arranged.length = 9 := by omega
    have member : arranged.length ∈ [6,7,8,9] := by simpa using choices
    exact Or.inl (E19PrunedH3Assembly.transport (equivalent_of_perm perm)
      (lower ok member depth legal (perm.nodup geo.distinct) rfl))

end E19ProceduralH3
#print axioms E19ProceduralH3.classified_model
#print axioms E19ProceduralH3.twelve_model
#print axioms E19ProceduralH3.restorable
