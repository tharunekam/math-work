import StreamWidening324f
import StreamTable324f
import WitegTableCensus324f

namespace StreamTableApplications324f
open StreamRelabel324f StreamTable324f WitegRejectedCover WitegNumericInstructions
open WitegDecodedTransport WitegForest WitegPrintableRows WitegTableCensus324f

theorem pairwise_of_rows {ws cs ss} (rs : Rows ws cs ss) :
    PairwiseInputs unpack cs ss := by
  induction rs with
  | nil => trivial
  | cons head _ tail => exact ⟨head,tail⟩

theorem rows_of_census {ws ns cs ss count} (h : check ws ns cs ss = some count) :
    Rows ws cs ss := by
  induction ws generalizing ns cs ss count with
  | nil =>
    cases ns <;> cases cs <;> cases ss <;> first | exact .nil | simp [check] at h
  | cons w ws ih =>
    cases ns with
    | nil => cases cs <;> cases ss <;> simp [check] at h
    | cons n ns =>
      cases cs with
      | nil => cases ss <;> simp [check] at h
      | cons c cs =>
        cases ss with
        | nil => simp [check] at h
        | cons s ss =>
          cases hu : unpack s with
          | none => simp [check,hu] at h
          | some p =>
            obtain ⟨cut,old⟩ := p
            simp [check,hu] at h
            cases hr : check ws ns cs ss with
            | none => simp [hr] at h
            | some result =>
              have hc : cut = c%128 := by grind
              have hb : old < 9^n := by grind
              have hn : normalizeAux n old = expand (c >>> 7) := by grind
              exact .cons ⟨old,hc ▸ hu,hn ▸ rel_of_normalize n old (Nat.div_eq_of_lt hb)⟩ (ih hr)

theorem verify_from_rows {ws cs ss} (rs : Rows ws cs ss) {m : Mode}
    (ok : verifyWith (WitegGuardedStream.test m) ws ss = true) :
    verify m ws cs = true :=
  verify_of_accepted unpack m ws cs ss (pairwise_of_rows rs) ok

theorem finish_from_guarded
    (os : Rows ordinaryRows ordinaryCells ordinaryStreams)
    (ss : Rows sixHoleRows sixHolesCells sixHolesStreams)
    (ordinary : verifyWith (WitegGuardedStream.test .ordinary) ordinaryRows ordinaryStreams = true)
    (six : verifyWith (WitegGuardedStream.test .sixHoles) sixHoleRows sixHolesStreams = true) :
    RowsClosed := finish (verify_from_rows os ordinary) (verify_from_rows ss six)

#print axioms rows_of_census
#print axioms verify_from_rows
#print axioms finish_from_guarded
end StreamTableApplications324f
