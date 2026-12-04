import CounterLedgerConservation35Review

/-!
Incidence certificates for the saved area and signed-axis gate topologies.
A boundary occurrence at position i has ordinal i+1, including occurrences
which a concrete slot maps to the same signed literal. The j-th allocated
auxiliary has ordinal arity+j, counting j from 1.
-/

namespace Packing35.CounterTemplateInstancesReview

open SignedGateAssemblyReview CounterLedgerConservationReview

universe u v
variable {α : Type u} {β : Type v}

def wire (ordinal : ℕ) : Signed ℕ := (ordinal, true)

/- BEGIN FROZEN TEMPLATE DATA -/

def areaBoundary : List (Signed ℕ) :=
  (List.range 64).map (fun i => wire (i + 1))

def areaLedger : List (ℕ × Gate ℕ) := [
  (1, .full (wire 64) (wire 63) (wire 62) (wire 65) (wire 66)),
  (1, .full (wire 65) (wire 61) (wire 60) (wire 67) (wire 68)),
  (1, .full (wire 67) (wire 59) (wire 58) (wire 69) (wire 70)),
  (1, .full (wire 69) (wire 57) (wire 56) (wire 71) (wire 72)),
  (1, .full (wire 71) (wire 55) (wire 54) (wire 73) (wire 74)),
  (1, .full (wire 73) (wire 53) (wire 52) (wire 75) (wire 76)),
  (1, .full (wire 75) (wire 51) (wire 50) (wire 77) (wire 78)),
  (1, .full (wire 77) (wire 49) (wire 48) (wire 79) (wire 80)),
  (1, .full (wire 79) (wire 47) (wire 46) (wire 81) (wire 82)),
  (1, .full (wire 81) (wire 45) (wire 44) (wire 83) (wire 84)),
  (1, .full (wire 83) (wire 43) (wire 42) (wire 85) (wire 86)),
  (1, .full (wire 85) (wire 41) (wire 40) (wire 87) (wire 88)),
  (1, .full (wire 87) (wire 39) (wire 38) (wire 89) (wire 90)),
  (1, .full (wire 89) (wire 37) (wire 36) (wire 91) (wire 92)),
  (1, .full (wire 91) (wire 35) (wire 34) (wire 93) (wire 94)),
  (1, .full (wire 93) (wire 33) (wire 32) (wire 95) (wire 96)),
  (1, .full (wire 95) (wire 31) (wire 30) (wire 97) (wire 98)),
  (1, .full (wire 97) (wire 29) (wire 28) (wire 99) (wire 100)),
  (1, .full (wire 99) (wire 27) (wire 26) (wire 101) (wire 102)),
  (1, .full (wire 101) (wire 25) (wire 24) (wire 103) (wire 104)),
  (1, .full (wire 103) (wire 23) (wire 22) (wire 105) (wire 106)),
  (1, .full (wire 105) (wire 21) (wire 20) (wire 107) (wire 108)),
  (1, .full (wire 107) (wire 19) (wire 18) (wire 109) (wire 110)),
  (1, .full (wire 109) (wire 17) (wire 16) (wire 111) (wire 112)),
  (1, .full (wire 111) (wire 15) (wire 14) (wire 113) (wire 114)),
  (1, .full (wire 113) (wire 13) (wire 12) (wire 115) (wire 116)),
  (1, .full (wire 115) (wire 11) (wire 10) (wire 117) (wire 118)),
  (1, .full (wire 117) (wire 9) (wire 8) (wire 119) (wire 120)),
  (1, .full (wire 119) (wire 7) (wire 6) (wire 121) (wire 122)),
  (1, .full (wire 121) (wire 5) (wire 4) (wire 123) (wire 124)),
  (1, .full (wire 123) (wire 3) (wire 2) (wire 125) (wire 126)),
  (1, .half (wire 1) (wire 125) (wire 127) (wire 128)),
  (2, .full (wire 128) (wire 126) (wire 124) (wire 129) (wire 130)),
  (2, .full (wire 129) (wire 122) (wire 120) (wire 131) (wire 132)),
  (2, .full (wire 131) (wire 118) (wire 116) (wire 133) (wire 134)),
  (2, .full (wire 133) (wire 114) (wire 112) (wire 135) (wire 136)),
  (2, .full (wire 135) (wire 110) (wire 108) (wire 137) (wire 138)),
  (2, .full (wire 137) (wire 106) (wire 104) (wire 139) (wire 140)),
  (2, .full (wire 139) (wire 102) (wire 100) (wire 141) (wire 142)),
  (2, .full (wire 141) (wire 98) (wire 96) (wire 143) (wire 144)),
  (2, .full (wire 143) (wire 94) (wire 92) (wire 145) (wire 146)),
  (2, .full (wire 145) (wire 90) (wire 88) (wire 147) (wire 148)),
  (2, .full (wire 147) (wire 86) (wire 84) (wire 149) (wire 150)),
  (2, .full (wire 149) (wire 82) (wire 80) (wire 151) (wire 152)),
  (2, .full (wire 151) (wire 78) (wire 76) (wire 153) (wire 154)),
  (2, .full (wire 153) (wire 74) (wire 72) (wire 155) (wire 156)),
  (2, .full (wire 155) (wire 70) (wire 68) (wire 157) (wire 158)),
  (2, .half (wire 66) (wire 157) (wire 159) (wire 160)),
  (4, .full (wire 160) (wire 158) (wire 156) (wire 161) (wire 162)),
  (4, .full (wire 161) (wire 154) (wire 152) (wire 163) (wire 164)),
  (4, .full (wire 163) (wire 150) (wire 148) (wire 165) (wire 166)),
  (4, .full (wire 165) (wire 146) (wire 144) (wire 167) (wire 168)),
  (4, .full (wire 167) (wire 142) (wire 140) (wire 169) (wire 170)),
  (4, .full (wire 169) (wire 138) (wire 136) (wire 171) (wire 172)),
  (4, .full (wire 171) (wire 134) (wire 132) (wire 173) (wire 174)),
  (4, .half (wire 130) (wire 173) (wire 175) (wire 176)),
  (8, .full (wire 176) (wire 174) (wire 172) (wire 177) (wire 178)),
  (8, .full (wire 177) (wire 170) (wire 168) (wire 179) (wire 180)),
  (8, .full (wire 179) (wire 166) (wire 164) (wire 181) (wire 182)),
  (8, .half (wire 162) (wire 181) (wire 183) (wire 184)),
  (16, .full (wire 184) (wire 182) (wire 180) (wire 185) (wire 186)),
  (16, .half (wire 178) (wire 185) (wire 187) (wire 188)),
  (32, .half (wire 186) (wire 188) (wire 189) (wire 190))
]

def areaTerminal : List (Signed ℕ) :=
  copies [wire 127] 1 ++
  copies [wire 159] 2 ++
  copies [wire 175] 4 ++
  copies [wire 183] 8 ++
  copies [wire 187] 16 ++
  copies [wire 189] 32 ++
  copies [wire 190] 64

def axisBoundary : List (Signed ℕ) :=
  (List.range 49).map (fun i => wire (i + 1))

def axisLedger : List (ℕ × Gate ℕ) := [
  (1, .full (wire 49) (wire 48) (wire 47) (wire 50) (wire 51)),
  (1, .full (wire 50) (wire 46) (wire 45) (wire 52) (wire 53)),
  (1, .full (wire 52) (wire 44) (wire 43) (wire 54) (wire 55)),
  (1, .full (wire 54) (wire 42) (wire 41) (wire 56) (wire 57)),
  (1, .full (wire 56) (wire 40) (wire 39) (wire 58) (wire 59)),
  (1, .full (wire 58) (wire 38) (wire 37) (wire 60) (wire 61)),
  (1, .full (wire 60) (wire 36) (wire 35) (wire 62) (wire 63)),
  (1, .full (wire 62) (wire 34) (wire 33) (wire 64) (wire 65)),
  (1, .full (wire 64) (wire 32) (wire 31) (wire 66) (wire 67)),
  (1, .full (wire 66) (wire 30) (wire 29) (wire 68) (wire 69)),
  (1, .full (wire 68) (wire 28) (wire 27) (wire 70) (wire 71)),
  (1, .full (wire 70) (wire 26) (wire 25) (wire 72) (wire 73)),
  (1, .full (wire 72) (wire 24) (wire 23) (wire 74) (wire 75)),
  (1, .full (wire 74) (wire 22) (wire 21) (wire 76) (wire 77)),
  (1, .full (wire 76) (wire 20) (wire 19) (wire 78) (wire 79)),
  (1, .full (wire 78) (wire 18) (wire 17) (wire 80) (wire 81)),
  (1, .full (wire 80) (wire 16) (wire 15) (wire 82) (wire 83)),
  (1, .full (wire 82) (wire 14) (wire 13) (wire 84) (wire 85)),
  (1, .full (wire 84) (wire 12) (wire 11) (wire 86) (wire 87)),
  (1, .full (wire 86) (wire 10) (wire 9) (wire 88) (wire 89)),
  (1, .full (wire 88) (wire 8) (wire 7) (wire 90) (wire 91)),
  (1, .full (wire 90) (wire 6) (wire 5) (wire 92) (wire 93)),
  (1, .full (wire 92) (wire 4) (wire 3) (wire 94) (wire 95)),
  (1, .full (wire 94) (wire 2) (wire 1) (wire 96) (wire 97)),
  (2, .full (wire 97) (wire 95) (wire 93) (wire 98) (wire 99)),
  (2, .full (wire 98) (wire 91) (wire 89) (wire 100) (wire 101)),
  (2, .full (wire 100) (wire 87) (wire 85) (wire 102) (wire 103)),
  (2, .full (wire 102) (wire 83) (wire 81) (wire 104) (wire 105)),
  (2, .full (wire 104) (wire 79) (wire 77) (wire 106) (wire 107)),
  (2, .full (wire 106) (wire 75) (wire 73) (wire 108) (wire 109)),
  (2, .full (wire 108) (wire 71) (wire 69) (wire 110) (wire 111)),
  (2, .full (wire 110) (wire 67) (wire 65) (wire 112) (wire 113)),
  (2, .full (wire 112) (wire 63) (wire 61) (wire 114) (wire 115)),
  (2, .full (wire 114) (wire 59) (wire 57) (wire 116) (wire 117)),
  (2, .full (wire 116) (wire 55) (wire 53) (wire 118) (wire 119)),
  (2, .half (wire 51) (wire 118) (wire 120) (wire 121)),
  (4, .full (wire 121) (wire 119) (wire 117) (wire 122) (wire 123)),
  (4, .full (wire 122) (wire 115) (wire 113) (wire 124) (wire 125)),
  (4, .full (wire 124) (wire 111) (wire 109) (wire 126) (wire 127)),
  (4, .full (wire 126) (wire 107) (wire 105) (wire 128) (wire 129)),
  (4, .full (wire 128) (wire 103) (wire 101) (wire 130) (wire 131)),
  (4, .half (wire 99) (wire 130) (wire 132) (wire 133)),
  (8, .full (wire 133) (wire 131) (wire 129) (wire 134) (wire 135)),
  (8, .full (wire 134) (wire 127) (wire 125) (wire 136) (wire 137)),
  (8, .half (wire 123) (wire 136) (wire 138) (wire 139)),
  (16, .full (wire 139) (wire 137) (wire 135) (wire 140) (wire 141))
]

def axisTerminal : List (Signed ℕ) :=
  copies [wire 96] 1 ++
  copies [wire 120] 2 ++
  copies [wire 132] 4 ++
  copies [wire 138] 8 ++
  copies [wire 140] 16 ++
  copies [wire 141] 32

/- END FROZEN TEMPLATE DATA -/

/-- Partition the list with a finite binary tree of natural-number cuts.
    Every list is permuted, even when keys fall outside the tree's range. -/
private def bucketOrder : ℕ → ℕ → List (Signed ℕ) → List (Signed ℕ)
  | 0, _, xs => xs
  | n + 1, base, xs =>
    let middle := base + 2 ^ n
    let lower := fun x : Signed ℕ => decide (x.1 < middle)
    bucketOrder n base (xs.filter lower) ++
      bucketOrder n middle (xs.filter (fun x => !lower x))

private theorem bucketOrder_perm (n base : ℕ) (xs : List (Signed ℕ)) :
    (bucketOrder n base xs).Perm xs := by
  induction n generalizing base xs with
  | zero => exact List.Perm.refl xs
  | succ n ih =>
    let middle := base + 2 ^ n
    let lower := fun x : Signed ℕ => decide (x.1 < middle)
    change ((bucketOrder n base (xs.filter lower)) ++
      bucketOrder n middle (xs.filter (fun x => !lower x))).Perm xs
    exact ((ih base _).append (ih middle _)).trans (List.filter_append_perm lower xs)

private theorem perm_of_bucket_eq (lhs rhs : List (Signed ℕ))
    (eqn : bucketOrder 8 0 lhs = bucketOrder 8 0 rhs) : lhs.Perm rhs :=
  (bucketOrder_perm 8 0 lhs).symm.trans
    ((List.Perm.of_eq eqn).trans (bucketOrder_perm 8 0 rhs))

theorem area_incidence : List.Perm
    (areaBoundary ++ occurrences outputs areaLedger)
    (areaTerminal ++ occurrences inputs areaLedger) := by
  apply perm_of_bucket_eq
  decide +kernel

theorem axis_incidence : List.Perm
    (axisBoundary ++ occurrences outputs axisLedger)
    (axisTerminal ++ occurrences inputs axisLedger) := by
  apply perm_of_bucket_eq
  decide +kernel

theorem occurrence_lengths :
    (areaBoundary ++ occurrences outputs areaLedger).length = 640 ∧
    (axisBoundary ++ occurrences outputs axisLedger).length = 385 := by
  decide +kernel

def relabelGate (f : Signed α → Signed β) : Gate α → Gate β
  | .half a b s c => .half (f a) (f b) (f s) (f c)
  | .full a b c s k => .full (f a) (f b) (f c) (f s) (f k)

def relabelLedger (f : Signed α → Signed β) (ledger : List (ℕ × Gate α)) :
    List (ℕ × Gate β) :=
  ledger.map (fun entry => (entry.1, relabelGate f entry.2))

private theorem copies_map (f : Signed α → Signed β) (xs : List (Signed α)) (n : ℕ) :
    (copies xs n).map f = copies (xs.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [copies, List.map_append, ih]

private theorem occurrences_map (f : Signed α → Signed β)
    (src : Gate α → List (Signed α)) (dst : Gate β → List (Signed β))
    (gateEq : ∀ g, (src g).map f = dst (relabelGate f g))
    (ledger : List (ℕ × Gate α)) :
    (occurrences src ledger).map f = occurrences dst (relabelLedger f ledger) := by
  induction ledger with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨w, g⟩
    simp only [relabelLedger, List.map_cons, occurrences, List.map_append, copies_map, gateEq, ih]

/-- A literal map may reverse polarity and map several occurrences to one literal. -/
theorem incidence_map (f : Signed α → Signed β) (ledger : List (ℕ × Gate α))
    (boundary terminal : List (Signed α))
    (inc : List.Perm (boundary ++ occurrences outputs ledger)
      (terminal ++ occurrences inputs ledger)) :
    List.Perm (boundary.map f ++ occurrences outputs (relabelLedger f ledger))
      (terminal.map f ++ occurrences inputs (relabelLedger f ledger)) := by
  have hi := occurrences_map f inputs inputs (fun g => by cases g <;> rfl) ledger
  have ho := occurrences_map f outputs outputs (fun g => by cases g <;> rfl) ledger
  simpa only [List.map_append, hi, ho] using inc.map f

theorem area_substituted_conservation (f : Signed ℕ → Signed α) (assign : α → Bool)
    (sat : (assemble ((relabelLedger f areaLedger).map Prod.snd)).eval assign = true) :
    value assign (areaBoundary.map f) = value assign (areaTerminal.map f) :=
  incidence_conserves assign (relabelLedger f areaLedger) _ _
    (incidence_map f areaLedger areaBoundary areaTerminal area_incidence) sat

theorem axis_substituted_conservation (f : Signed ℕ → Signed α) (assign : α → Bool)
    (sat : (assemble ((relabelLedger f axisLedger).map Prod.snd)).eval assign = true) :
    value assign (axisBoundary.map f) = value assign (axisTerminal.map f) :=
  incidence_conserves assign (relabelLedger f axisLedger) _ _
    (incidence_map f axisLedger axisBoundary axisTerminal axis_incidence) sat

#print axioms area_incidence
#print axioms axis_incidence
#print axioms occurrence_lengths
#print axioms incidence_map
#print axioms area_substituted_conservation
#print axioms axis_substituted_conservation

end Packing35.CounterTemplateInstancesReview
