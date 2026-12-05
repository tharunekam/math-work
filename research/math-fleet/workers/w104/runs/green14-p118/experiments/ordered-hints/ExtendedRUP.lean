import GeometryRUP

namespace Green14Unit

open Green14Packed.Sweep Green14Packed.Sweep.Iteration

def forced (pins : List Literal) (r : Row) : List Literal :=
  match live pins r.clause with
  | [l] => [l]
  | _ => []

theorem forced_good {board : Nat → Bool} {pins : List Literal} (matchPins : Agrees board pins)
    (nr : NoRedTriples board) (nb : NoBlueRuns board) (r : Row) :
    Agrees board (forced pins r) := by
  obtain ⟨w,member,truth⟩ := live_true matchPins (row_true nr nb r)
  intro q hq
  unfold forced at hq
  split at hq
  · rename_i l same
    simp [same] at member
    simp at hq
    simpa [hq,member] using truth
  · simp at hq

def extended (pins : List Literal) (deductions : List Row) : List Literal :=
  pins ++ deductions.flatMap (forced pins)

def extendedPool (ps : List (Fin 218 × Bool)) (deductions rs : List Row) : Array Clause :=
  (rs.map (fun r => live (extended (pinLits ps) deductions) r.clause)).toArray

theorem extended_solves (ps : List (Fin 218 × Bool)) (deductions rs : List Row) (es : List Entry)
    (pass : archive (extendedPool ps deductions rs) es = true) : SolvedPins ps := by
  intro board nr nb good
  have raw : Agrees board (pinLits ps) := by
    intro l h
    obtain ⟨pin,member,eq⟩ := List.mem_map.mp h
    subst l
    exact good pin member
  have more : Agrees board (extended (pinLits ps) deductions) := by
    intro l h
    rcases List.mem_append.mp h with first | added
    · exact raw _ first
    · obtain ⟨row,_,required⟩ := List.mem_flatMap.mp added
      exact forced_good raw nr nb row l required
  apply archive_reject (b := board) _ es pass
  intro cl member
  have mem : cl ∈ rs.map (fun r => live (extended (pinLits ps) deductions) r.clause) := by
    simpa [extendedPool] using member
  obtain ⟨r,_,eq⟩ := List.mem_map.mp mem
  subst cl
  exact live_true more (row_true nr nb r)

def unpack : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | count+1, width, bits => (bits % (2^width)) :: unpack count width (bits >>> width)

def decodeLit (x : Nat) : Literal := ⟨x / 2, x % 2 == 1⟩

def entry (literalCount literals hintCount units conflict : Nat) : Entry :=
  ⟨(unpack literalCount 9 literals).map decodeLit,
    (unpack hintCount 24 units).map (fun a => (a >>> 9,decodeLit (a % 512))), conflict⟩

def decodeRow (x : Nat) : Row := ⟨x % 2 == 1, x / 2 % 256, x / 512⟩

#print axioms extended_solves
end Green14Unit
