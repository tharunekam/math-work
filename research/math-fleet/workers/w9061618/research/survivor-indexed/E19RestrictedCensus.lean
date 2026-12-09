import E19ProceduralOrder
import E19TripleParents

namespace E19RestrictedCensus
open E19ProceduralCensus E19CensusInduction E19LayerWitness E19CensusAdvance E19PrunedTail
open E19AutomaticExtension E19TransportExtension E19Unordered E19PaletteTransport

def eligible (rule : Nat → Bool) (rows : Family) : Prop :=
  ∀ m ∈ rows, rule (points m).length = true

/-- An incidence equivalence preserves eligibility of every individual line
without requiring a canonical order or an independently checked length. -/
theorem transport {rule : Nat → Bool} {old model : Family} (iso : Equivalent 12 old model)
    (bounded : ∀ m ∈ old, m < 2^12) (ok : eligible rule old) : eligible rule model := by
  obtain ⟨f,g,gf,fg,fix,_,backward⟩ := iso
  intro n hn
  obtain ⟨m,hm,pair⟩ := backward n hn
  have equal : move g m = n := by
    apply Nat.eq_of_testBit_eq
    intro y
    rw [move_bit gf fix (bounded m hm)]
    simpa only [fg] using pair (g y)
  rw [←equal,move_size gf fg fix (bounded m hm)]
  exact ok m hm

def children (rule : Nat → Bool) (p : Family) : Pool :=
  ((candidates p).filter fun x => rule (points x).length).map
    (E19ProceduralCensus.child E19ProceduralOrder.order p)

def models (rule : Nat → Bool) : Nat → Pool
  | 0 => [[]]
  | n+1 => dedup ((models rule n).flatMap (children rule))

theorem original {rule : Nat → Bool} {k : Nat}
    (regularity : ∀ j < k, ∀ p ∈ models rule j, regular p = true)
    (rows : Family) (legal : Legal rows) (nd : rows.Nodup) (size : rows.length = k)
    (shape : eligible rule rows) :
    ∃ p ∈ models rule k, Equivalent 12 rows p := by
  induction k generalizing rows with
  | zero =>
    cases rows with
    | nil => exact ⟨[],by simp [models],equivalent_of_perm (List.Perm.refl _)⟩
    | cons h t => simp at size
  | succ k ih =>
    cases rows with
    | nil => simp at size
    | cons m old =>
      have lower : old.length = k := by simpa only [List.length_cons,Nat.succ.injEq] using size
      have prev : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
      have oldND := (List.nodup_cons.mp nd).2
      obtain ⟨p,hp,iso⟩ := ih (fun j hj => regularity j (Nat.lt_succ_of_lt hj)) old prev oldND lower
        (fun a ha => shape a (List.mem_cons_of_mem m ha))
      obtain ⟨x,hx,moved⟩ := visit iso oldND legal (regularity k (Nat.lt_succ_self k) p hp)
      have shapeX := transport moved legal.bounds shape x List.mem_cons_self
      let target := E19ProceduralCensus.child E19ProceduralOrder.order p x
      have member : target ∈ children rule p :=
        List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,shapeX⟩,rfl⟩
      exact ⟨target,kept (List.mem_flatMap.mpr ⟨p,hp,member⟩),
        E19Unordered.trans moved (child_equivalent _ p x)⟩

def anySize (_ : Nat) : Bool := true
def onlyThree (s : Nat) : Bool := s == 3

theorem triple_eligible {old : Family} (triples : E19TripleParents.Triples old) :
    eligible onlyThree old := fun m hm => beq_iff_eq.mpr (triples m hm)

end E19RestrictedCensus
#print axioms E19RestrictedCensus.transport
#print axioms E19RestrictedCensus.original
#print axioms E19RestrictedCensus.triple_eligible
