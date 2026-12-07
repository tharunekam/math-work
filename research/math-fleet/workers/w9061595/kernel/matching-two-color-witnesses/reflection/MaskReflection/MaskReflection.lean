import MaskGeometry

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace EFL11.MaskPalette
open EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskCore

def rawRows : List Nat → List Nat → List R
  | [], _ => []
  | t::ts, cs => (t, pointOf (cs.headD 0)) :: rawRows ts cs.tail

theorem raw_blocks (s cs : List Nat) :
    (rawRows s cs).map (fun p => decodeBlock p.1) = s.map decodeBlock := by
  induction s generalizing cs with
  | nil => rfl
  | cons t ts ih => simp [rawRows, ih]

def orderOK (labels : List Nat) : Bool :=
  decide (∀ v : Point, unlab labels (lab labels v) = v)

def fastOK (s labels colors : List Nat) : Bool :=
  let rows := rawRows s colors
  let seen := scan useMask rows
  (((orderOK labels && (rows.all fun p => decide (p.1 < 165))) && seen.2) &&
    decide (seen.1 &&& allowedMask labels rows = seen.1))

theorem fastOK_sound (s labels colors : List Nat) (h : fastOK s labels colors = true) :
    hasPalette (decodeState s) := by
  let rows := rawRows s colors
  change (((orderOK labels && (rows.all fun p => decide (p.1 < 165))) &&
    (scan useMask rows).2) && decide ((scan useMask rows).1 &&& allowedMask labels rows =
      (scan useMask rows).1)) = true at h
  simp only [orderOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at h
  obtain ⟨inverse,valid,separate,subset⟩ := h
  have inj : Function.Injective (lab labels) := fun _ _ eqn =>
    (inverse _).symm.trans ((congrArg (unlab labels) eqn).trans (inverse _))
  have inSystem {p : R} (hp : p ∈ rows) : decodeBlock p.1 ∈ decodeState s := by
    apply List.mem_toFinset.mpr
    rw [← raw_blocks s colors]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  have represented (E : decodeState s) : ∃ p ∈ rows, decodeBlock p.1 = E.val := by
    have h := List.mem_toFinset.mp E.property
    change E.val ∈ s.map decodeBlock at h
    rw [← raw_blocks s colors] at h
    exact List.mem_map.mp h
  classical
  let pick : Block → R := fun E => if hE : E ∈ decodeState s then
    Classical.choose (represented ⟨E,hE⟩) else (0,0)
  have selected (E : Block) (he : E ∈ decodeState s) :
      pick E ∈ rows ∧ decodeBlock (pick E).1 = E := by
    simpa only [pick, dif_pos he] using Classical.choose_spec (represented ⟨E,he⟩)
  refine ⟨lab labels, inj, fun E => (pick E).2, ?_, ?_⟩
  · intro E he v hv w eqn
    obtain ⟨hp,hpE⟩ := selected E he
    have vmem : v ∈ decodeBlock (pick E).1 := hpE.symm ▸ hv
    have pbit := useBit (pick E) vmem
    have bit : (scan useMask rows).1.testBit (key v (pick E).2) = true := by
      rw [scan_union]
      exact (unionWith_bit _ _ _).mpr ⟨pick E,hp,pbit⟩
    rcases allowedBit labels rows v (pick E).2 (subset_bit subset bit) with self | ⟨q,hq,z,hz,hv',ec⟩
    · exact Or.inl (inj (add_left_cancel (eqn.trans self))).symm
    · have same : w = z := inj (add_left_cancel (eqn.trans ec))
      exact Or.inr ⟨decodeBlock q.1,inSystem hq,(legalCard q.1 (valid q hq)).ge,
        hv',same.symm ▸ hz⟩
  · intro E he F hf ne meet equal
    change (pick E).2 = (pick F).2 at equal
    obtain ⟨pe,eqE⟩ := selected E he
    obtain ⟨pf,eqF⟩ := selected F hf
    have hd : pick E ≠ pick F := by
      intro eqn
      exact ne (eqE.symm.trans ((congrArg (fun p : R => decodeBlock p.1) eqn).trans eqF))
    obtain ⟨v,hv⟩ := meet
    obtain ⟨hve,hvf⟩ := Finset.mem_inter.mp hv
    have be := useBit (pick E) (eqE.symm ▸ hve)
    have bf := useBit (pick F) (eqF.symm ▸ hvf)
    have forbid := scan_disjoint useMask rows separate (pick E) pe (pick F) pf hd _ be
    exact forbid (by simpa only [equal] using bf)

#print axioms fastOK_sound
end EFL11.MaskPalette
