import MaskStream
import E19Expand
import E19TablesBase

namespace EFL11.MaskPalette
open EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskCore

theorem limb_loop_eq (base edge d sw cw used allowed : Nat) :
    E19Limb.loop base edge d sw cw used allowed =
    maskLoop (fun p => (((E19Limb.expand 11 base)[p.1]?).getD 0) <<< (11*p.2.val))
      (fun p => ((E19Limb.expand 121 edge)[p.1]?).getD 0)
      (rawRows (E19Data.digits d 165 sw) (E19Data.digits d 11 cw)) used allowed := by
  induction d generalizing sw cw used allowed with
  | zero => rfl
  | succ d ih =>
    have hi : sw % 165 < 165 := Nat.mod_lt _ (by decide)
    simp only [E19Limb.loop, E19Data.digits, rawRows, List.headD_cons, List.tail_cons,
      maskLoop,pointOf,Nat.mod_mod,hi,true_and,E19Limb.expand_get _ _ _ hi,ih] <;> rfl

def limbUseOK (base : Nat) : Bool :=
  (List.range 165).all fun i => (List.range 11).all fun c =>
    decide ((((base >>> (11*i)) &&& 2047) <<< (11*c)) = useMask (i,pointOf c))

def limbEdgeOK (labels : List Nat) (edge : Nat) : Bool :=
  (List.range 165).all fun i =>
    decide (((edge >>> (121*i)) &&& 0x1ffffffffffffffffffffffffffffff) = edgeMask labels (i,0))

theorem limbUse_sound (base : Nat) (h : limbUseOK base = true) :
    useTableOK (E19Limb.expand 11 base) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have eqn := E19Limb.expand_get 11 base i (List.mem_range.mp hi)
  simpa only [eqn] using (List.all_eq_true.mp h i hi)

theorem limbEdge_sound (labels : List Nat) (edge : Nat) (h : limbEdgeOK labels edge = true) :
    edgeTableOK labels (E19Limb.expand 121 edge) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have eqn := E19Limb.expand_get 121 edge i (List.mem_range.mp hi)
  simpa only [eqn] using (List.all_eq_true.mp h i hi)

theorem limb_palette (base edge diag d sw cw : Nat) (labels : List Nat)
    (hu : limbUseOK base = true) (he : limbEdgeOK labels edge = true)
    (hd : diag = selfMask labels) (ho : orderOK labels = true)
    (h : E19Limb.loop base edge d sw cw 0 diag = true) :
    hasPalette (decodeState (E19Data.digits d 165 sw)) := by
  apply streamOK_sound (E19Limb.expand 11 base) (E19Limb.expand 121 edge) diag _ labels
    (E19Data.digits d 11 cw) (limbUse_sound _ hu) (limbEdge_sound _ _ he) hd ho
  exact (limb_loop_eq base edge d sw cw 0 diag).symm.trans h

#print axioms limb_palette
end EFL11.MaskPalette
