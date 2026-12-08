import TwelveFiveReached

namespace Erdos132.TwelveFiveMeasurement

open Erdos132.TwelveFiveTables (Bank State get hue word)
open Erdos132.SixPinRules (pack5 spoke)
open Erdos132.SevenPinGeometry (pack5_read)
open Erdos132.SixPinReadout (edgeList position read_edge)
open Erdos132.ReflectedPattern (digit colour)
open Erdos132.PackedSubword (Realizes)

def place (e : Equiv.Perm (Fin 5)) (i : Fin 12) : Fin 12 :=
  if i.val<7 then pin (Fin.ofNat 7 i.val) else outside (e (Fin.ofNat 5 (i.val-7)))

private theorem covers : ∀i : Fin 12,(∃u : Fin 7,pin u=i) ∨ ∃u : Fin 5,outside u=i := by decide

private theorem old_place (e : Equiv.Perm (Fin 5)) (i : Fin 7) : place e (pin i)=pin i := by
  have cast : Fin.ofNat 7 i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  change (if i.val<7 then pin (Fin.ofNat 7 i.val) else _)=pin i
  simp only [if_pos i.isLt,cast]

private theorem extra_place (e : Equiv.Perm (Fin 5)) (i : Fin 5) : place e (outside i)=outside (e i) := by
  have cast : Fin.ofNat 5 i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  change (if 7+i.val<7 then _ else outside (e (Fin.ofNat 5 (7+i.val-7))))=outside (e i)
  simp only [if_neg (show ¬7+i.val<7 by omega),Nat.add_sub_cancel_left,cast]

theorem place_inj (e : Equiv.Perm (Fin 5)) : Function.Injective (place e) := by
  have invert (i : Fin 12) : place e.symm (place e i)=i := by
    rcases covers i with ⟨u,rfl⟩|⟨u,rfl⟩
    · simp only [old_place]
    · simp only [extra_place,Equiv.symm_apply_apply]
  intro i j eq
  exact (invert i).symm.trans ((congrArg (place e.symm) eq).trans (invert j))

private theorem twelve_slots : ∀i j : Fin 12,i<j →
    (edgeList (List.range 12))[position 12 i j]?=some (i.val,j.val) := by decide

private theorem spoke_incoming {A} (q : Measurement A) (e : Equiv.Perm (Fin 5)) {i j : Nat} (lt : i<j) :
    spoke (pack5 (newHues q e j)) i=(q.label (outside (e (Fin.ofNat 5 i))) (outside (e (Fin.ofNat 5 j)))).val := by
  apply pack5_read ?_ (range_slot lt _)
  intro v hv
  obtain ⟨k,_,rfl⟩:=List.mem_map.mp hv
  exact (q.label _ _).isLt

theorem full_labels {A} (q : Measurement A) (b : Bank) (formed : Form q b.base)
    (e : Equiv.Perm (Fin 5)) (index : Fin 5 → Fin b.stars.size)
    (listed : ∀j,b.stars[index j]=code q (e j)) (i j : Fin 12) (lt : i<j) :
    colour (k:=5) (word b (prefix q e index 5)) i j=q.label (place e i) (place e j) := by
  let T:=prefix q e index 5
  have decoded : digit 12 (word b T) i j=hue b T i j := by
    apply read_edge _ ?_ (twelve_slots i j lt)
    intro p _
    unfold hue
    split
    · exact Nat.mod_lt _ (by decide)
    · split <;> exact (Nat.mod_lt _ (by decide : 0<5)).trans (by decide)
  have sites (h : Nat) (small : h<5) : get T.vertices h=(index (Fin.ofNat 5 h)).val := by
    unfold get
    rw [show T.vertices=_ from prefix_vertices q e index 5,range_slot small]
    rfl
  have joins (h : Nat) (small : h<5) : get T.joins h=pack5 (newHues q e h) := by
    unfold get
    rw [show T.joins=_ from prefix_joins q e index 5,range_slot small]
    rfl
  have col : hue b T i j=(q.label (place e i) (place e j)).val := by
    have order : i.val<j.val:=lt
    by_cases hj : j.val<7
    · have hi : i.val<7:=by omega
      simp only [hue,place,if_pos hi,if_pos hj]
      exact fixed_edge q formed hi hj order
    · have smallJ : j.val-7<5 := by have z:=j.isLt;omega
      by_cases hi : i.val<7
      · simp only [hue,place,if_neg hj,if_pos hi,sites _ smallJ]
        rw [getElem?_eq_getElem (index (Fin.ofNat 5 (j.val-7))).isLt,Option.getD_some,listed]
        exact ray q (e (Fin.ofNat 5 (j.val-7))) hi
      · have apart : i.val-7<j.val-7 := by omega
        simp only [hue,place,if_neg hj,if_neg hi,joins _ smallJ]
        exact spoke_incoming q e apart
  apply Fin.ext
  change digit 12 (word b T) i j%5=_
  rw [decoded,col,Nat.mod_eq_of_lt (q.label _ _).isLt]

theorem full_physical {A} (q : Measurement A) (b : Bank) (formed : Form q b.base)
    (e : Equiv.Perm (Fin 5)) (index : Fin 5 → Fin b.stars.size)
    (listed : ∀j,b.stars[index j]=code q (e j)) :
    Realizes 12 5 (word b (prefix q e index 5)) := by
  refine ⟨fun i=>q.site (place e i),q.squared,q.squared_injective,q.squared_nonzero,?_⟩
  intro i j lt
  rw [full_labels q b formed e index listed i j lt]
  exact congrArg (fun x : ℝ=>x^2) (q.measured _ _ ((place_inj e).ne (ne_of_lt lt)))

end Erdos132.TwelveFiveMeasurement
#print axioms Erdos132.TwelveFiveMeasurement.place_inj
#print axioms Erdos132.TwelveFiveMeasurement.full_labels
#print axioms Erdos132.TwelveFiveMeasurement.full_physical
