import CornerCoverGeometry
import CornerSignatures

set_option maxHeartbeats 150000


namespace CapDP.CornerCover
open Packing33Pilot CapDP.BitTransfer

def originalSlot (t : Id) : Slot :=
  (⟨t.val/68,by omega⟩,⟨(t.val/4)%17,by omega⟩,⟨(t.val/2)%2,by omega⟩,⟨t.val%2,by omega⟩)

def localId (t : Slot) : Id :=
  ⟨(4*(17*t.1.val+t.2.1.val)+2*t.2.2.1.val+t.2.2.2.val)%1156,by omega⟩

def globalCell (p : Fin 289) : CellId := cellOfCode (33*(p.val/17)+p.val%17)
def referenceNear (p : Fin 289) : List Id := (slotsAt (globalCell p)).map localId

theorem local_original (t : Id) : localId (originalSlot t)=t := by
  apply Fin.ext
  dsimp [localId,originalSlot]
  omega

theorem global_point (p : Fin 289) : pointOf (globalCell p)=point p := by
  apply Prod.ext <;> dsimp [globalCell,cellOfCode,pointOf,point] <;> omega

theorem near_complete (t : Id) (p : Fin 289) (hit : point p∈tile t) : t∈referenceNear p := by
  apply List.mem_map.mpr
  refine ⟨originalSlot t,(slotsAt_iff ..).mpr ?_,local_original t⟩
  rwa [global_point]

structure Engine where
  near : Fin 289 → List Id
  data : Id → State
  coreMask : Nat
  pivot : Nat → Nat
  branch : Nat → Nat → Nat

structure Faithful (g : Engine) : Prop where
  nearby : ∀ t p, point p∈tile t → t∈g.near p
  tags : ∀ t, g.data t=tag t
  core : g.coreMask=encode CornerCover.core

def options (g : Engine) (p : Fin 289) (s : State) : List Id :=
  (g.near p).filter (fun t => (s.occ &&& (g.data t).occ)==0)

def finish (g : Engine) (s : State) : Bool :=
  ((g.coreMask &&& s.occ)==g.coreMask) && CornerSignatures.accepts s.e s.s s.j

def check (g : Engine) : Nat → Nat → State → Bool
  | 0, _, _ => false
  | fuel+1, node, s =>
    if node=0 then finish g s else
    let p := g.pivot node
    if hp : p<289 then
      let i : Fin 289 := ⟨p,hp⟩
      if s.occ.testBit (key (point i)) then false else
      ((options g i s).zipIdx).all fun pair =>
        check g fuel (g.branch node pair.2) (add s (g.data pair.1))
    else false

private theorem full_eq {T P : Tiles} (inside : P ⊆ T) (disjoint : Separate T)
    (touch : TouchesCore T)
    (full : encode core &&& (state (board 17 \ cover T) P).occ=encode core) : P=T := by
  apply Finset.Subset.antisymm inside
  intro t ht
  obtain ⟨p,hp,hc⟩ := touch t ht
  have hcore : (encode core).testBit (key p)=true :=
    (bit_encode ..).mpr (Finset.mem_image.mpr ⟨p,hc,rfl⟩)
  have bit := congrArg (fun a : Nat => a.testBit (key p)) full
  simp only [Nat.testBit_and,hcore,Bool.true_and] at bit
  have on := Finset.mem_biUnion.mpr ⟨t,ht,hp⟩
  have col := (mem_board.mp hc).2
  rcases (real_occ inside p (by omega)).mp bit with hole | taken
  · exact ((Finset.mem_sdiff.mp hole).2 on).elim
  · obtain ⟨u,hu,hit⟩ := Finset.mem_biUnion.mp taken
    by_cases eq : t=u
    · exact eq ▸ hu
    · exact (Finset.disjoint_left.mp (disjoint t ht u (inside hu) eq) hp hit).elim

theorem check_sound (g : Engine) (cert : Faithful g) (T : Tiles) (disjoint : Separate T)
    (touch : TouchesCore T) (fuel node : Nat) (P : Tiles) (inside : P ⊆ T)
    (ok : check g fuel node (state (board 17 \ cover T) P)=true) :
    CornerSignatures.accepts (east T) (south T) (shared T)=true := by
  induction fuel generalizing node P with
  | zero => simp [check] at ok
  | succ fuel ih =>
    by_cases terminal : node=0
    · subst node
      change (if 0=0 then finish g (state (board 17 \ cover T) P) else _)=true at ok
      rw [if_pos rfl] at ok
      obtain ⟨full,accepted⟩ := Bool.and_eq_true_iff.mp ok
      have eq := full_eq inside disjoint touch
        (by simpa only [cert.core,beq_iff_eq] using full)
      subst P
      exact accepted
    · simp only [check,if_neg terminal] at ok
      split at ok
      next hp =>
        let p : Fin 289 := ⟨g.pivot node,hp⟩
        by_cases blocked : (state (board 17 \ cover T) P).occ.testBit (key (point p))=true
        · simp only [blocked,if_pos rfl,Bool.false_eq_true] at ok
        · have absent : point p∉board 17 \ cover T ∧ point p∉cover P := by
            constructor
            · intro h
              exact blocked ((real_occ inside (point p) (by have := (mem_board.mp (point_core p)).2; omega)).mpr (Or.inl h))
            · intro h
              exact blocked ((real_occ inside (point p) (by have := (mem_board.mp (point_core p)).2; omega)).mpr (Or.inr h))
          have occupied : point p∈cover T := by
            by_contra h
            exact absent.1 (Finset.mem_sdiff.mpr ⟨point_core p,h⟩)
          obtain ⟨t,ht,hit⟩ := Finset.mem_biUnion.mp occupied
          have fresh : t∉P := fun taken => absent.2 (Finset.mem_biUnion.mpr ⟨t,taken,hit⟩)
          have admissible := can_add inside disjoint ht fresh
          have opt : t∈options g p (state (board 17 \ cover T) P) := by
            apply List.mem_filter.mpr
            exact ⟨cert.nearby t p hit,by simp only [cert.tags,admissible,beq_self_eq_true]⟩
          obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp opt
          have entry : (t,j)∈(options g p (state (board 17 \ cover T) P)).zipIdx :=
            List.mk_mem_zipIdx_iff_getElem?.mpr hj
          rw [if_neg blocked] at ok
          have next := List.all_eq_true.mp ok (t,j) entry
          have sub : insert t P ⊆ T := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | h
            · exact ht
            · exact inside h
          apply ih (g.branch node j) (insert t P) sub
          simpa only [state_insert,cert.tags] using next
      next hp => simp at ok

end CapDP.CornerCover
