import Private17
import Dyadic
import OMAReductions.R_Green14_W_3_17_R1_H1_R1

/-! Protected-site minimality checked directly against the registered H4 statement. -/
namespace Green17ThinCanonical
open Green17Private Green17Dyadic

def extend139 (r : Fin 278 → Bool) (j : Nat) := r (Fin.ofNat 278 j)

def Conclusion (r : Fin 278 → Bool) : Prop :=
  ∃ d : Fin 140, 0<d.val ∧ ∀ t : Fin 2, r (Fin.ofNat 278 (278-(2-t.val)*d.val))=true

theorem original139 (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    Green17Embed12.Coloring (extend139 r) where
  free a d pos room x y z := by
    apply hr ⟨a,by omega⟩ ⟨d,by omega⟩ pos room
    intro t
    change r (Fin.ofNat 278 (a+t.val*d))=true
    have ht : t.val=0 ∨ t.val=1 ∨ t.val=2 := by omega
    rcases ht with h|h|h
    · simpa [h,extend139] using x
    · simpa [h,extend139] using y
    · simpa [h,extend139] using z
  hit a d pos room := by
    apply Classical.byContradiction
    intro miss
    apply hb ⟨a,by omega⟩ ⟨d,by omega⟩ pos room
    intro t
    change r (Fin.ofNat 278 (a+t.val*d))=false
    cases b : r (Fin.ofNat 278 (a+t.val*d)) with
    | false => rfl
    | true => exact (miss ⟨t.val,t.isLt,b⟩).elim

theorem thin_finite (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (pinnedSite : Nat → Bool) :
    ∃ q : Fin 278 → Bool, (∀ i, q i=true → r i=true) ∧ RedFree q ∧ BlueFree q ∧
      (∀ i : Fin 278, pinnedSite i.val=true → q i=r i) ∧
      (∀ i : Fin 278, pinnedSite i.val=false → q i=true → PrivateRow (extend139 q) i.val) := by
  have orig := original139 r hr hb
  obtain ⟨s,sub,model,pins,privateRows⟩ :=
    original_with_pins (extend139 r) ⟨orig.free,orig.hit⟩ pinnedSite
  let q : Fin 278 → Bool := fun i => s i.val
  have val (n : Nat) (lim : n<278) : extend139 q n=s n := by
    change s (n%278)=s n
    rw [Nat.mod_eq_of_lt lim]
  have same (i : Fin 278) : Fin.ofNat 278 i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have below (i : Fin 278) (ri : q i=true) : r i=true := by
    have h := sub i.val ri
    change r (Fin.ofNat 278 i.val)=true at h
    simpa only [same] using h
  refine ⟨q,below,?_,?_,?_,?_⟩
  · intro a d pos room red
    exact hr a d pos room (fun j => below _ (red j))
  · intro a d pos room blue
    obtain ⟨k,hk,red⟩ := model.hit a.val d.val pos room
    have bound := Nat.mul_le_mul_right d.val (show k≤16 by omega)
    have miss := blue ⟨k,hk⟩
    change extend139 q (a.val+k*d.val)=false at miss
    rw [val _ (by omega),red] at miss
    contradiction
  · intro i pinned
    have h := pins i.val pinned
    change s i.val=r (Fin.ofNat 278 i.val) at h
    simpa only [same] using h
  · intro i allow red
    obtain ⟨a,d,pos,room,member,uniqueRed⟩ := privateRows i.val i.isLt allow red
    refine ⟨a,d,pos,room,member,?_⟩
    intro j hj selected
    have bound := Nat.mul_le_mul_right d (show j≤16 by omega)
    rw [val _ (by omega)] at selected
    exact uniqueRed j hj selected

theorem tail_for_private (q : Fin 278 → Bool) (hr : RedFree q) (hb : BlueFree q)
    (last : q (Fin.ofNat 278 277)=false) (penult : q (Fin.ofNat 278 276)=false) :
    ∃ k : Nat, 261≤k ∧ k≤275 ∧ q (Fin.ofNat 278 k)=true := by
  have m := original139 q hr hb
  obtain ⟨j,lim,red⟩ := m.hit 261 1 (by decide) (by decide)
  simp only [extend139,Nat.mul_one] at red
  have e0 : 261+j≠276 := by intro eqn; rw [eqn,penult] at red; contradiction
  have e1 : 261+j≠277 := by intro eqn; rw [eqn,last] at red; contradiction
  exact ⟨261+j,by omega,by omega,red⟩

def H4Private (pinnedSite : Nat → Bool) : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    16≤(redPoints r).card → (redPoints r).card≤140 →
    r (Fin.ofNat 278 277)=false → r (Fin.ofNat 278 276)=false →
    (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) →
    (∀ i : Fin 278, pinnedSite i.val=false → r i=true → PrivateRow (extend139 r) i.val) →
    Conclusion r

theorem h4_iff_private_progressions (pinnedSite : Nat → Bool) :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4Private pinnedSite := by
  constructor
  · intro h r hr hb lo hi last penult tail _
    exact h r hr hb lo hi last penult tail
  · intro h r hr hb _ high last penult _
    obtain ⟨q,sub,qred,qblue,_,privateRows⟩ := thin_finite r hr hb pinnedSite
    have blue_stays (i : Fin 278) (old : r i=false) : q i=false := by
      cases value : q i with
      | false => rfl
      | true =>
        have bad := sub i value
        rw [old] at bad
        contradiction
    have ending := blue_stays _ last
    have before := blue_stays _ penult
    have subcard : (redPoints q).card≤(redPoints r).card := by
      apply Finset.card_le_card
      intro i membership
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub i (Finset.mem_filter.mp membership).2⟩
    have low := Green17Dyadic.at_least_seventeen q qred qblue
    obtain ⟨d,dp,both⟩ := h q qred qblue (by omega) (Nat.le_trans subcard high) ending before
      (tail_for_private q qred qblue ending before) privateRows
    exact ⟨d,dp,fun t => sub _ (both t)⟩

#print axioms thin_finite
#print axioms h4_iff_private_progressions
end Green17ThinCanonical
