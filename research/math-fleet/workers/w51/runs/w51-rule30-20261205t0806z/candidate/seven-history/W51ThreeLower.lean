import W51ThreeWitness
import W51Word13Physical

/-! Interpret the finite witness pages directly in the singleton spacetime. -/

namespace W51.ThreePhysical

open W51.ThreeWitness W51.Gap16Packed.Spacetime W51.Word13

def History (s : Nat → Int → Bool) (w A : Nat) (c : Int) :=
  ∀ k, k<14 → s (A+k) c=w.testBit k

def read (s : Nat → Int → Bool) (t : Nat) (c : Int) : Nat :=
  (s t (c+1)).toNat+2*(s t (c+2)).toNat+4*(s t (c+3)).toNat

theorem witness (s : Nat → Int → Bool) (start : ∀ c, s 0 c=decide (c=0)) (update : Evolves s)
    (w : Nat) (b : Bool) (valid : Good w b) :
    ∃ (A : Nat) (c : Int), A+14≤3934 ∧ -2634≤c ∧ c≤2634 ∧
      History s w A c ∧ read s (A+14) c=color w b := by
  let A := age w b
  let J := index w b
  let c := (J : Int)-(A : Int)
  obtain ⟨top,l,r,h,last⟩ := valid
  change A+14≤3934 at top
  change A≤J+2634 at l
  change J≤A+2634 at r
  have bit (t j : Nat) (small : t≤3934) :
      (W51.ThreeRows.sample t).testBit j=s t ((j : Int)-(t : Int)) := by
    rw [W51.ThreeRows.correct t small,physical s start update]
  refine ⟨A,c,top,by dsimp [c]; omega,by dsimp [c]; omega,?_,?_⟩
  · intro k hk
    have z := h ⟨k,hk⟩
    change (W51.ThreeRows.sample (A+k)).testBit (J+k)=w.testBit k at z
    rw [bit _ _ (by omega),show ((J+k : Nat) : Int)-((A+k : Nat) : Int)=c by dsimp [c]; omega] at z
    exact z
  · change ((W51.ThreeRows.sample (A+14)).testBit (J+15)).toNat+
      2*((W51.ThreeRows.sample (A+14)).testBit (J+16)).toNat+
      4*((W51.ThreeRows.sample (A+14)).testBit (J+17)).toNat=color w b at last
    rw [bit _ _ top,bit _ _ top,bit _ _ top,
      show ((J+15 : Nat) : Int)-((A+14 : Nat) : Int)=c+1 by dsimp [c]; omega,
      show ((J+16 : Nat) : Int)-((A+14 : Nat) : Int)=c+2 by dsimp [c]; omega,
      show ((J+17 : Nat) : Int)-((A+14 : Nat) : Int)=c+3 by dsimp [c]; omega] at last
    exact last

/-- Coverage at time T means that every word outside the two universal
exceptions has produced two distinct eastern triples by T. -/
def CompleteAt (s : Nat → Int → Bool) (T : Nat) : Prop :=
  ∀ w, w<16384 → w≠12 → w≠8204 →
    ∃ (A B : Nat) (c d : Int), A+14≤T ∧ B+14≤T ∧ History s w A c ∧ History s w B d ∧
      read s (A+14) c≠read s (B+14) d

theorem coverage (s : Nat → Int → Bool) (start : ∀ c, s 0 c=decide (c=0)) (update : Evolves s)
    (checked : ∀ k, k<64 → Page k) (T : Nat) (after : 3934≤T) : CompleteAt s T := by
  intro w hw n0 n1
  have v := checked (w/256) (by omega) ⟨w%256,Nat.mod_lt _ (by decide)⟩
  change Good (256*(w/256)+w%256) false ∧ Good (256*(w/256)+w%256) true ∧
    (color (256*(w/256)+w%256) false=color (256*(w/256)+w%256) true →
      256*(w/256)+w%256=12 ∨ 256*(w/256)+w%256=8204) at v
  rw [Nat.div_add_mod] at v
  obtain ⟨a,c,la,_,_,ha,xa⟩ := witness s start update w false v.1
  obtain ⟨b,d,lb,_,_,hb,xb⟩ := witness s start update w true v.2.1
  refine ⟨a,b,c,d,by omega,by omega,ha,hb,?_⟩
  rw [xa,xb]
  exact fun h => (v.2.2 h).elim n0 n1

#print axioms History
#print axioms read
#print axioms witness
#print axioms CompleteAt
#print axioms coverage
end W51.ThreePhysical
