prelude
import FluxCore
import Init.Data.Nat.Lemmas

namespace Rule30Flux16

private theorem coefficient_table : ∀ i b : Fin 16,
    (base ((i.val+15)%16) b.val ^^ base i.val b.val)=
    (base i.val ((b.val+15)%16) ^^ base i.val ((b.val+14)%16)) := by
  decide +kernel

theorem adjacent (a t s : Nat) :
    (coeff a t (s+15) ^^ coeff a t s)=(coeff (a+1) t s ^^ coeff (a+2) t s) := by
  have h:=coefficient_table ⟨coord t s,Nat.mod_lt _ (by decide)⟩
    ⟨coord a t,Nat.mod_lt _ (by decide)⟩
  have c0 : ∀ x y : Fin 16, coord x.val (y.val+15)=(coord x.val y.val+15)%16 := by decide +kernel
  have c1 : ∀ x y : Fin 16, coord (x.val+1) y.val=(coord x.val y.val+15)%16 := by decide +kernel
  have c2 : ∀ x y : Fin 16, coord (x.val+2) y.val=(coord x.val y.val+14)%16 := by decide +kernel
  let norm (n : Nat) : Fin 16 := ⟨n%16,Nat.mod_lt _ (by decide)⟩
  have e0 : coord t (s+15)=(coord t s+15)%16 := by
    simpa only [norm,coord,Nat.mod_mod,Nat.mod_add_mod] using c0 (norm t) (norm s)
  have e1 : coord (a+1) t=(coord a t+15)%16 := by
    simpa only [norm,coord,Nat.mod_mod,Nat.mod_add_mod] using c1 (norm a) (norm t)
  have e2 : coord (a+2) t=(coord a t+14)%16 := by
    simpa only [norm,coord,Nat.mod_mod,Nat.mod_add_mod] using c2 (norm a) (norm t)
  unfold coeff
  rw [e0,e1,e2]
  exact h

theorem diff_mask (a : Nat) (w : Word) (t : Nat) :
    mask a (diff w) t=(mask (a+1) w t ^^ mask (a+2) w t) := by
  let f : Word := fun s=>w (s%16) && coeff a t (s+15)
  let g : Word := fun s=>w (s%16) && coeff a t s
  have shift (s : Nat) : (diff w (s%16) && coeff a t s)=(f (s+1) ^^ g s) := by
    dsimp [f,g,diff]
    rw [Nat.mod_add_mod,Nat.mod_mod,distr]
    have c:coeff a t (s+1+15)=coeff a t s := by
      unfold coeff coord; rw [show (s+1+15)%16=s%16 from Nat.add_mod_right s 16]
    rw [c]
  have fg (s : Nat) : (f s ^^ g s)=
      ((w (s%16) && coeff (a+1) t s) ^^ (w (s%16) && coeff (a+2) t s)) := by
    dsimp [f,g]
    rw [←distr',adjacent,distr']
  have eq : f 16=f 0 := by rfl
  have rolled : sum (fun s=>f (s+1)) 16=sum f 16 := by
    rw [roll,eq,Bool.xor_self,Bool.xor_false]
  unfold mask
  rw [show (fun s=>diff w (s%16) && coeff a t s) = (fun s=>f (s+1) ^^ g s) from funext shift,
    sum_add,rolled,←sum_add,show (fun s=>f s ^^ g s)=
      (fun s=>(w (s%16) && coeff (a+1) t s) ^^ (w (s%16) && coeff (a+2) t s)) from funext fg,
    sum_add]

/-- The two zero masks evaluated using absolute rather than relative source phases. -/
theorem deep_zero (t : Fin 16) :
    ((mask 53452 (Nat.testBit 52512) t ^^ mask 53452 (Nat.testBit 27638) t) ^^
      mask 53453 (Nat.testBit 27638) t)=false := by revert t; decide +kernel

theorem right_zero (t : Fin 16) :
    ((mask 5 (Nat.testBit 52428) t ^^ mask 5 (Nat.testBit 46260) t) ^^
      mask 6 (Nat.testBit 46260) t)=false := by revert t; decide +kernel

end Rule30Flux16
#print axioms Rule30Flux16.linear
#print axioms Rule30Flux16.adjacent
#print axioms Rule30Flux16.diff_mask
#print axioms Rule30Flux16.deep_zero
#print axioms Rule30Flux16.right_zero
