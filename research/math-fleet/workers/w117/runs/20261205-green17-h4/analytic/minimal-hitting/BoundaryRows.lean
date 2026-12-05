import FirstRedRay
import PrivateOriginal

/-! Both outermost red sites in a minimal original coloring select a canonical arithmetic progression. -/
namespace Green17Private

def HasBoundaryRow (r : Nat → Bool) (p d : Nat) : Prop :=
  p<17 ∧ 0<d ∧ d≤17 ∧ p%d+16*d<278 ∧ r p=true ∧
    (∀ i : Nat, i<p → r i=false) ∧
    (∃ k : Nat, k<17 ∧ p%d+k*d=p) ∧
    ∀ j : Nat, j<17 → p%d+j*d≠p → r (p%d+j*d)=false

theorem boundary_row (r : Nat → Bool) (hits : Hits r)
    (priv : ∀ i : Nat, i<278 → r i=true → PrivateRow r i) :
    ∃ p d : Nat, HasBoundaryRow r p d := by
  classical
  have existsRed : ∃ n : Nat, n<17 ∧ r n=true := by
    obtain ⟨k,lim,yes⟩ := hits 0 1 (by decide) (by decide)
    exact ⟨k,lim,by simpa only [Nat.zero_add,Nat.mul_one] using yes⟩
  let p := Nat.find existsRed
  obtain ⟨small,red⟩ := Nat.find_spec existsRed
  have earlier : ∀ i : Nat, i<p → r i=false := by
    intro i hi
    cases e : r i with
    | false => rfl
    | true => exact (Nat.find_min existsRed hi ⟨by omega,e⟩).elim
  have pp : PrivateRow r p := priv p (by dsimp [p]; omega) red
  obtain ⟨d,dp,bd,room,member,blues⟩ := first_red_row r p (by dsimp [p]; omega) earlier pp
  exact ⟨p,d,small,dp,bd,room,red,earlier,member,blues⟩

def reverse278 (r : Nat → Bool) (x : Nat) : Bool := r (277-x)

theorem mirrored_progression {a d k : Nat} (room : a+16*d<278) (lim : k≤16) :
    277-(a+k*d)=(277-(a+16*d))+(16-k)*d := by
  have prod := Nat.mul_le_mul_right d lim
  have sub := Nat.sub_mul 16 k d
  omega

theorem reverse_hits (r : Nat → Bool) (hits : Hits r) : Hits (reverse278 r) := by
  intro a d dp room
  let b := 277-(a+16*d)
  have ends : b+16*d<278 := by dsimp [b]; omega
  obtain ⟨j,lim,red⟩ := hits b d dp ends
  refine ⟨16-j,by omega,?_⟩
  change r (277-(a+(16-j)*d))=true
  rw [mirrored_progression room (by omega),show 16-(16-j)=j by omega]
  exact red

theorem reverse_private (r : Nat → Bool) (i : Nat) (lim : i<278)
    (priv : PrivateRow r (277-i)) : PrivateRow (reverse278 r) i := by
  obtain ⟨a,d,dp,room,⟨j,lj,atp⟩,uniqueRed⟩ := priv
  let b := 277-(a+16*d)
  have ends : b+16*d<278 := by dsimp [b]; omega
  have base : 277-(b+16*d)=a := by dsimp [b]; omega
  have back (k : Nat) (hk : k≤16) : 277-(b+k*d)=a+(16-k)*d := by
    rw [mirrored_progression ends hk,base]
  refine ⟨b,d,dp,ends,⟨16-j,by omega,?_⟩,?_⟩
  · have e := mirrored_progression room (show j≤16 by omega)
    change b+(16-j)*d=i
    dsimp [b]
    omega
  · intro k lk red
    change r (277-(b+k*d))=true at red
    rw [back k (by omega)] at red
    have eqn := uniqueRed (16-k) (by omega) red
    have e := back k (by omega)
    have right := Nat.mul_le_mul_right d (show k≤16 by omega)
    omega
end Green17Private

namespace Green17ThinCanonical
open Green17Private Green17Dyadic

def H4BoundaryRows : Prop :=
  ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
    16≤(redPoints r).card → (redPoints r).card≤140 →
    r (Fin.ofNat 278 277)=false → r (Fin.ofNat 278 276)=false →
    (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) →
    (∃ p d q e : Nat, 2≤q ∧ HasBoundaryRow (extend139 r) p d ∧
      HasBoundaryRow (reverse278 (extend139 r)) q e) → Conclusion r

theorem h4_iff_boundary_rows : OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔ H4BoundaryRows := by
  constructor
  · intro h r hr hb lower upper ending penult tail _
    exact h r hr hb lower upper ending penult tail
  · intro h
    apply (h4_iff_private_progressions (fun _ => false)).mpr
    intro r hr hb lower upper ending penult tail allprivate
    let f := extend139 r
    have hits : Hits f := (original139 r hr hb).hit
    have essential (i : Nat) (room : i<278) (red : f i=true) : PrivateRow f i := by
      let v : Fin 278 := ⟨i,room⟩
      have vv : Fin.ofNat 278 i=v := Fin.ext (Nat.mod_eq_of_lt room)
      have vvred : r v=true := by simpa only [f,extend139,vv] using red
      exact allprivate v rfl vvred
    obtain ⟨p,d,left⟩ := boundary_row f hits essential
    have mirror (i : Nat) (room : i<278) (red : reverse278 f i=true) : PrivateRow (reverse278 f) i :=
      reverse_private f i room (essential (277-i) (by omega) red)
    obtain ⟨q,e,right⟩ := boundary_row (reverse278 f) (reverse_hits f hits) mirror
    have toward : 2≤q := by
      have red := right.2.2.2.2.1
      change r (Fin.ofNat 278 (277-q))=true at red
      by_contra bad
      have eqn : q=0 ∨ q=1 := by omega
      rcases eqn with hq|hq
      · subst q; simp only [Nat.sub_zero] at red; rw [ending] at red; contradiction
      · subst q; change r (Fin.ofNat 278 276)=true at red; rw [penult] at red; contradiction
    exact h r hr hb lower upper ending penult tail ⟨p,d,q,e,toward,left,right⟩

#print axioms Green17Private.boundary_row
#print axioms Green17Private.reverse_private
#print axioms h4_iff_boundary_rows
end Green17ThinCanonical
