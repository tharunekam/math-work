import Init

/-! Integer identities used to transfer a two-square pair bound to the
progression that realizes least second root 250. -/
namespace SunNormSequence

def InSequence (A : Nat → Prop) (D Q r a : Nat) : Prop :=
  ∃ k : Nat, 0<k ∧ a=D*k ∧ A (r+Q*k)

/-- For two elements a and a+d of the rescaled progression, d must be a
multiple of D and the underlying elements of A differ by exactly Q*(d/D). -/
theorem shift {A : Nat → Prop} {D Q r a d : Nat} (hd : 0<D)
    (left : InSequence A D Q r a) (right : InSequence A D Q r (a+d)) :
    ∃ k t, 0<k ∧ a=D*k ∧ d=D*t ∧
      A (r+Q*k) ∧ A ((r+Q*k)+Q*t) := by
  obtain ⟨k,hk,ha,hx⟩ := left
  obtain ⟨l,_,hl,hy⟩ := right
  have kl : k≤l := by
    exact Nat.le_of_mul_le_mul_left (show D*k≤D*l by omega) hd
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le kl
  rw [Nat.mul_add] at hl hy
  refine ⟨k,t,hk,ha,by omega,hx,?_⟩
  simpa only [Nat.add_assoc] using hy

/-- At the actual ratio Q/D=9/2, the pair shift is the integer 9*(d/2). -/
theorem shift_nine_halves {A : Nat → Prop} {D Q r a d : Nat} (hd : 0<D)
    (evenD : 2 ∣ D) (ratio : 2*Q=9*D)
    (left : InSequence A D Q r a) (right : InSequence A D Q r (a+d)) :
    D ∣ d ∧ ∃ k, a=D*k ∧ A (r+Q*k) ∧ A ((r+Q*k)+9*(d/2)) := by
  obtain ⟨k,t,_,ha,st,hx,hy⟩ := shift hd left right
  have dbl : 2*(Q*t)=9*d := by rw [← Nat.mul_assoc,ratio,st,Nat.mul_assoc]
  have dv : 2 ∣ d := Nat.dvd_trans evenD ⟨t,st⟩
  obtain ⟨w,hw⟩ := dv
  have size : Q*t=9*(d/2) := by omega
  exact ⟨⟨t,st⟩,k,ha,hx,size ▸ hy⟩

/-- No pair survives a shift outside the rescaling lattice. -/
theorem missing {A : Nat → Prop} {D Q r d : Nat} (hd : 0<D) (off : ¬D ∣ d) (a : Nat) :
    ¬(InSequence A D Q r a ∧ InSequence A D Q r (a+d)) := by
  rintro ⟨h1,h2⟩
  obtain ⟨_,t,_,_,st,_,_⟩ := shift hd h1 h2
  exact off ⟨t,st⟩

/-- The change of coordinates is injective on the starting indices of the
pairs, so the arithmetic shift bound carries over without a multiplicity loss. -/
theorem injective_coordinate {Q r i j : Nat} (hq : 0<Q)
    (equal : r+Q*i=r+Q*j) : i=j :=
  Nat.mul_left_cancel hq (Nat.add_left_cancel equal)

end SunNormSequence
