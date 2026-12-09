import ThreeTameTorsion

namespace BealCM

private theorem zero_of_two_annihilators {A : Type*} [AddCommGroup A] (x : A)
    (m n : ℕ) (h : m.Coprime n) (hm : m • x=0) (hn : n • x=0) : x=0 := by
  have hd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hm)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn)
  rw [h.gcd_eq_one] at hd
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

/-- The wild group element has order dividing three on actual points, not
only on their x-coordinates. -/
theorem three_translate_cube {k : Type*} [Field k] [CharP k 3] [DecidableEq k]
    (a b : k) (ha : a≠0) (hb : b^3+a*b=0) (P : (threeAffine a).Point) :
    let T := threeTranslateHom a b ha hb
    T (T (T P))=P := by
  have h₃ : (3:k)=0 := CharP.cast_eq_zero k 3
  cases P with
  | zero => rfl
  | some x y h =>
    have hx : x+b+b+b=x := by linear_combination b*h₃
    simp [threeTranslateHom,threeTranslatePoint,hx]

/-- The norm 1+T+T² sends any lift to a T-fixed point, so fixed-freeness
descends through an arbitrary surjective equivariant quotient on torsion of
order prime to three. No assumption about a second conjugate or a choice of
basis is involved. -/
theorem wild_fixed_free_quotient {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (T : U →+ U) (S : V →+ V) (P : U →+ V) (hs : Function.Surjective P)
    (he : ∀ x, P (T x)=S (P x)) (hcube : ∀ x, T (T (T x))=x)
    (hfix : ∀ x, T x=x → x=0) (N : ℕ) (hN : Nat.Coprime 3 N)
    (v : V) (hn : N • v=0) (hv : S v=v) : v=0 := by
  obtain ⟨x,hx⟩ := hs v
  let sum := x+T x+T (T x)
  have hts : T sum=sum := by simp [sum,map_add,hcube,add_comm,add_left_comm,add_assoc]
  have hzero := congrArg P (hfix sum hts)
  change P (x+T x+T (T x))=P 0 at hzero
  simp only [map_add,he,hx,hv,map_zero] at hzero
  apply zero_of_two_annihilators v 3 N hN _ hn
  simpa [three_nsmul,add_assoc] using hzero

/-- The square-negation relation persists on every equivariant quotient.
In odd characteristic this eliminates all fixed vectors of odd order. -/
theorem tame_square_neg_quotient {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (T : U → U) (S : V → V) (P : U →+ V) (hs : Function.Surjective P)
    (he : ∀ x, P (T x)=S (P x)) (hsq : ∀ x, T (T x)= -x)
    (N : ℕ) (hN : Odd N) (v : V) (hn : N • v=0) (hv : S v=v) : v=0 := by
  obtain ⟨x,hx⟩ := hs v
  have h : v= -v := by
    calc
      v = S (S v) := by rw [hv,hv]
      _ = P (T (T x)) := by rw [he,he,hx]
      _ = -v := by rw [hsq,map_neg,hx]
  apply zero_of_two_annihilators v 2 N hN.coprime_two_left _ hn
  rw [two_nsmul]
  exact eq_neg_iff_add_eq_zero.mp h

/-- The wild conclusion directly for a quotient of the actual elliptic
point group of a stable component. -/
theorem three_wild_component_quotient {k V : Type*} [Field k] [CharP k 3] [DecidableEq k]
    [AddCommGroup V] (a b : k) (ha : a≠0) (hb : b^3+a*b=0) (hb₀ : b≠0)
    (S : V →+ V) (P : (threeAffine a).Point →+ V) (hs : Function.Surjective P)
    (he : ∀ x, P (threeTranslateHom a b ha hb x)=S (P x))
    (N : ℕ) (hN : Nat.Coprime 3 N) (v : V) (hn : N • v=0) (hv : S v=v) : v=0 :=
  wild_fixed_free_quotient _ S P hs he (three_translate_cube a b ha hb)
    (fun x => (three_translate_fixed_iff a b ha hb hb₀ x).mp) N hN v hn hv

#print axioms three_translate_cube
#print axioms wild_fixed_free_quotient
#print axioms tame_square_neg_quotient
#print axioms three_wild_component_quotient
end BealCM
