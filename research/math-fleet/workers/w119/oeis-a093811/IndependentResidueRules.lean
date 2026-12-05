prelude
import Init.Omega
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Mod

namespace A093811.ResidualCertificate

/-- A certified factor g of q and m proves that any attainable residue is a
multiple of g. This removes incompatible cofactor residues without searches. -/
theorem modular_factor {q m a r g u v : Nat} (hq : q=g*u) (hm : m=g*v)
    (h : q*a%m=r) : r=g*((u*a)%v) := by
  rw [←h,hq,hm,Nat.mul_assoc,Nat.mul_mod_mul_left]

/-- A modular inverse reduces all possible suffix digits at once to one
arithmetic progression. The data g,u,v and inverse can be computed outside
the kernel and are checked by their ordinary integer identities. -/
theorem modular_inverse_rule {q m a r g u v w inv : Nat}
    (hq : q=g*u) (hm : m=g*v) (hr : r=g*w) (hg : 0<g)
    (hi : (inv*u)%v=1%v) (h : q*a%m=r) : a%v=(inv*w)%v := by
  have e := modular_factor hq hm h
  rw [hr] at e
  have eq : (u*a)%v=w := (Nat.eq_of_mul_eq_mul_left hg e).symm
  calc
    a%v = ((1%v)*(a%v))%v := by rw [←Nat.mul_mod,Nat.one_mul]
    _ = (((inv*u)%v)*(a%v))%v := by rw [hi]
    _ = ((inv*u)*a)%v := (Nat.mul_mod ..).symm
    _ = (inv*(u*a))%v := by rw [Nat.mul_assoc]
    _ = ((inv%v)*w)%v := by rw [Nat.mul_mod inv (u*a),eq]
    _ = (inv*w)%v := by rw [Nat.mod_mul_mod]

/-- A product accumulated over a fixed width, including compulsory zero
digits on the left if the suffix itself has fewer than s normal digits. -/
def padded : Nat → Nat → Nat
  | 0,_ => 1
  | s+1,a => (a%10)*padded s (a/10)

def progressionMaximum (s base stride : Nat) : Nat → Nat
  | 0 => 0
  | count+1 => max (progressionMaximum s base stride count)
      (padded s (base+stride*count))

theorem progression_dominates {s base stride a count : Nat} (stridepos : 0<stride)
    (rep : a%stride=base) (bound : a<stride*count) :
    padded s a ≤ progressionMaximum s base stride count := by
  have ksmall : a/stride < count :=
    (Nat.div_lt_iff_lt_mul stridepos).mpr (by simpa only [Nat.mul_comm stride] using bound)
  have e : base + stride*(a/stride)=a := by rw [←rep,Nat.mod_add_div]
  let k := a/stride
  have row : ∀ N, k<N → padded s (base+stride*k) ≤ progressionMaximum s base stride N := by
    intro N
    induction N with
    | zero =>
      intro h
      exact False.elim (Nat.not_lt_zero k h)
    | succ N ih =>
      intro h
      by_cases eq : k=N
      · rw [eq,progressionMaximum]
        exact Nat.le_max_right _ _
      · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)
  have proof := row count ksmall
  simpa only [k,e] using proof

#print axioms modular_factor
#print axioms modular_inverse_rule
#print axioms progression_dominates

structure Row where
  g : Nat
  inverse : Nat
  upper : Nat
deriving Inhabited

def verifiedRow (q r : Nat) (c : Row) : Prop :=
  0<c.g ∧ 0<1000/c.g ∧ q=c.g*(q/c.g) ∧ 1000=c.g*(1000/c.g) ∧
  (c.inverse*(q/c.g))%(1000/c.g)=1%(1000/c.g) ∧
  (r%c.g=0 → progressionMaximum 3 ((c.inverse*(r/c.g))%(1000/c.g))
    (1000/c.g) c.g ≤ c.upper)

instance (q r : Nat) (c : Row) : Decidable (verifiedRow q r c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

theorem rowSound {q r a : Nat} {c : Row} (check : verifiedRow q r c)
    (low : a<1000) (cong : q*a%1000=r) : padded 3 a≤c.upper := by
  obtain ⟨hg,hv,hq,hm,inv,bound⟩ := check
  have fac := modular_factor hq hm cong
  have dvd : c.g ∣ r := ⟨_,fac⟩
  have repr : r=c.g*(r/c.g) := (Nat.mul_div_cancel' dvd).symm
  have cls := modular_inverse_rule hq hm repr hg inv cong
  have low' : a<(1000/c.g)*c.g := by rw [Nat.mul_comm,←hm];exact low
  exact Nat.le_trans (progression_dominates (s:=3) hv cls low')
    (bound (Nat.mod_eq_zero_of_dvd dvd))

#print axioms rowSound
end A093811.ResidualCertificate
