import W34HallInduction

/-!
# The two canonical annihilator factors for a coprime group order

If the order is u*v with u and v coprime, the subgroups killed by u and v
form an internal direct sum. Cauchy's theorem identifies their cardinalities.
-/

namespace W34HallProduct

open W34HallInduction

def torsion (G : Type*) [AddCommGroup G] (u : ℕ) : AddSubgroup G where
  carrier := {x | u • x = 0}
  zero_mem' := smul_zero _
  add_mem' := by intro a b ha hb; change u • (a+b)=0; rw [smul_add,ha,hb,zero_add]
  neg_mem' := by intro a ha; change u • (-a)=0; rw [smul_neg,ha,neg_zero]

def join (G : Type*) [AddCommGroup G] (u v : ℕ) :
    (torsion G u × torsion G v) →+ G where
  toFun := fun ab => ab.1.1 + ab.2.1
  map_zero' := zero_add _
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    change ((a:G)+(c:G))+((b:G)+(d:G))=((a:G)+(b:G))+((c:G)+(d:G))
    abel

theorem zero_of_coprime_annihilators {G : Type*} [AddCommGroup G] {x : G}
    {u v : ℕ} (hc : u.Coprime v) (hu : u • x = 0) (hv : v • x = 0) : x=0 := by
  have h := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hu)
    (addOrderOf_dvd_of_nsmul_eq_zero hv)
  rw [show Nat.gcd u v = 1 from hc] at h
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp h)

theorem join_injective {G : Type*} [AddCommGroup G] {u v : ℕ} (hc : u.Coprime v) :
    Function.Injective (join G u v) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  change (a:G)+(b:G)=(c:G)+(d:G) at he
  have hsub : (a:G)-(c:G)=(d:G)-(b:G) := by
    rw [sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm (d:G) (c:G)] using he
  have h1 : u • ((a:G)-(c:G))=0 := by rw [smul_sub,a.property,c.property,sub_self]
  have h2 : v • ((a:G)-(c:G))=0 := by rw [hsub,smul_sub,d.property,b.property,sub_self]
  have ha : (a:G)=(c:G) := sub_eq_zero.mp (zero_of_coprime_annihilators hc h1 h2)
  rw [ha] at he
  exact Prod.ext (Subtype.ext ha) (Subtype.ext (add_left_cancel he))

theorem join_surjective {G : Type*} [AddCommGroup G] [Fintype G] {u v : ℕ}
    (hc : u.Coprime v) (hcard : Fintype.card G = u*v) : Function.Surjective (join G u v) := by
  intro x
  have hx : (u*v) • x = 0 := by rw [← hcard, card_nsmul_eq_zero]
  obtain ⟨a,b,hab,ha,hb⟩ := split_coprime_annihilator hc hx
  exact ⟨(⟨a,ha⟩,⟨b,hb⟩),hab⟩

noncomputable def equiv (G : Type*) [AddCommGroup G] [Fintype G] {u v : ℕ}
    (hc : u.Coprime v) (hcard : Fintype.card G = u*v) : G ≃+ torsion G u × torsion G v :=
  (AddEquiv.ofBijective (join G u v) ⟨join_injective hc,join_surjective hc hcard⟩).symm

theorem coprime_card (G : Type*) [AddCommGroup G] [Finite G] {u v : ℕ} (hc : u.Coprime v) :
    (Nat.card (torsion G u)).Coprime v := by
  apply Nat.coprime_of_dvd'
  intro p hp hpa hpv
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' (G := torsion G u) p hpa
  have hx0 : u • x=0 := Subtype.ext x.property
  have hpu := addOrderOf_dvd_of_nsmul_eq_zero hx0
  rw [hx] at hpu
  simpa only [show Nat.gcd u v = 1 from hc] using Nat.dvd_gcd hpu hpv

theorem factor_cards (G : Type*) [AddCommGroup G] [Fintype G] {u v : ℕ}
    (hc : u.Coprime v) (hcard : Fintype.card G = u*v) :
    Nat.card (torsion G u) = u ∧ Nat.card (torsion G v) = v := by
  classical
  let a := Nat.card (torsion G u)
  let b := Nat.card (torsion G v)
  have hprod : a*b = u*v := by
    have h := Nat.card_congr (equiv G hc hcard).toEquiv
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := G), hcard] at h
    exact h.symm
  have hu : 0<u := by
    by_contra! hz
    have : u=0 := by omega
    rw [this,zero_mul] at hcard
    exact Fintype.card_ne_zero hcard
  have hv : 0<v := by
    by_contra! hz
    have : v=0 := by omega
    rw [this,mul_zero] at hcard
    exact Fintype.card_ne_zero hcard
  have hau : a ∣ u := (coprime_card G hc).dvd_of_dvd_mul_right
    (show a ∣ u*v by rw [← hprod]; exact dvd_mul_right _ _)
  have hbv : b ∣ v := (coprime_card G hc.symm).dvd_of_dvd_mul_left
    (show b ∣ u*v by rw [← hprod]; exact dvd_mul_left _ _)
  have hle1 := Nat.le_of_dvd hu hau
  have hle2 := Nat.le_of_dvd hv hbv
  have ha : a=u := by
    by_contra hn
    have hl : a*b < u*v := lt_of_le_of_lt (Nat.mul_le_mul_left a hle2)
      (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hle1 hn) hv)
    exact hl.ne hprod
  have hb : b=v := Nat.eq_of_mul_eq_mul_left hu (ha ▸ hprod)
  exact ⟨ha,hb⟩

end W34HallProduct
