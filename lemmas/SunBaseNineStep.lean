import lemmas.PrimitiveOrderStep
import lemmas.PrimitiveBinaryNorm
import lemmas.PrimitiveFinite

/-!
A binary norm carries congruences between two powers of 9 through an
inert prime. The old and new exponents may occur in either order.
-/

namespace SunBaseNine
open PrimitiveSelector

private theorem cancelResidue {a z m : Nat} (h : (a+z)%m=a%m) : m ∣ z := by
  obtain ⟨i,j,he⟩ := Nat.mod_eq_mod_iff.mp h
  have hz : z%m=0%m := Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩
  exact Nat.dvd_of_mod_eq_zero (by simpa using hz)

private theorem addMultiple {a z m : Nat} (hd : m ∣ z) : (a+z)%m=a%m := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]

private theorem stripOffset {C U V z m : Nat} (h : (C+U+z)%m=(C+V)%m) :
    (U+z)%m=V%m := by
  obtain ⟨i,j,he⟩ := Nat.mod_eq_mod_iff.mp h
  exact Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩

private theorem reduceMod {a b m k : Nat} (level : k ∣ m) (h : a%m=b%m) : a%k=b%k := by
  rw [← Nat.mod_mod_of_dvd a level, ← Nat.mod_mod_of_dvd b level, h]

private theorem normTransfer {U V z m t : Nat} (target : (U+z)%m=V%m) (level : t∣m) :
    U%t=V%t ↔ t∣z := by
  have hn := reduceMod level target
  constructor
  · intro h
    exact cancelResidue (hn.trans h.symm)
  · intro h
    exact (addMultiple h).symm.trans hn

private theorem powerGap {m g L e : Nat} (hg : 0<g) (unit : m.Coprime g) :
    g^(L+e)%m=g^L%m ↔ m∣g^e-1 := by
  have pos : 0<g^e := Nat.pow_pos hg
  have pred : 1+(g^e-1)=g^e := by omega
  have he : g^(L+e)=g^L+g^L*(g^e-1) := by
    calc
      g^(L+e)=g^L*g^e := Nat.pow_add ..
      _ = g^L*(1+(g^e-1)) := congrArg _ pred.symm
      _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  rw [he]
  constructor
  · intro h
    exact (unit.pow_right L).dvd_of_dvd_mul_left (cancelResidue h)
  · intro h
    exact addMultiple (Nat.dvd_trans h (Nat.dvd_mul_left _ _))

private theorem orderedUpdate {q v w u k L t : Nat} (hq : 1<q)
    (unit : q.Coprime 9) (unitu : q.gcd u = 1) (unitw : q.Coprime w)
    (base : 9^v = 1+q^(2*k+1)*u)
    (gate : 9^(L+(v*w)*t)%q^(2*k+1)=9^L%q^(2*k+1) →
      9^(L+(v*w)*t)%q^(2*k+2)=9^L%q^(2*k+2)) : q∣t := by
  apply Decidable.byContradiction
  intro hn
  have no : ¬ q∣w*t := fun h => hn (unitw.dvd_of_dvd_mul_left h)
  have ex := exactPowerStep (s:=2*k+1) hq (by omega) unitu no
  have hb : (1+q^(2*k+1)*u)^(w*t) = 9^((v*w)*t) := by
    rw [← base, ← Nat.pow_mul, Nat.mul_assoc]
  rw [hb] at ex
  have e0 := (powerGap (L:=L) (by decide : 0<9) (unit.pow_left (2*k+1))).mpr ex.1
  have e1 := (powerGap (by decide : 0<9) (unit.pow_left (2*k+2))).mp (gate e0)
  exact ex.2 e1

/-- Matching an anchor H modulo B forces matching H modulo B*q, provided
the valuation of 9^v−1 is odd, v divides B and the indicated cofactors
are units. The offset C is arbitrary. -/
theorem retarget {n C q v B H b x y k u : Nat} (hq : 1<q)
    (coords : ∀ i j : Nat, q∣i^2+j^2 → q∣i ∧ q∣j)
    (unit : q.Coprime 9) (unitu : q.gcd u=1) (unitB : q.Coprime B)
    (base : 9^v=1+q^(2*k+1)*u) (hv : v∣B)
    (anchor : n%q^(2*k+2)=(C+9^H)%q^(2*k+2))
    (repr : n=C+9^b+x^2+y^2) (old : b%B=H%B) : b%(B*q)=H%(B*q) := by
  obtain ⟨w,rfl⟩ := hv
  have norm : (9^b+(x^2+y^2))%q^(2*k+2)=9^H%q^(2*k+2) := by
    apply stripOffset (C:=C)
    simpa only [repr, Nat.add_assoc] using anchor
  have nested : q^(2*k+1)∣q^(2*k+2) := Nat.dvd_mul_right .. 
  have gate : 9^b%q^(2*k+1)=9^H%q^(2*k+1) → 9^b%q^(2*k+2)=9^H%q^(2*k+2) := by
    intro h
    exact (normTransfer norm (Nat.dvd_refl _)).mpr
      (binaryNormEvenStep hq coords k x y ((normTransfer norm nested).mp h))
  have uw := (Nat.coprime_mul_iff_right.mp unitB).2
  rcases Nat.le_total H b with h|h
  · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨t,rfl⟩ := cancelResidue old
    obtain ⟨i,hi⟩ := orderedUpdate hq unit unitu uw base gate
    exact addMultiple ⟨i,by simp only [hi, Nat.mul_assoc]⟩
  · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨t,rfl⟩ := cancelResidue old.symm
    obtain ⟨i,hi⟩ := orderedUpdate hq unit unitu uw base (fun h => (gate h.symm).symm)
    exact (addMultiple ⟨i,by simp only [hi, Nat.mul_assoc]⟩).symm

/-- Two consecutive upper-half digits give distinct anchor residues
modulo the successor P. One therefore preserves a unit free-root target.
The period test is supplied in the form P not dividing 9^B−1. -/
theorem chooseUpperDigit {q P A B C T : Nat} (hq : 5≤q) (unit : P.Coprime 9)
    (period : ¬ P ∣ 9^B-1) :
    ∃ t : Nat, (q+1)/2≤t ∧ t<q ∧ (C+9^(A+t*B))%P≠T%P := by
  let t := q-2
  by_cases first : (C+9^(A+t*B))%P=T%P
  · refine ⟨t+1, by dsimp [t]; omega, by dsimp [t]; omega, ?_⟩
    intro second
    have eqn : (C+9^(A+(t+1)*B)+0)%P=(C+9^(A+t*B))%P := by
      simpa using second.trans first.symm
    have collapsed := stripOffset eqn
    simp only [Nat.add_zero, Nat.succ_mul, ← Nat.add_assoc] at collapsed
    exact period ((powerGap (by decide : 0<9) unit).mp collapsed)
  · exact ⟨t, by dsimp [t]; omega, by dsimp [t]; omega, first⟩

/-- The prime 11 kills the entire class b=4 mod 5 without a successor
because 9^5 is already congruent to 1 modulo 121. -/
theorem elevenSource {n b : Nat} (old : b%5=4) (target : n%121=(62500+9^4+11)%121)
    (x y : Nat) : n ≠ 62500+9^b+x^2+y^2 := by
  intro he
  have power : 9^b%121 = 9^4%121 := by
    have h : b=4+5*(b/5) := by omega
    conv => lhs; rw [h, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (9^5)]
    rw [show 9^5%121=1 by decide, Nat.one_pow]
  have tn := reduceMod (by decide : 11 ∣ 121) target
  have pw := reduceMod (by decide : 11 ∣ 121) power
  have lo : (x^2+y^2)%11=0 := by omega
  have hi : (x^2+y^2)%(11*11)≠0 := by omega
  exact SunPrimitiveFinite.excludesNorm (p:=11) (mask:=571) (by decide) lo hi x y rfl

#print axioms chooseUpperDigit
#print axioms retarget
#print axioms elevenSource
end SunBaseNine
