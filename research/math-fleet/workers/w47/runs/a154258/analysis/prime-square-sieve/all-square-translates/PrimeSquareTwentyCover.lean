import PrimeSquareEightOffsets
import Mathlib.Data.Nat.ModEq

namespace SunA154258.RadiusTwenty

def modulus : ℕ := 111546435
def residue : ℕ := 106696591
private def lower : Array ℕ := #[1,1,23,1,3,1,5,1,7,1,3,1,11,1,13,1,3,1,17,1,19]
private def upper : Array ℕ := #[1,1,3,1,5,1,7,1,3,1,11,1,13,1,3,1,17,1,19,1,3]

private theorem table : ∀ i : Fin 21, 0<i.val → i.val%2=0 →
    let u:=lower[i.val]?.getD 0
    let v:=upper[i.val]?.getD 0
    2<u ∧ u≤23 ∧ u.Prime ∧ u∣modulus ∧ u∣residue*residue-i.val ∧
    2<v ∧ v≤23 ∧ v.Prime ∧ v∣modulus ∧ v∣residue*residue+i.val := by decide +kernel

theorem reduced : residue.Coprime modulus := by decide +kernel

theorem even_offsets {m : ℕ} (cong : m≡residue [MOD modulus]) (d : ℕ)
    (lo : 0<d) (hi : d≤20) (even : d%2=0) :
    (∃ q, 2<q ∧ q.Prime ∧ q∣modulus ∧ q∣m*m-d ∧ q<m*m-d) ∧
    (∃ q, 2<q ∧ q.Prime ∧ q∣modulus ∧ q∣m*m+d ∧ q<m*m+d) := by
  have br : residue<modulus := by decide
  have res : m%modulus=residue := cong.trans (Nat.mod_eq_of_lt br)
  have mlarge : residue≤m := by
    have h := Nat.mod_le m modulus
    rwa [res] at h
  have sq := Nat.mul_le_mul mlarge mlarge
  have floor : 50 < residue*residue := by decide +kernel
  have eq : (m*m)%modulus=(residue*residue)%modulus := by
    rw [Nat.mul_mod m m, Nat.mul_mod residue residue, res,Nat.mod_eq_of_lt br]
  have delta := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq eq)
  obtain ⟨u0,u1,up,ud,ul,v0,v1,vp,vd,vr⟩ := table ⟨d,by omega⟩ lo even
  have lx : (m*m-residue*residue)+(residue*residue-d)=m*m-d := by omega
  have rx : (m*m-residue*residue)+(residue*residue+d)=m*m+d := by omega
  exact ⟨⟨_,u0,up,ud,lx ▸ Nat.dvd_add (ud.trans delta) ul,by omega⟩,
    ⟨_,v0,vp,vd,rx ▸ Nat.dvd_add (vd.trans delta) vr,by omega⟩⟩

/-- The class also contains a concrete prime root. -/
theorem first_root : residue.Prime := by decide +kernel

private theorem not_prime_for_divisor {n q : ℕ} (gt : 1<q) (small : q<n) (dvd : q∣n) :
    ¬n.Prime := by
  intro pr
  rcases pr.eq_one_or_self_of_dvd q dvd with eq | eq <;> omega

theorem prime_square_window {m : ℕ} (pm : m.Prime) (cong : m≡residue [MOD modulus])
    (d : ℕ) (size : d≤20) : ¬(m*m-d).Prime ∧ ¬(m*m+d).Prime := by
  have br : residue<modulus := by decide
  have res : m%modulus=residue := cong.trans (Nat.mod_eq_of_lt br)
  have mlarge := Nat.mod_le m modulus
  rw [res] at mlarge
  have root : 21≤m := le_trans (by decide : 21≤residue) mlarge
  have top : 2*m≤m*m := Nat.mul_le_mul_right m (by omega)
  by_cases zero : d=0
  · have no : ¬(m*m).Prime := not_prime_for_divisor (q:=m) (by omega) (by omega) (Nat.dvd_mul_right _ _)
    simpa only [zero,Nat.sub_zero,Nat.add_zero] using And.intro no no
  · by_cases even : d%2=0
    · obtain ⟨⟨q,lo,_,_,dl,lt⟩,⟨v,vo,_,_,dr,vt⟩⟩ := even_offsets cong d (by omega) size even
      exact ⟨not_prime_for_divisor (by omega) lt dl,not_prime_for_divisor (by omega) vt dr⟩
    · have odd : m%2=1 := Nat.odd_iff.mp (pm.odd_of_ne_two (by omega))
      have sq : (m*m)%2=1 := by rw [Nat.mul_mod,odd]; decide
      exact ⟨not_prime_for_divisor (q:=2) (by decide) (by omega) (Nat.dvd_of_mod_eq_zero (by omega)),
        not_prime_for_divisor (q:=2) (by decide) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))⟩

#print axioms prime_square_window
#print axioms even_offsets
#print axioms first_root
end SunA154258.RadiusTwenty
