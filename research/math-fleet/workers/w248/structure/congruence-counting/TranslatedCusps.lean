prelude
import Init.Omega
import Init.Data.List.Lemmas
import Init.TacticsExtra

namespace MO515077.TranslatedCusps

structure Site where
  mass : Nat
  splits : Nat
  deeper : Nat
  right : Nat
  bound : 7*mass ≤ 4*right + 3*splits + 2*deeper

def sumAt (f : Site → Nat) : List (Site × Site) → Nat
  | [] => 0
  | (a,b)::xs => f a+f b+sumAt f xs

def rayCost (p : Nat) : List (Site × Site) → Nat
  | [] => p
  | (z,y)::xs => max z.right p + max y.right z.mass + 2*y.mass + rayCost z.mass xs

theorem weighted_ray (xs : List (Site × Site)) (p : Nat) :
    13952*p + 29975*sumAt Site.mass xs ≤ 14788*rayCost p xs
      +8019*sumAt Site.splits xs +7394*sumAt Site.deeper xs := by
  induction xs generalizing p with
  | nil => simp only [rayCost,sumAt]; omega
  | cons cell xs ih =>
    rcases cell with ⟨z,y⟩
    let M := max z.right p
    let V := max y.right z.mass
    have rm : z.right≤M := Nat.le_max_left _ _
    have pm : p≤M := Nat.le_max_right _ _
    have rv : y.right≤V := Nat.le_max_left _ _
    have zv : z.mass≤V := Nat.le_max_right _ _
    have bz := z.bound
    have byy := y.bound
    have az : 7*z.mass≤4*M+3*z.splits+2*z.deeper := by omega
    have ay : 7*y.mass≤4*V+3*y.splits+2*y.deeper := by omega
    have e₁ := Nat.add_le_add (Nat.mul_le_mul_left 209 az) (Nat.mul_le_mul_left 13952 pm)
    have e₂ := Nat.add_le_add (Nat.mul_le_mul_left 57 ay) (Nat.mul_le_mul_left 14560 zv)
    have tail := ih z.mass
    simp only [rayCost,sumAt]
    change 13952*p + 29975*(z.mass+y.mass+sumAt Site.mass xs) ≤
      14788*(M+V+2*y.mass+rayCost z.mass xs) +
      8019*(z.splits+y.splits+sumAt Site.splits xs) +
      7394*(z.deeper+y.deeper+sumAt Site.deeper xs)
    omega

theorem arbitrary_centers (a b p q : Site) (east west : List (Site × Site))
    (na nb np nq total : Nat)
    (ar : a.right≤na) (br : b.right≤nb) (pr : p.right≤np) (qr : q.right≤nq)
    (ab : a.mass+a.splits≤nb) (bp : b.mass≤np) (bq : b.mass≤nq)
    (physical : na+nb+np+nq+rayCost p.mass east+rayCost q.mass west≤total) :
    29975*(a.mass+b.mass+p.mass+q.mass+sumAt Site.mass east+sumAt Site.mass west) ≤
      14788*total+8019*(a.splits+b.splits+p.splits+q.splits+
        sumAt Site.splits east+sumAt Site.splits west)+
      7394*(a.deeper+b.deeper+p.deeper+q.deeper+
        sumAt Site.deeper east+sumAt Site.deeper west) := by
  have aa := a.bound
  have bb := b.bound
  have pp := p.bound
  have qq := q.bound
  have ha : 7*a.mass≤4*na+3*a.splits+2*a.deeper := by omega
  have hb : 7*b.mass≤4*nb+3*b.splits+2*b.deeper := by omega
  have hp : 7*p.mass≤4*np+3*p.splits+2*p.deeper := by omega
  have hq : 7*q.mass≤4*nq+3*q.splits+2*q.deeper := by omega
  have za := Nat.mul_le_mul_left 3697 ha
  have zb := Nat.add_le_add (Nat.mul_le_mul_left 2673 hb) (Nat.mul_le_mul_left 4096 ab)
  have zp := Nat.add_le_add (Nat.mul_le_mul_left 2289 hp) (Nat.mul_le_mul_left 5632 bp)
  have zq := Nat.add_le_add (Nat.mul_le_mul_left 2289 hq) (Nat.mul_le_mul_left 5632 bq)
  have all := Nat.add_le_add (Nat.add_le_add za zb) (Nat.add_le_add
    (Nat.add_le_add zp zq) (Nat.add_le_add (weighted_ray east p.mass) (weighted_ray west q.mass)))
  have capacity := Nat.mul_le_mul_left 14788 physical
  omega

theorem full_comparison (m t g previous s : Int) (partition : m=g+t) (small : s≤4)
    (size : (t=0 ∧ (44≤m ∨ (m=43 ∧ s≤3))) ∨ (1≤t ∧ 32≤m))
    (mass : 29975*m ≤ 14788*(previous+m)+8019*s+7394*t) : g≤previous := by
  rcases size with ⟨ht,hm|⟨hm,hs⟩⟩ | ⟨ht,hm⟩ <;> omega

#print axioms weighted_ray
#print axioms arbitrary_centers
#print axioms full_comparison

end MO515077.TranslatedCusps
