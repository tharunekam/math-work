import CompactSpokePhysical
import ObserverPaletteReindex

namespace Erdos132.CompactSpokeChart
open Erdos132.IntegerPolynomialTape

def IsOld (m : ℕ) (z w p : ℂ) (i : ℕ) : Prop :=
  ∃h<m+m/2,dist p (z^i)=FourSpokeChart.old m z w h

def consequence (m : ℕ) (z w p : ℂ) (i d : ℕ) : Claim→Prop
  | .fourth _ site => ¬IsOld m z w p ((i+d*site)%m)
  | _ => False

/-- A first-cross site and arbitrary primitive root step force all recorded
fourth positions to be actual missing labels, provided the two adjacent
anchors are old. Select the second and third labels once for every claim. -/
theorem progression {m : ℕ} (hm : 3≤m) {z w p : ℂ} (root : IsPrimitiveRoot z m)
    (wu : ‖w‖=1) (away : w^(2*m)≠1) (nc : p≠0) (oc : ‖p‖≠1)
    (modulus : Row) (vanish : ∀g:ℂ,IsPrimitiveRoot g m→val g modulus=0)
    (i b d : ℕ) (coprime : Nat.Coprime d m) (first : dist p (z^i)=dist 1 (w*z^b))
    (next : IsOld m z w p ((i+d)%m)) (second : IsOld m z w p ((i+d*2)%m)) :
    ∃j<m+m/2,∃k<m+m/2,∀(p₀ u : ℕ) [Fact p₀.Prime], IsPrimitiveRoot (u : ZMod p₀) m→∀cert : Claim,
      checkedClaim m p₀ u modulus (m/2) j k cert=true→consequence m z w p i d cert := by
  obtain ⟨q,c,prim,unit,phase,qn,off,marked,iso,convert⟩:=
    ObserverPaletteReindex.anchor hm root wu away nc oc i b d coprime first
  obtain ⟨h,hh,eq⟩:=next
  obtain ⟨j,hj,jEq⟩:=convert h hh
  obtain ⟨h',hh',eq'⟩:=second
  obtain ⟨k,hk,kEq⟩:=convert h' hh'
  have one : dist q (z^d)=FourSpokeChart.old m (z^d) c j := by
    have t : dist q (z^d)=dist p (z^((i+d)%m)) := by simpa only [pow_one,Nat.mul_one] using iso 1
    exact t.trans (eq.trans jEq)
  have two : dist q ((z^d)^2)=FourSpokeChart.old m (z^d) c k := (iso 2).trans (eq'.trans kEq)
  refine ⟨j,hj,k,hk,?_⟩
  intro p₀ u goodPrime field
  letI : Fact p₀.Prime:=goodPrime
  have forbids (cert : Claim) (passed : checkedClaim m p₀ u modulus (m/2) j k cert=true)
      (matchAt : required m (z^d) c q (evidence m modulus (m/2) j k cert)) : False :=
    CompactSpokeChart.impossible hm prim u field unit phase qn off modulus (vanish _ prim) (m/2) j k (by omega) hj hk marked one two _ passed matchAt
  intro cert passed
  cases cert with
  | center => exact forbids _ passed trivial
  | unit => exact forbids _ passed trivial
  | constant _ => exact forbids _ passed trivial
  | fourth factors t =>
    intro existing
    obtain ⟨h,hh,ht⟩:=existing
    obtain ⟨a,ha,haEq⟩:=convert h hh
    exact forbids _ passed ⟨a,ha,(iso t).trans (ht.trans haEq)⟩


end Erdos132.CompactSpokeChart
#print axioms Erdos132.CompactSpokeChart.progression
