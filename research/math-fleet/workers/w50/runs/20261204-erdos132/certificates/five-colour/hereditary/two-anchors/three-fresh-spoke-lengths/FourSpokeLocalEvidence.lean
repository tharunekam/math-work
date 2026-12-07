import FourSpokeTapeChart
import ObserverPaletteReindex

namespace Erdos132.FourSpokeLocalEvidence
open Erdos132.IntegerPolynomialTape Erdos132.FourSpokeTapeChart

def needed (m : ℕ) (z w x : ℂ) : Evidence→Prop
  | .fourth _ _ site _ => ∃h<m+m/2,dist x (z^site)=FourSpokeChart.old m z w h
  | _ => True

/-- Actual complex distances in the original polygon and an arbitrary
off-grid relative unit phase. All integer polynomial equalities enter
through the computed certificate and the modulus relation at the root. -/
theorem contradiction {m : ℕ} (hm : 3≤m) {z w x : ℂ} (prim : IsPrimitiveRoot z m)
    (wu : ‖w‖=1) (away : w^(2*m)≠1) (nc : x≠0) (oc : ‖x‖≠1)
    (modulus : Row) (vanish : val z modulus=0) (i j k : ℕ) (hi : i<m+m/2)
    (hj : j<m+m/2) (hk : k<m+m/2)
    (a : dist x 1=FourSpokeChart.old m z w i) (b : dist x z=FourSpokeChart.old m z w j)
    (c : dist x (z^2)=FourSpokeChart.old m z w k)
    (cert : Evidence) (passed : accepted m modulus i j k cert=true)
    (observed : needed m z w x cert) : False := by
  have coords:=FourSpokeChart.coordinates hm prim wu i j k hi hj hk a b c
  have good:=FourSpokeChart.admissible hm prim wu away nc oc i j k coords
  have wn : w≠0 := by intro e;rw [e,norm_zero] at wu;norm_num at wu
  have first : eval z w (equation m i j k 0 i)=0 := by
    rw [eval_eq]
    apply FourSpokeChart.physical_equation hm prim wu i j k 0 i (by omega) hi coords
    simpa [FourSpokeChart.site,show 0<m by omega] using a
  have reduce (ls : List Cut) (g : Table)
      (check : identical modulus (equation m i j k 0 i) (times (cuts ls) g)=true) :
      eval z w g=0 := by
    have h:=eval_identical z w vanish check
    rw [first,eval_times] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (cuts_admissible prim.pow_eq_one wn away ls)
  cases cert with
  | center =>
    have h:=eval_identical z w vanish (a:=center m i j k) (b:=[]) passed
    have zero : (FourSpokeChart.center m z i j k).eval w=0 := by simpa [eval] using h
    exact good (by simp [FourSpokeChart.forbidden,zero])
  | unit =>
    have h:=eval_identical z w vanish (a:=outside m i j k) (b:=[]) passed
    have zero : (FourSpokeChart.outside m z i j k).eval w=0 := by simpa [eval] using h
    exact good (by simp [FourSpokeChart.forbidden,zero])
  | constant ls g inv c =>
    obtain ⟨f,n,h⟩ : identical modulus (equation m i j k 0 i) (times (cuts ls) g)=true ∧
        c≠0 ∧ identical modulus (times g [inv]) [[c]]=true := by simpa [accepted] using passed
    have id:=eval_identical z w vanish h
    have zero : (c:ℂ)=0 := by simpa [eval,val,reduce ls g f] using id.symm
    exact n (by exact_mod_cast zero)
  | fourth ls g t rows =>
    obtain ⟨f,ht,test⟩ : identical modulus (equation m i j k 0 i) (times (cuts ls) g)=true ∧
        t<m ∧ (List.range (m+m/2)).all (fun h=>
          let d:=rows[h]!
          identical modulus (equation m i j k t h) d.e && dualCheck modulus g d.e d.dual)=true := by
      simpa [accepted] using passed
    obtain ⟨h,hh,physical⟩:=observed
    have tested:=List.all_eq_true.mp test h (List.mem_range.mpr hh)
    obtain ⟨eq,bez⟩ : identical modulus (equation m i j k t h) (rows[h]!).e=true ∧
        dualCheck modulus g (rows[h]!).e (rows[h]!).dual=true := by simpa using tested
    have atSite:=FourSpokeChart.physical_equation hm prim wu i j k t h (by omega) hh coords
      (by simpa [FourSpokeChart.site,ht] using physical)
    have last : eval z w (rows[h]!).e=0 := by
      rw [←eval_identical z w vanish eq,eval_eq]
      exact atSite
    exact dual_excludes z w vanish g _ _ bez (reduce ls g f) last

def IsOld (m : ℕ) (z w p : ℂ) (i : ℕ) : Prop :=
  ∃h<m+m/2,dist p (z^i)=FourSpokeChart.old m z w h

def consequence (m : ℕ) (z w p : ℂ) (i d : ℕ) : Evidence→Prop
  | .fourth _ _ site _ => ¬IsOld m z w p ((i+d*site)%m)
  | _ => False

/-- A first-cross site and arbitrary primitive root step force all recorded
fourth positions to be actual missing labels, provided the two adjacent
anchors are old. Select the second and third labels once for every claim. -/
theorem progression {m : ℕ} (hm : 3≤m) {z w p : ℂ} (root : IsPrimitiveRoot z m)
    (wu : ‖w‖=1) (away : w^(2*m)≠1) (nc : p≠0) (oc : ‖p‖≠1)
    (modulus : Row) (vanish : ∀g:ℂ,IsPrimitiveRoot g m→val g modulus=0)
    (i b d : ℕ) (coprime : Nat.Coprime d m) (first : dist p (z^i)=dist 1 (w*z^b))
    (next : IsOld m z w p ((i+d)%m)) (second : IsOld m z w p ((i+d*2)%m)) :
    ∃j<m+m/2,∃k<m+m/2,∀cert : Evidence,
      accepted m modulus (m/2) j k cert=true→consequence m z w p i d cert := by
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
  have impossible (cert : Evidence) (passed : accepted m modulus (m/2) j k cert=true)
      (matchAt : needed m (z^d) c q cert) : False :=
    contradiction hm prim unit phase qn off modulus (vanish _ prim) (m/2) j k (by omega) hj hk marked one two cert passed matchAt
  refine ⟨j,hj,k,hk,?_⟩
  intro cert passed
  cases cert with
  | center => exact impossible _ passed trivial
  | unit => exact impossible _ passed trivial
  | constant _ _ _ _ => exact impossible _ passed trivial
  | fourth factors g t rows =>
    intro existing
    obtain ⟨h,hh,ht⟩:=existing
    obtain ⟨a,ha,haEq⟩:=convert h hh
    exact impossible _ passed ⟨a,ha,(iso t).trans (ht.trans haEq)⟩

end Erdos132.FourSpokeLocalEvidence
#print axioms Erdos132.FourSpokeLocalEvidence.contradiction
#print axioms Erdos132.FourSpokeLocalEvidence.progression
