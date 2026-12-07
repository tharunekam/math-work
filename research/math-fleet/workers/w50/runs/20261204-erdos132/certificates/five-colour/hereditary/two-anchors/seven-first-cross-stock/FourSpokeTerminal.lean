import FourSpokeTapeChart

namespace Erdos132.FourSpokeTerminal
open Erdos132.IntegerPolynomialTape Erdos132.FourSpokeTapeChart

/-- Actual complex distances in the original polygon and an arbitrary
off-grid relative unit phase. All integer polynomial equalities enter
through the computed certificate and the modulus relation at the root. -/
theorem contradiction {m : ℕ} (hm : 3≤m) {z w x : ℂ} (prim : IsPrimitiveRoot z m)
    (wu : ‖w‖=1) (away : w^(2*m)≠1) (nc : x≠0) (oc : ‖x‖≠1)
    (modulus : Row) (vanish : val z modulus=0) (i j k : ℕ) (hi : i<m+m/2)
    (hj : j<m+m/2) (hk : k<m+m/2)
    (a : dist x 1=FourSpokeChart.old m z w i) (b : dist x z=FourSpokeChart.old m z w j)
    (c : dist x (z^2)=FourSpokeChart.old m z w k)
    (covered : ∀t<m,∃h<m+m/2,dist x (z^t)=FourSpokeChart.old m z w h)
    (cert : Evidence) (passed : accepted m modulus i j k cert=true) : False := by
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
    obtain ⟨h,hh,physical⟩:=covered t ht
    have tested:=List.all_eq_true.mp test h (List.mem_range.mpr hh)
    obtain ⟨eq,bez⟩ : identical modulus (equation m i j k t h) (rows[h]!).e=true ∧
        dualCheck modulus g (rows[h]!).e (rows[h]!).dual=true := by simpa using tested
    have atSite:=FourSpokeChart.physical_equation hm prim wu i j k t h (by omega) hh coords
      (by simpa [FourSpokeChart.site,ht] using physical)
    have last : eval z w (rows[h]!).e=0 := by
      rw [←eval_identical z w vanish eq,eval_eq]
      exact atSite
    exact dual_excludes z w vanish g _ _ bez (reduce ls g f) last

end Erdos132.FourSpokeTerminal
#print axioms Erdos132.FourSpokeTerminal.contradiction
