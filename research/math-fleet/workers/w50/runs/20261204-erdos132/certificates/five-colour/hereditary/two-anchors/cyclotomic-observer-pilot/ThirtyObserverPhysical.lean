import ThirtyObserverCertificate

namespace Erdos132.ThirtyObserverPilot
open Polynomial Matrix
open scoped ComplexConjugate

def value3 {R : Type*} [CommRing R] (a : Fin 3→R) (w : R) : R:=a 0+a 1*w+a 2*w^2
def atOld (z w : ℂ) (h : Fin 45) : ℂ:=value3 (old z h) w
def spoke (z w x y : ℂ) (n : ℕ) : ℂ:=w*(x-z^n)*(y-z^(30-n))

private theorem chart_eval (z w : ℂ) (n : ℕ) (h : Fin 45) :
    (poly (coeffs z n h)).eval w=
    (value3 (left z) w-w*den z*z^n)*(value3 (right z) w-w*den z*z^(30-n))-
      (den z)^2*w*atOld z w h := by
  simp [poly,coeffs,conv,value3,atOld]
  ring

theorem impossible {z : ℂ} (hz : IsPrimitiveRoot z 30) (w x y : ℂ)
    (a : spoke z w x y 0=atOld z w 0) (b : spoke z w x y 1=atOld z w 0)
    (c : spoke z w x y 2=atOld z w 15)
    (h : Fin 45) (d : spoke z w x y 3=atOld z w h) : False := by
  have expand (n : ℕ) (hn : n≤30) :
      spoke z w x y n=w*(x*y+1-x*z^(30-n)-y*z^n) := by
    have root : z^n*z^(30-n)=1 := by rw [←pow_add,Nat.add_sub_of_le hn,hz.pow_eq_one]
    unfold spoke
    linear_combination w*root
  have diff1 : (1-z^29)*(w*x)+(1-z)*(w*y)=0 := by
    have eq:=b.trans a.symm
    rw [expand 1 (by decide),expand 0 (by decide)] at eq
    norm_num [hz.pow_eq_one] at eq
    linear_combination eq
  have diff2 : (1-z^28)*(w*x)+(1-z^2)*(w*y)=atOld z w 15-atOld z w 0 := by
    rw [expand 2 (by decide)] at c
    rw [expand 0 (by decide)] at a
    norm_num [hz.pow_eq_one] at a c
    linear_combination c-a
  have lx : value3 (left z) w=den z*(w*x) := by
    have form : value3 (left z) w=-(atOld z w 15-atOld z w 0)*(1-z) := by
      simp [value3,left,atOld];ring
    rw [form,←diff2,den]
    linear_combination -(1-z^2)*diff1
  have ly : value3 (right z) w=den z*(w*y) := by
    have form : value3 (right z) w=(atOld z w 15-atOld z w 0)*(1-z^29) := by
      simp [value3,right,atOld];ring
    rw [form,←diff2,den]
    linear_combination (1-z^28)*diff1
  have vanishes (n : ℕ) (h : Fin 45) (obs : spoke z w x y n=atOld z w h) :
      (poly (coeffs z n h)).eval w=0 := by
    rw [chart_eval,lx,ly,←obs,spoke]
    ring
  exact excluded hz w h (vanishes 0 0 a) (vanishes 3 h d)

private theorem unit_conj {z : ℂ} (unit : ‖z‖=1) : z*conj z=1 := by
  rw [Complex.mul_conj',unit]
  norm_num

private theorem conj_power {z : ℂ} (hz : IsPrimitiveRoot z 30) (j : ℕ) (hj : j≤30) :
    conj (z^j)=z^(30-j) := by
  have unit:=hz.norm'_eq_one (by decide)
  have nz : z≠0 := by intro e;rw [e,norm_zero] at unit;norm_num at unit
  apply mul_left_cancel₀ (pow_ne_zero j nz)
  rw [unit_conj (by rw [norm_pow,unit,one_pow]),←pow_add,Nat.add_sub_of_le hj,hz.pow_eq_one]

theorem spoke_dist {z : ℂ} (hz : IsPrimitiveRoot z 30) (w x : ℂ) (j : ℕ) (hj : j≤30) :
    spoke z w x (conj x) j=w*(dist x (z^j):ℂ)^2 := by
  rw [spoke,←conj_power hz j hj,←map_sub,Complex.dist_eq,mul_assoc]
  congr 1
  simpa only [Complex.ofReal_pow] using Complex.mul_conj' (x-z^j)

/-- All 45 geometrically allowed labels for a pair of equally oriented root
orbits, first the 15 internal chord lengths, then 30 cross lengths. -/
noncomputable def oldDistance (z w : ℂ) (h : Fin 45) : ℝ :=
  if h.val<15 then dist 1 (z^(h.val+1)) else dist 1 (w*z^(h.val-15))

theorem old_dist {z : ℂ} (hz : IsPrimitiveRoot z 30) {w : ℂ} (unit : ‖w‖=1) (h : Fin 45) :
    atOld z w h=w*(oldDistance z w h:ℂ)^2 := by
  have formula (b : ℂ) (hb : ‖b‖=1) : (dist 1 b:ℂ)^2=2-b-conj b := by
    rw [Complex.dist_eq]
    have id:=Complex.mul_conj' (1-b)
    have ub:=unit_conj hb
    rw [map_sub,map_one] at id
    push_cast at id
    linear_combination -id+ub
  by_cases small : h.val<15
  · rw [oldDistance,if_pos small,formula _ (by rw [norm_pow,hz.norm'_eq_one (by decide),one_pow]),
      conj_power hz _ (by omega)]
    simp [atOld,value3,old,small];ring
  · have hb : ‖w*z^(h.val-15)‖=1 := by rw [norm_mul,unit,norm_pow,hz.norm'_eq_one (by decide),one_pow,one_mul]
    rw [oldDistance,if_neg small,formula _ hb,map_mul,conj_power hz _ (by omega)]
    simp [atOld,value3,old,small]
    linear_combination (z^(30-(h.val-15)))*(unit_conj unit)

/-- A real physical obstruction at the largest exceptional order, uniform
in the relative phase and in the remaining fourth chord label. -/
theorem physical {z : ℂ} (hz : IsPrimitiveRoot z 30) (w x : ℂ) (unit : ‖w‖=1)
    (a : dist x 1=oldDistance z w 0) (b : dist x z=oldDistance z w 0)
    (c : dist x (z^2)=oldDistance z w 15)
    (fourth : ∃h : Fin 45,dist x (z^3)=oldDistance z w h) : False := by
  obtain ⟨h,d⟩:=fourth
  refine impossible hz w x (conj x) ?_ ?_ ?_ h ?_
  · rw [spoke_dist hz _ _ 0 (by decide),pow_zero,old_dist hz unit,a]
  · rw [spoke_dist hz _ _ 1 (by decide),pow_one,old_dist hz unit,b]
  · rw [spoke_dist hz _ _ 2 (by decide),old_dist hz unit,c]
  · rw [spoke_dist hz _ _ 3 (by decide),old_dist hz unit,d]

end Erdos132.ThirtyObserverPilot
#print axioms Erdos132.ThirtyObserverPilot.impossible
#print axioms Erdos132.ThirtyObserverPilot.old_dist
#print axioms Erdos132.ThirtyObserverPilot.physical
