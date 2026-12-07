import Mathlib

namespace Erdos132.SharpHeptagon
open Finset
open scoped ComplexConjugate Classical

/-- The two observers are real traces in the seventh cyclotomic field. -/
noncomputable def left (z : ℂ) : ℂ := z+z^2+z^5+z^6
noncomputable def right (z : ℂ) : ℂ := -z^2-z^5

def index : Fin 8 → (Fin 7 × Fin 7) := ![(1,1),(1,6),(2,3),(2,4),(5,3),(5,4),(6,1),(6,6)]

noncomputable def sites (z : ℂ) : Finset (ℂ×ℂ) :=
  univ.image (fun i : Fin 8 => (z^((index i).1.val),z^((index i).2.val)))

private theorem relation {z : ℂ} (prim : IsPrimitiveRoot z 7) :
    1+z+z^2+z^3+z^4+z^5+z^6=0 := by
  have prod : (z-1)*(1+z+z^2+z^3+z^4+z^5+z^6)=0 := by linear_combination prim.pow_eq_one
  exact (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr (prim.ne_one (by decide)))

private theorem ordinary {z : ℂ} (phi : 1+z+z^2+z^3+z^4+z^5+z^6=0) :
    left z≠0 ∧ right z≠0 ∧ (left z)^2-(right z)^2≠0 := by
  refine ⟨?_,?_,?_⟩
  · intro zero
    dsimp [left, right] at zero
    have impossible : (1 : ℂ)=0 := by
      linear_combination (-1 - z^2 - z^3 - z^4 - z^5)*zero - (-1 - z^4 - z^5)*phi
    exact one_ne_zero impossible
  · intro zero
    dsimp [left, right] at zero
    have impossible : (1 : ℂ)=0 := by
      linear_combination (-z^2 - z^3 - z^4 - z^5)*zero - (-1 + z + z^4)*phi
    exact one_ne_zero impossible
  · intro zero
    dsimp [left, right] at zero
    have impossible : (1 : ℂ)=0 := by
      linear_combination (-z^2 - z^3 - z^4 - z^5)*zero - (-1 + z - z^4 - 2*z^5 - z^7 - 2*z^10 - z^11)*phi
    exact one_ne_zero impossible

private theorem unit_power {z : ℂ} (root : z^7=1) {k : ℕ} (small : k≤7) :
    z^k*z^(7-k)=1 ∧ conj (z^k)=z^(7-k) := by
  have prod : z^k*z^(7-k)=1 := by
    have add : k+(7-k)=7 := by omega
    rw [←pow_add,add,root]
  have unit : ‖z^k‖=1 := by
    rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one root (by decide : 7≠0),one_pow]
  have nn : z^k≠0 := by
    intro zero
    rw [zero,norm_zero] at unit
    exact zero_ne_one unit
  refine ⟨prod,mul_left_cancel₀ nn ?_⟩
  rw [prod,Complex.mul_conj,Complex.normSq_eq_norm_sq,unit]
  norm_num

private theorem observers_real {z : ℂ} (root : z^7=1) :
    conj (left z)=left z ∧ conj (right z)=right z := by
  have c1 : conj z=z^6 := by simpa using (unit_power root (k:=1) (by decide)).2
  have c2 : conj (z^2)=z^5 := (unit_power root (by decide : 2≤7)).2
  have c5 : conj (z^5)=z^2 := (unit_power root (by decide : 5≤7)).2
  have c6 : conj (z^6)=z := by simpa using (unit_power root (k:=6) (by decide)).2
  constructor
  · simp only [left,map_add,c1,c2,c5,c6]
    ring
  · simp only [right,map_sub,map_neg,c2,c5]
    ring

theorem observers {z : ℂ} (prim : IsPrimitiveRoot z 7) :
    left z≠0 ∧ right z≠0 ∧ ‖left z‖≠‖right z‖ := by
  obtain ⟨pn,qn,diff⟩ := ordinary (relation prim)
  obtain ⟨lp,rp⟩ := observers_real prim.pow_eq_one
  refine ⟨pn,qn,?_⟩
  intro eq
  have square (p : ℂ) (rp : conj p=p) : ((‖p‖^2 : ℝ) : ℂ)=p^2 := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,rp,pow_two]
  have zsq := congrArg (fun t:ℝ => ((t^2:ℝ):ℂ)) eq
  change ((‖left z‖^2 : ℝ):ℂ)=((‖right z‖^2 : ℝ):ℂ) at zsq
  rw [square _ lp,square _ rp] at zsq
  exact diff (sub_eq_zero.mpr zsq)

private noncomputable def row (p z : ℂ) (k : ℕ) := 1+p^2-p*(z^k+z^(7-k))

private theorem row_physical {z p : ℂ} (root : z^7=1) (realp : conj p=p)
    {k : ℕ} (small : k≤7) : (((dist p (z^k))^2 : ℝ):ℂ)=row p z k := by
  obtain ⟨prod,conjugate⟩ := unit_power root small
  calc
    _=(p-z^k)*conj (p-z^k) := by rw [dist_eq_norm,Complex.sq_norm,Complex.mul_conj]
    _=row p z k := by
      rw [map_sub,realp,conjugate]
      unfold row
      linear_combination prod

private theorem rows {z : ℂ} (phi : 1+z+z^2+z^3+z^4+z^5+z^6=0) (i : Fin 8) :
    row (left z) z (index i).1.val=row (right z) z (index i).2.val := by
  fin_cases i
  · change row (left z) z 1=row (right z) z 1
    dsimp [row,left,right]
    norm_num only [Nat.reduceSub]
    ring
  · change row (left z) z 1=row (right z) z 6
    dsimp [row,left,right]
    norm_num only [Nat.reduceSub]
    ring
  · change row (left z) z 2=row (right z) z 3
    dsimp [row,left,right]
    norm_num only [Nat.reduceSub]
    linear_combination (z^2 - 2*z^4 + z^6) * phi
  · change row (left z) z 2=row (right z) z 4
    dsimp [row,left,right]
    norm_num only [Nat.reduceSub]
    linear_combination (z^2 - 2*z^4 + z^6) * phi
  · change row (left z) z 5=row (right z) z 3
    dsimp [row,left,right]
    norm_num only [Nat.reduceSub]
    linear_combination (z^2 - 2*z^4 + z^6) * phi
  · change row (left z) z 5=row (right z) z 4
    dsimp [row,left,right]
    norm_num only [Nat.reduceSub]
    linear_combination (z^2 - 2*z^4 + z^6) * phi
  · change row (left z) z 6=row (right z) z 1
    dsimp [row,left,right]
    norm_num only [Nat.reduceSub]
    ring
  · change row (left z) z 6=row (right z) z 6
    dsimp [row,left,right]
    norm_num only [Nat.reduceSub]
    ring

theorem sites_card {z : ℂ} (prim : IsPrimitiveRoot z 7) : (sites z).card=8 := by
  have injIdx : Function.Injective index := by decide
  have inj : Function.Injective (fun i : Fin 8 => (z^((index i).1.val),z^((index i).2.val))) := by
    intro i j eq
    apply injIdx
    apply Prod.ext
    · exact Fin.ext (prim.pow_inj (index i).1.isLt (index j).1.isLt (congrArg Prod.fst eq))
    · exact Fin.ext (prim.pow_inj (index i).2.isLt (index j).2.isLt (congrArg Prod.snd eq))
  rw [sites,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

/-- Eight distinct ordered pairs on an actual regular heptagon attain
equal Euclidean spoke lengths for observers at two unequal nonzero radii. -/
theorem hits {z : ℂ} (prim : IsPrimitiveRoot z 7) :
    ∀e∈sites z,e.1^7=1 ∧ e.2^7=1 ∧ dist (left z) e.1=dist (right z) e.2 := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  have power (k : ℕ) : (z^k)^7=1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,prim.pow_eq_one,one_pow]
  refine ⟨power _,power _,?_⟩
  obtain ⟨l,r⟩ := observers_real prim.pow_eq_one
  have x := row_physical prim.pow_eq_one l (Nat.le_of_lt (index i).1.isLt)
  have y := row_physical prim.pow_eq_one r (Nat.le_of_lt (index i).2.isLt)
  have complexEq := x.trans ((rows (relation prim) i).trans y.symm)
  have realEq := Complex.ofReal_injective complexEq
  change dist (left z) (z^(index i).1.val) = dist (right z) (z^(index i).2.val)
  nlinarith only [realEq,dist_nonneg (left z) (z^(index i).1.val),
    dist_nonneg (right z) (z^(index i).2.val)]

end Erdos132.SharpHeptagon
#print axioms Erdos132.SharpHeptagon.observers
#print axioms Erdos132.SharpHeptagon.sites_card
#print axioms Erdos132.SharpHeptagon.hits
