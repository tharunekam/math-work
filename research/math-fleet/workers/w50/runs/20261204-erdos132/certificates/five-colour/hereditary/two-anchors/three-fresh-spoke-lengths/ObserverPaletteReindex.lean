import FourSpokeChart

namespace Erdos132.ObserverPaletteReindex
open scoped ComplexConjugate

lemma mod_pow {m : ℕ} {z : ℂ} (unit : z^m=1) (j : ℕ) : z^(j%m)=z^j := by
  calc
    z^(j%m)=z^(j%m)*(z^m)^(j/m) := by rw [unit,one_pow,mul_one]
    _=z^j := by rw [←pow_mul,←pow_add,Nat.mod_add_div]

private lemma conj_distance (v : ℂ) : dist 1 (conj v)=dist 1 v := by
  rw [Complex.dist_eq,Complex.dist_eq]
  have eq : (1:ℂ)-conj v=conj (1-v) := by rw [map_sub,map_one]
  rw [eq]
  simp

private lemma inv_root {m : ℕ} (hm : 0<m) {z : ℂ} (root : IsPrimitiveRoot z m) {j : ℕ} (hj : j≤m) :
    conj (z^j)=z^(m-j) := by
  have un : ‖z‖=1 := root.norm'_eq_one (by omega)
  have nz : z≠0 := by intro e;rw [e,norm_zero] at un;norm_num at un
  apply mul_left_cancel₀ (pow_ne_zero j nz)
  rw [Complex.mul_conj',norm_pow,un,one_pow,←pow_add,Nat.add_sub_of_le hj,root.pow_eq_one]
  norm_num

/-- Reindex any positive internal chord under any other primitive generator
of the same roots. The output is one of the half-polygon chord representatives. -/
theorem fold_chord {m : ℕ} (hm : 0<m) {z v : ℂ} (root : IsPrimitiveRoot z m)
    (power : v^m=1) (nonidentity : v≠1) :
    ∃u<m/2,dist 1 v=dist 1 (z^(u+1)) := by
  letI : NeZero m:=⟨hm.ne'⟩
  obtain ⟨j,small,eq⟩:=root.eq_pow_of_pow_eq_one power
  have positive : 0<j := by by_contra! bad;apply nonidentity;simpa [show j=0 by omega] using eq.symm
  by_cases first : j≤m/2
  · refine ⟨j-1,by omega,?_⟩
    rw [show j-1+1=j by omega,eq]
  · refine ⟨m-j-1,by omega,?_⟩
    rw [show m-j-1+1=m-j by omega,←inv_root hm root small.le,conj_distance,eq]

/-- The complete old palette is independent of a primitive step d and of
the chosen cross-coset representative, even with the truncated internal indices. -/
theorem relabel {m : ℕ} (hm : 3≤m) {z z' w c : ℂ}
    (a : IsPrimitiveRoot z m) (b : IsPrimitiveRoot z' m) (nonzero : c≠0)
    (phase : w^m=c^m) {h : ℕ} (hh : h<m+m/2) :
    ∃k<m+m/2,FourSpokeChart.old m z w h=FourSpokeChart.old m z' c k := by
  letI : NeZero m:=⟨by omega⟩
  have zpow (j : ℕ) : (z^j)^m=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,a.pow_eq_one,one_pow]
  by_cases old : h<m/2
  · have ne : z^(h+1)≠1 := a.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    obtain ⟨k,kb,eq⟩:=fold_chord (by omega) b (zpow (h+1)) ne
    exact ⟨k,by omega,by simpa [FourSpokeChart.old,old,kb] using eq⟩
  · let v:=w*z^(h-m/2)/c
    have vm : v^m=1 := by dsimp [v];rw [div_pow,mul_pow,zpow,mul_one,phase,div_self (pow_ne_zero m nonzero)]
    obtain ⟨k,kb,eq⟩:=b.eq_pow_of_pow_eq_one vm
    have correct : c*z'^k=w*z^(h-m/2) := by rw [eq];dsimp [v];field_simp [nonzero]
    refine ⟨m/2+k,by omega,?_⟩
    simp [FourSpokeChart.old,old,show ¬m/2+k<m/2 by omega,correct]

/-- Local rotation at one cross spoke preserves the true global shell,
and a primitive step becomes an arithmetic progression in the original polygon. -/
theorem anchor {m : ℕ} (hm : 3≤m) {z w p : ℂ} (root : IsPrimitiveRoot z m)
    (wu : ‖w‖=1) (off : w^(2*m)≠1) (pn : p≠0) (po : ‖p‖≠1)
    (i b d : ℕ) (coprime : Nat.Coprime d m) (first : dist p (z^i)=dist 1 (w*z^b)) :
    ∃q c : ℂ, IsPrimitiveRoot (z^d) m ∧ ‖c‖=1 ∧ c^(2*m)≠1 ∧ q≠0 ∧ ‖q‖≠1 ∧
      dist q 1=FourSpokeChart.old m (z^d) c (m/2) ∧
      (∀t,dist q ((z^d)^t)=dist p (z^((i+d*t)%m))) ∧
      (∀h<m+m/2,∃h'<m+m/2,FourSpokeChart.old m z w h=FourSpokeChart.old m (z^d) c h') := by
  let q:=p/z^i
  let c:=w*z^b
  have unit (j : ℕ) : ‖z^j‖=1 := by rw [norm_pow,root.norm'_eq_one (by omega),one_pow]
  have nz : z^i≠0 := by intro e;have h:=unit i;rw [e,norm_zero] at h;norm_num at h
  have normq : ‖q‖=‖p‖ := by rw [show q=p/z^i from rfl,norm_div,unit,div_one]
  have normc : ‖c‖=1 := by rw [show c=w*z^b from rfl,norm_mul,wu,unit,one_mul]
  have cn : c≠0 := by intro zero;rw [zero,norm_zero] at normc;norm_num at normc
  have zz : (z^b)^m=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,root.pow_eq_one,one_pow]
  have rc : c^m=w^m := by dsimp [c];rw [mul_pow,zz,mul_one]
  have away : c^(2*m)≠1 := by rw [Nat.mul_comm 2 m,pow_mul,rc,←pow_mul,Nat.mul_comm m 2];exact off
  have iso (t : ℕ) : dist q ((z^d)^t)=dist p (z^((i+d*t)%m)) := by
    rw [mod_pow root.pow_eq_one,Nat.add_comm i,pow_add,pow_mul,Complex.dist_eq,Complex.dist_eq]
    have id : (q-(z^d)^t)*z^i=p-(z^d)^t*z^i := by dsimp [q];field_simp [nz]
    rw [←id,norm_mul,unit,mul_one]
  refine ⟨q,c,root.pow_of_coprime d coprime,normc,away,div_ne_zero pn nz,fun e=>po (normq.symm.trans e),?_,iso,?_⟩
  · have eq:=iso 0
    simpa [FourSpokeChart.old,c,mod_pow root.pow_eq_one,first] using eq
  · intro h hh
    exact relabel hm root (root.pow_of_coprime d coprime) cn rc.symm hh

end Erdos132.ObserverPaletteReindex
#print axioms Erdos132.ObserverPaletteReindex.fold_chord
#print axioms Erdos132.ObserverPaletteReindex.relabel
#print axioms Erdos132.ObserverPaletteReindex.anchor
