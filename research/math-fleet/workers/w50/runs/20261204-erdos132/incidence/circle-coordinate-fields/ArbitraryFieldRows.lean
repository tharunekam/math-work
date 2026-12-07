import ArbitraryFieldSpokes

namespace Erdos132.ArbitraryFieldRows
open Finset CircleFieldStep ArbitraryFieldSpokes
open scoped ComplexConjugate Classical

def OutsideQuadratics (K : IntermediateField ℚ ℂ) (p : ℂ) := ¬QuadraticOver K p

private theorem outside {K : IntermediateField ℚ ℂ} {p:ℂ} (no : OutsideQuadratics K p) : p∉K := by
  intro pk
  apply no
  refine ⟨0,⟨-p^2,K.neg_mem (K.pow_mem pk 2)⟩,?_⟩
  change p^2+0*p+(-p^2)=0
  ring

private theorem sq (p x : ℂ) : value p x=(p-x)*conj (p-x) := by
  rw [value,dist_eq_norm,Complex.sq_norm,Complex.mul_conj]

/-- All partners of a fixed site across a repeated range are the
same reflection when the observer lies outside the coordinate field. -/
private theorem partner (K : IntermediateField ℚ ℂ) {p x y : ℂ} (out:p∉K) (xy:x≠y)
    (kx:x∈K) (ky:y∈K) (cx:conj x∈K) (cy:conj y∈K) {u v:K}
    (aff:conj p=(u:ℂ)*p+(v:ℂ)) (hit:value p x=value p y) : (u:ℂ)*y=conj x-(v:ℂ) := by
  let a := conj y-conj x+(u:ℂ)*(y-x)
  let b := (v:ℂ)*(y-x)+x*conj x-y*conj y
  have ka:a∈K := K.add_mem (K.sub_mem cy cx) (K.mul_mem u.property (K.sub_mem ky kx))
  have kb:b∈K := K.sub_mem (K.add_mem (K.mul_mem v.property (K.sub_mem ky kx)) (K.mul_mem kx cx)) (K.mul_mem ky cy)
  have eq : a*p+b=0 := by
    simp only [sq,map_sub,aff] at hit
    dsimp only [a,b]
    linear_combination hit
  have az:a=0 := by
    by_contra ne
    have recover:p=(-b)/a := (eq_div_iff ne).mpr (by linear_combination eq)
    exact out (recover.symm ▸ K.div_mem (K.neg_mem kb) ka)
  have bz : b=0 := by simpa only [az,zero_mul,zero_add] using eq
  have line : conj y=conj x-(u:ℂ)*(y-x) := by
    dsimp only [a] at az
    linear_combination az
  dsimp only [b] at bz
  rw [line] at bz
  have prod : (y-x)*((u:ℂ)*y+(v:ℂ)-conj x)=0 := by linear_combination bz
  have result := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr xy.symm)
  linear_combination result

theorem row_two (K : IntermediateField ℚ ℂ) (B : Finset ℂ) (p d : ℂ) (out:p∉K)
    (bk:∀x∈B,x∈K) (ck:∀x∈B,conj x∈K) : (B.filter (fun x => value p x=d)).card≤2 := by
  classical
  by_contra! many
  obtain ⟨x,y,z,xm,ym,zm,xy,xz,yz⟩ := two_lt_card_iff.mp many
  obtain ⟨xb,dx⟩ := mem_filter.mp xm
  obtain ⟨yb,dy⟩ := mem_filter.mp ym
  obtain ⟨zb,dz⟩ := mem_filter.mp zm
  obtain ⟨u,v,un,aff⟩ := bisector K p x y xy (bk _ xb) (bk _ yb) (ck _ xb) (ck _ yb) (dx.trans dy.symm)
  have first := partner K out xy (bk _ xb) (bk _ yb) (ck _ xb) (ck _ yb) aff (dx.trans dy.symm)
  have second := partner K out xz (bk _ xb) (bk _ zb) (ck _ xb) (ck _ zb) aff (dx.trans dz.symm)
  exact yz (mul_left_cancel₀ (fun e : (u:ℂ)=0 => un (Subtype.ext e)) (first.trans second.symm))

theorem old_one (K : IntermediateField ℚ ℂ) (B : Finset ℂ) (p : ℂ) (no:OutsideQuadratics K p)
    (bk:∀x∈B,x∈K) (ck:∀x∈B,conj x∈K) : (B.filter (fun x => value p x∈K)).card≤1 := by
  classical
  apply card_le_one.mpr
  intro x hx y hy
  by_contra ne
  obtain ⟨xb,dx⟩ := mem_filter.mp hx
  obtain ⟨yb,dy⟩ := mem_filter.mp hy
  exact no (two_old K p x y ne (bk _ xb) (bk _ yb) (ck _ xb) (ck _ yb) dx dy)

theorem old_injective (K : IntermediateField ℚ ℂ) (B : Finset ℂ) (p : ℂ) (no:OutsideQuadratics K p)
    (bk:∀x∈B,x∈K) (ck:∀x∈B,conj x∈K) {z:ℂ} (zb:z∈B) (dz:value p z∈K) :
    (↑B:Set ℂ).InjOn (value p) := by
  intro x hx y hy hit
  by_contra ne
  obtain ⟨u,v,un,aff⟩ := bisector K p x y ne (bk _ hx) (bk _ hy) (ck _ hx) (ck _ hy) hit
  exact no (old_and_repeated K p z (bk _ zb) (ck _ zb) dz un aff)

/-- A single known squared range puts the observer's conjugate in
every extension containing the observer and the two known coordinates. -/
theorem old_generator {K L:IntermediateField ℚ ℂ} (inc:K≤L) {p x:ℂ} (out:p∉K)
    (kx:x∈K) (cx:conj x∈K) (dx:value p x∈K) (pm:p∈L) : conj p∈L := by
  have ne:p≠x := fun e => out (e.symm ▸ kx)
  have refl : conj x+(value p x)/(p-x)=conj p := by
    rw [sq,map_sub]
    field_simp [sub_ne_zero.mpr ne] <;> ring
  exact refl ▸ L.add_mem (inc cx) (L.div_mem (inc dx) (L.sub_mem pm (inc kx)))

noncomputable def mirror {K : IntermediateField ℚ ℂ} (u v : K) (x : ℂ) : ℂ :=
  (conj x-(v:ℂ))/(u:ℂ)

/-- All repeated values across an arbitrary known core use a single
unit-slope affine reflection fixing the observer. The equivalence also
gives the geometric converse for every fixed ordered pair of sites. -/
theorem common_mirror (K:IntermediateField ℚ ℂ) (B:Finset ℂ) (p:ℂ) (out:p∉K)
    (bk:∀x∈B,x∈K) (ck:∀x∈B,conj x∈K) {x y:ℂ} (xb:x∈B) (yb:y∈B)
    (ne:x≠y) (same:value p x=value p y) :
    ∃u v:K,u≠0 ∧ ‖(u:ℂ)‖=1 ∧ mirror u v p=p ∧
     (∀a b:ℂ,dist (mirror u v a) (mirror u v b)=dist a b) ∧
     ∀a∈B,∀b∈B,a≠b → (value p a=value p b ↔ mirror u v a=b) := by
  obtain ⟨u,v,un,aff⟩ := bisector K p x y ne (bk _ xb) (bk _ yb) (ck _ xb) (ck _ yb) same
  have nzu : (u:ℂ)≠0 := fun h => un (Subtype.ext h)
  have first := partner K out ne (bk _ xb) (bk _ yb) (ck _ xb) (ck _ yb) aff same
  have second := partner K out ne.symm (bk _ yb) (bk _ xb) (ck _ yb) (ck _ xb) aff same.symm
  have dif : (u:ℂ)*(y-x)=conj (x-y) := by rw [map_sub]; linear_combination first-second
  have norms := congrArg (fun t:ℂ => ‖t‖) dif
  change ‖(u:ℂ)*(y-x)‖=‖conj (x-y)‖ at norms
  rw [norm_mul,Complex.norm_conj] at norms
  have unit : ‖(u:ℂ)‖=1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne.symm))
    exact norms.trans ((norm_sub_rev x y).trans (one_mul _).symm)
  have fixed : mirror u v p=p := by
    apply (div_eq_iff nzu).mpr
    linear_combination aff
  have isometry (a b:ℂ) : dist (mirror u v a) (mirror u v b)=dist a b := by
    have diff : mirror u v a-mirror u v b=conj (a-b)/(u:ℂ) := by
      rw [map_sub]
      dsimp only [mirror]
      ring
    rw [dist_eq_norm,dist_eq_norm,diff,norm_div,Complex.norm_conj,unit,div_one]
  refine ⟨u,v,un,unit,fixed,isometry,?_⟩
  intro a ab b bb diff
  constructor
  · intro eq
    have recovers := partner K out diff (bk _ ab) (bk _ bb) (ck _ ab) (ck _ bb) aff eq
    apply (div_eq_iff nzu).mpr
    linear_combination -recovers
  · intro matches
    have agree : dist p a=dist p b := by
      calc
        _=dist (mirror u v p) (mirror u v a) := (isometry p a).symm
        _=dist p b := by rw [fixed,matches]
    simp only [value,agree]

end Erdos132.ArbitraryFieldRows
#print axioms Erdos132.ArbitraryFieldRows.row_two
#print axioms Erdos132.ArbitraryFieldRows.old_one
#print axioms Erdos132.ArbitraryFieldRows.old_injective
#print axioms Erdos132.ArbitraryFieldRows.old_generator
#print axioms Erdos132.ArbitraryFieldRows.common_mirror
