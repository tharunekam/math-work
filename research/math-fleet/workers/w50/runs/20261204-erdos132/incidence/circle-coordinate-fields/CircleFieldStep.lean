import DiamondPhysical

namespace Erdos132.CircleFieldStep
open Finset
open scoped ComplexConjugate Classical

noncomputable def value (p x : ℂ) : ℂ := (((dist p x)^2 : ℝ):ℂ)
noncomputable def fresh (K : IntermediateField ℚ ℂ) (B : Finset ℂ) (p : ℂ) : Finset ℂ :=
  (B.filter (fun x => value p x∉K)).image (value p)
noncomputable def weight (K : IntermediateField ℚ ℂ) (p : ℂ) : ℕ :=
  if p/conj p∈K then 1 else 2

private theorem unit_ne {x:ℂ} (u:‖x‖=1) : x≠0 := by
  rintro rfl
  rw [norm_zero] at u
  exact zero_ne_one u

private theorem slope (p x y : ℂ) (xu:‖x‖=1) (yu:‖y‖=1) (ne:x≠y) :
    (value p x-value p y)/(x-y)=p/(x*y)-conj p := by
  unfold value
  rw [DiamondPhysical.square p x xu,DiamondPhysical.square p y yu]
  field_simp [unit_ne xu,unit_ne yu,sub_ne_zero.mpr ne] <;> ring

/-- Three known squared spokes to distinct unit sites recover their
observer by a rational expression in the sites and the squared lengths. -/
theorem three (K : IntermediateField ℚ ℂ) (p x y z : ℂ)
    (xk:x∈K) (yk:y∈K) (zk:z∈K) (xu:‖x‖=1) (yu:‖y‖=1) (zu:‖z‖=1)
    (xy:x≠y) (xz:x≠z) (yz:y≠z) (dx:value p x∈K) (dy:value p y∈K) (dz:value p z∈K) :
    p∈K := by
  let t := (value p x-value p y)/(x-y) - (value p x-value p z)/(x-z)
  have inK : t*(x*y*z)/(z-y)∈K := K.div_mem
    (K.mul_mem (K.sub_mem (K.div_mem (K.sub_mem dx dy) (K.sub_mem xk yk))
       (K.div_mem (K.sub_mem dx dz) (K.sub_mem xk zk))) (K.mul_mem (K.mul_mem xk yk) zk))
    (K.sub_mem zk yk)
  have exactValue : t*(x*y*z)/(z-y)=p := by
    dsimp only [t]
    rw [slope p x y xu yu xy,slope p x z xu zu xz]
    field_simp [unit_ne xu,unit_ne yu,unit_ne zu,sub_ne_zero.mpr yz.symm] <;> ring
  rwa [exactValue] at inK

/-- A repeated spoke determines the observer's conjugation ratio. -/
theorem repeated {p x y : ℂ} (pn:p≠0) (xu:‖x‖=1) (yu:‖y‖=1) (ne:x≠y)
    (eq:value p x=value p y) : p/conj p=x*y := by
  have conjugate : conj p≠0 := fun z => pn ((starRingEnd ℂ).injective (z.trans (map_zero _).symm))
  have s := slope p x y xu yu ne
  rw [eq,sub_self,zero_div] at s
  have qp : p/(x*y)=conj p := sub_eq_zero.mp s.symm
  have hit := (div_eq_iff (mul_ne_zero (unit_ne xu) (unit_ne yu))).mp qp
  apply (div_eq_iff conjugate).mpr
  rw [hit,mul_comm]

theorem old_sites (K : IntermediateField ℚ ℂ) (B : Finset ℂ) (p : ℂ) (outside:p∉K)
    (inside:∀x∈B,x∈K) (unit:∀x∈B,‖x‖=1) :
    (B.filter (fun x => value p x∈K)).card≤2 := by
  classical
  by_contra! many
  obtain ⟨x,y,z,xm,ym,zm,xy,xz,yz⟩ := two_lt_card_iff.mp many
  obtain ⟨xb,sx⟩ := mem_filter.mp xm
  obtain ⟨yb,sy⟩ := mem_filter.mp ym
  obtain ⟨zb,sz⟩ := mem_filter.mp zm
  exact outside (three K p x y z (inside _ xb) (inside _ yb) (inside _ zb)
    (unit _ xb) (unit _ yb) (unit _ zb) xy xz yz sx sy sz)

theorem row_two (B : Finset ℂ) (p d : ℂ) (pn:p≠0) (unit:∀x∈B,‖x‖=1) :
    (B.filter (fun x => value p x=d)).card≤2 := by
  classical
  by_contra! many
  obtain ⟨x,y,z,xm,ym,zm,xy,xz,yz⟩ := two_lt_card_iff.mp many
  obtain ⟨xb,sx⟩ := mem_filter.mp xm
  obtain ⟨yb,sy⟩ := mem_filter.mp ym
  obtain ⟨zb,sz⟩ := mem_filter.mp zm
  have first := repeated pn (unit _ xb) (unit _ yb) xy (sx.trans sy.symm)
  have second := repeated pn (unit _ xb) (unit _ zb) xz (sx.trans sz.symm)
  exact yz (mul_left_cancel₀ (unit_ne (unit _ xb)) (first.symm.trans second))

/-- A new observer contributes either one or two half-rows of
genuinely new squared distances over the current field. -/
theorem cost (K : IntermediateField ℚ ℂ) (B : Finset ℂ) (p : ℂ) (outside:p∉K)
    (inside:∀x∈B,x∈K) (unit:∀x∈B,‖x‖=1) :
    weight K p*(B.card-2)≤2*(fresh K B p).card := by
  classical
  let T := B.filter (fun x => value p x∉K)
  have pn : p≠0 := fun eq => outside (eq.symm ▸ K.zero_mem)
  have selected (x : ℂ) (hx:x∈T) : x∈B := (mem_filter.mp hx).1
  have old := old_sites K B p outside inside unit
  have total : (B.filter (fun x => value p x∈K)).card + T.card=B.card :=
    card_filter_add_card_filter_not (s:=B) _
  by_cases aligned : p/conj p∈K
  · have count : T.card≤2*(fresh K B p).card := by
      calc
        T.card=∑d∈fresh K B p,(T.filter (fun x => value p x=d)).card :=
          card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem (value p) (show x∈T from hx))
        _≤∑_∈fresh K B p,2 := sum_le_sum (fun d _ => row_two T p d pn (fun x hx => unit x (selected x hx)))
        _=_ := by simp [Nat.mul_comm]
    simp only [weight,if_pos aligned,one_mul]
    omega
  · have inject : (↑T:Set ℂ).InjOn (value p) := by
      intro x hx y hy eq
      by_contra different
      have xy := repeated pn (unit _ (selected _ hx)) (unit _ (selected _ hy)) different eq
      exact aligned (xy.symm ▸ K.mul_mem (inside _ (selected _ hx)) (inside _ (selected _ hy)))
    have card : (fresh K B p).card=T.card := card_image_of_injOn inject
    rw [weight,if_neg aligned,card]
    omega

/-- The one-generator case really contains the conjugate of the
observer in every extension containing that observer. -/
theorem one_generator {K L : IntermediateField ℚ ℂ} (le:K≤L) {p:ℂ} (pn:p≠0)
    (direction:p/conj p∈K) (pm:p∈L) : conj p∈L := by
  have cn : conj p≠0 := fun eq => pn ((starRingEnd ℂ).injective (eq.trans (map_zero _).symm))
  have eq : p/(p/conj p)=conj p := by field_simp [pn,cn] <;> ring
  rw [←eq]
  exact L.div_mem pm (le direction)

end Erdos132.CircleFieldStep
#print axioms Erdos132.CircleFieldStep.three
#print axioms Erdos132.CircleFieldStep.repeated
#print axioms Erdos132.CircleFieldStep.old_sites
#print axioms Erdos132.CircleFieldStep.row_two
#print axioms Erdos132.CircleFieldStep.cost
#print axioms Erdos132.CircleFieldStep.one_generator
