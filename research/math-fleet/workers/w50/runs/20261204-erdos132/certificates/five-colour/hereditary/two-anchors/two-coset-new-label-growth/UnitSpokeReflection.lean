import Mathlib

namespace Erdos132.UnitSpokeReflection
open scoped ComplexConjugate

private theorem sq (p a : ℂ) : (dist p a : ℂ)^2 = (p-a)*(conj p-conj a) := by
  rw [←map_sub,Complex.dist_eq,Complex.mul_conj']
  norm_cast

private lemma unit_mul {a : ℂ} (ha : ‖a‖=1) : a*conj a=1 := by
  rw [Complex.mul_conj',ha]
  norm_num

private lemma unit_ne {a : ℂ} (ha : ‖a‖=1) : a≠0 := by
  intro h
  rw [h,norm_zero] at ha
  norm_num at ha

/-- Two unit-circle points give the same distance exactly when they coincide or
are interchanged by reflection about the line from the origin to the observer. -/
theorem chord_iff {p a b : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1) :
    dist p a=dist p b ↔ a=b ∨ a*b*conj p=p := by
  have diff : ((dist p b : ℂ)^2-(dist p a : ℂ)^2)*(a*b)=(a-b)*(a*b*conj p-p) := by
    rw [sq,sq]
    linear_combination b*(p-a)*unit_mul ha + a*(b-p)*unit_mul hb
  constructor
  · intro h
    rw [h,sub_self,zero_mul,eq_comm] at diff
    exact (mul_eq_zero.mp diff).imp sub_eq_zero.mp sub_eq_zero.mp
  · intro branches
    have zero : (a-b)*(a*b*conj p-p)=0 := by
      rcases branches with rfl|h
      · ring
      · rw [h,sub_self,mul_zero]
    have eq := (mul_eq_zero.mp (diff.trans zero)).resolve_right
      (mul_ne_zero (unit_ne ha) (unit_ne hb))
    have real : (dist p b)^2-(dist p a)^2=0 := by exact_mod_cast eq
    nlinarith [dist_nonneg p a,dist_nonneg p b]

theorem fiber_le_two (A : Finset ℂ) (unit : ∀a∈A,‖a‖=1)
    {p : ℂ} (pn : p≠0) (d : ℝ) : (A.filter (fun a=>dist p a=d)).card≤2 := by
  classical
  let F:=A.filter (fun a=>dist p a=d)
  change F.card≤2
  by_cases nonempty : F.Nonempty
  · obtain ⟨a,ha⟩:=nonempty
    obtain ⟨ina,ea⟩:=Finset.mem_filter.mp ha
    have an:=unit_ne (unit a ina)
    have cn : conj p≠0 := by simpa using pn
    have sub : F⊆{a,p/(a*conj p)} := by
      intro b hb
      obtain ⟨inb,eb⟩:=Finset.mem_filter.mp hb
      rcases (chord_iff (unit a ina) (unit b inb)).mp (ea.trans eb.symm) with same|reflect
      · simp [←same]
      · have eq : b=p/(a*conj p) := (eq_div_iff (mul_ne_zero an cn)).mpr (by
          linear_combination reflect)
        simp [eq]
    calc F.card≤({a,p/(a*conj p)} : Finset ℂ).card:=Finset.card_le_card sub
         _ ≤ 2 := by have h:=Finset.card_insert_le a ({p/(a*conj p)} : Finset ℂ);simpa using h
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

/-- A physical bound on missing sites from the number of distinct new lengths;
the comparison palette L can be arbitrary. -/
theorem missing_le_twice (A : Finset ℂ) (unit : ∀a∈A,‖a‖=1)
    {p : ℂ} (pn : p≠0) (L : Finset ℝ) :
    (A.filter (fun a=>dist p a∉L)).card ≤ 2*((A.image (dist p))\L).card := by
  classical
  let K:=(A.image (dist p))\L
  let F:=fun d : ℝ=>A.filter (fun a=>dist p a=d)
  have sub : A.filter (fun a=>dist p a∉L) ⊆ K.biUnion F := by
    intro a ha
    obtain ⟨ina,away⟩:=Finset.mem_filter.mp ha
    exact Finset.mem_biUnion.mpr ⟨dist p a,Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨a,ina,rfl⟩,away⟩,Finset.mem_filter.mpr ⟨ina,rfl⟩⟩
  calc
    _ ≤ (K.biUnion F).card := Finset.card_le_card sub
    _ ≤ ∑d∈K,(F d).card := Finset.card_biUnion_le
    _ ≤ ∑_d∈K,2 := Finset.sum_le_sum (fun d _=>fiber_le_two A unit pn d)
    _ = _ := by simp [K,Nat.mul_comm]

private lemma root_power {m : ℕ} {z : ℂ} (root : IsPrimitiveRoot z m) (j : ℕ) :
    (z^j)^m=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,root.pow_eq_one,one_pow]

theorem one_bank {m : ℕ} (hm : 0<m) {c p z : ℂ} (root : IsPrimitiveRoot z m)
    (cu : ‖c‖=1) (off : p^m≠(c^m)^2*(conj p)^m) :
    Function.Injective (fun i : Fin m=>dist p (c*z^i.val)) := by
  intro i j eq
  have unit (v : Fin m) : ‖c*z^v.val‖=1 := by
    rw [norm_mul,cu,norm_pow,root.norm'_eq_one hm.ne',one_pow,mul_one]
  rcases (chord_iff (unit i) (unit j)).mp eq with same|reflected
  · exact Fin.ext (root.pow_inj i.isLt j.isLt (mul_left_cancel₀ (unit_ne cu) same))
  · apply False.elim
    apply off
    calc
      p^m=((c*z^i.val)*(c*z^j.val)*conj p)^m := congrArg (fun t:ℂ=>t^m) reflected.symm
      _ = _ := by simp only [mul_pow,root_power root,mul_one];ring

/-- A noncentral observer cannot have a repeated distance within both cosets.
This applies to the unrotated physical distances at every polygon order. -/
theorem one_injective {m : ℕ} (hm : 0<m) {p z w : ℂ} (root : IsPrimitiveRoot z m)
    (wu : ‖w‖=1) (apart : w^(2*m)≠1) (pn : p≠0) :
    Function.Injective (fun i : Fin m=>dist p (z^i.val)) ∨
      Function.Injective (fun i : Fin m=>dist p (w*z^i.val)) := by
  by_cases same : p^m=(conj p)^m
  · right
    apply one_bank hm root wu
    intro e
    have cn : conj p≠0 := by simpa using pn
    have c : (w^m)^2=1 := by
      apply mul_right_cancel₀ (pow_ne_zero m cn)
      simpa only [one_mul] using e.symm.trans same
    apply apart
    rwa [Nat.mul_comm 2 m,pow_mul]
  · left
    simpa using one_bank hm root (c:=1) (by simp) (by simpa using same)

/-- A collision between the two cosets forces a different reflection axis. -/
theorem cross_axis {m : ℕ} (hm : 0<m) {p z w : ℂ} (root : IsPrimitiveRoot z m)
    (wu : ‖w‖=1) (apart : w^(2*m)≠1) (i j : Fin m)
    (eq : dist p (z^i.val)=dist p (w*z^j.val)) :
    p^m=w^m*(conj p)^m := by
  have unit (i : Fin m) : ‖z^i.val‖=1 := by
    rw [norm_pow,root.norm'_eq_one hm.ne',one_pow]
  rcases (chord_iff (unit i) (by rw [norm_mul,wu,unit,mul_one])).mp eq with same|reflected
  · exfalso
    have e:=congrArg (fun x:ℂ=>x^m) same
    simp only [mul_pow,root_power root,mul_one] at e
    apply apart
    rw [Nat.mul_comm 2 m,pow_mul,←e,one_pow]
  · calc
      p^m=((z^i.val)*(w*z^j.val)*conj p)^m := congrArg (fun x:ℂ=>x^m) reflected.symm
      _ = _ := by simp only [mul_pow,root_power root,one_mul,mul_one]

/-- Extend the set of missing sites to an exact-size marked set. -/
theorem mark_missing (A : Finset ℂ) (unit : ∀a∈A,‖a‖=1) {p : ℂ} (pn : p≠0)
    (L : Finset ℝ) (r : ℕ) (few : ((A.image (dist p))\L).card≤r)
    (room : 2*r≤A.card) :
    ∃B : Finset ℂ,B⊆A ∧ B.card=2*r ∧ ∀a∈A,a∉B→dist p a∈L := by
  classical
  let F:=A.filter (fun a=>dist p a∉L)
  have small : F.card≤2*r := (missing_le_twice A unit pn L).trans (Nat.mul_le_mul_left 2 few)
  obtain ⟨B,sub,ab,cnt⟩:=Finset.exists_subsuperset_card_eq (Finset.filter_subset _ A) small room
  refine ⟨B,ab,cnt,?_⟩
  intro x hx notin
  by_contra miss
  exact notin (sub (Finset.mem_filter.mpr ⟨hx,miss⟩))

/-- When the reflection axis crosses between the two cosets, each spoke on
one side is matched on the other. The same involution works in both directions. -/
theorem cross_matches {m : ℕ} (hm : 0<m) {p z w : ℂ} (root : IsPrimitiveRoot z m)
    (wu : ‖w‖=1) (pn : p≠0) (axis : p^m=w^m*(conj p)^m) (i : Fin m) :
    ∃j : Fin m,dist p (z^i.val)=dist p (w*z^j.val) ∧
      dist p (w*z^i.val)=dist p (z^j.val) := by
  letI : NeZero m:=⟨hm.ne'⟩
  have unit (i : ℕ) : ‖z^i‖=1 := by rw [norm_pow,root.norm'_eq_one hm.ne',one_pow]
  have wunit (i : ℕ) : ‖w*z^i‖=1 := by rw [norm_mul,wu,unit,mul_one]
  have cn : conj p≠0 := by simpa using pn
  let v:=p/(w*z^i.val*conj p)
  have vm : v^m=1 := by
    dsimp [v]
    rw [div_pow,mul_pow,mul_pow,root_power root,mul_one,axis,div_self]
    exact mul_ne_zero (pow_ne_zero m (unit_ne wu)) (pow_ne_zero m cn)
  obtain ⟨j,hj,e⟩:=root.eq_pow_of_pow_eq_one vm
  have eq : z^i.val*(w*z^j)*conj p=p := by
    rw [e]
    dsimp [v]
    field_simp [cn,unit_ne wu,unit_ne (unit i.val)] <;> ring
  refine ⟨⟨j,hj⟩,(chord_iff (unit i.val) (wunit j)).mpr (Or.inr eq),?_⟩
  exact (chord_iff (wunit i.val) (unit j)).mpr (Or.inr (by linear_combination eq))

noncomputable def bank {m : ℕ} (p c z : ℂ) : Finset ℝ :=
  Finset.univ.image (fun i : Fin m=>dist p (c*z^i.val))

theorem coincident_banks {m : ℕ} (hm : 0<m) {p z w : ℂ} (root : IsPrimitiveRoot z m)
    (wu : ‖w‖=1) (apart : w^(2*m)≠1) (pn : p≠0) (axis : p^m=w^m*(conj p)^m) :
    bank (m:=m) p 1 z=bank (m:=m) p w z ∧ (bank (m:=m) p 1 z).card=m := by
  classical
  have banks : bank (m:=m) p 1 z=bank (m:=m) p w z := by
    ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨j,e,_⟩:=cross_matches hm root wu pn axis i
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by simpa using e.symm⟩
    · intro h
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨j,_,e⟩:=cross_matches hm root wu pn axis i
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by simpa using e.symm⟩
  refine ⟨banks,?_⟩
  rcases one_injective hm root wu apart pn with a|b
  · have inj : Function.Injective (fun i : Fin m=>dist p (1*z^i.val)) := by simpa using a
    change (Finset.univ.image (fun i : Fin m=>dist p (1*z^i.val))).card=m
    rw [Finset.card_image_of_injective _ inj];simp
  · rw [banks]
    change (Finset.univ.image (fun i : Fin m=>dist p (w*z^i.val))).card=m
    rw [Finset.card_image_of_injective _ b];simp

/-- Every disjoint two-coset system has an off-circle observer with identical
spoke palettes on the two components. Consequently the optimal asymptotic
coefficient one in the number of new labels is attained. -/
theorem example_on_axis {m : ℕ} (hm : 0<m) {z w : ℂ} (root : IsPrimitiveRoot z m)
    (wu : ‖w‖=1) (apart : w^(2*m)≠1) :
    ∃p : ℂ,p≠0 ∧ ‖p‖≠1 ∧ bank (m:=m) p 1 z=bank (m:=m) p w z ∧
      (bank (m:=m) p 1 z).card=m := by
  have wn : w≠-1 := by
    intro e
    apply apart
    rw [e,pow_mul]
    norm_num
  let x:=1+w
  have xn : x≠0 := by intro e;apply wn;dsimp [x] at e;linear_combination e
  have axis : x=w*conj x := by
    dsimp [x]
    rw [map_add,map_one,mul_add,mul_one,unit_mul wu,add_comm]
  have make (p : ℂ) (nz : p≠0) (off : ‖p‖≠1) (ptr : p=w*conj p) :
      p≠0 ∧ ‖p‖≠1 ∧ bank (m:=m) p 1 z=bank (m:=m) p w z ∧ (bank (m:=m) p 1 z).card=m := by
    have pa : p^m=w^m*(conj p)^m := by simpa only [mul_pow] using congrArg (fun a:ℂ=>a^m) ptr
    exact ⟨nz,off,coincident_banks hm root wu apart nz pa⟩
  by_cases e : ‖x‖=1
  · refine ⟨2*x,make _ (mul_ne_zero (by norm_num) xn) (by rw [norm_mul,e,mul_one];norm_num) ?_⟩
    simp only [map_mul,map_ofNat]
    linear_combination 2*axis
  · exact ⟨x,make x xn e axis⟩

/-- Loss of one old spoke site costs at most one distinct label on an injective
coset. The old-site bound can be supplied by any geometric incidence theorem. -/
theorem fresh_lower {m : ℕ} (hm : 0<m) {p z w : ℂ} (root : IsPrimitiveRoot z m)
    (wu : ‖w‖=1) (apart : w^(2*m)≠1) (pn : p≠0) (L : Finset ℝ) (b : ℕ)
    (old₁ : (Finset.univ.filter (fun i : Fin m=>dist p (z^i.val)∈L)).card≤b)
    (old₂ : (Finset.univ.filter (fun i : Fin m=>dist p (w*z^i.val)∈L)).card≤b) :
    m≤b+(((bank (m:=m) p 1 z∪bank (m:=m) p w z)\L).card := by
  classical
  let U:=bank (m:=m) p 1 z∪bank (m:=m) p w z
  have aux (f : Fin m→ℝ) (inj : Function.Injective f) (into : ∀i,f i∈U)
      (few : (Finset.univ.filter (fun i=>f i∈L)).card≤b) : m≤b+(U\L).card := by
    have sub : (Finset.univ.filter (fun i=>f i∉L)).card≤(U\L).card :=
      Finset.card_le_card_of_injOn f (fun i hi=>Finset.mem_sdiff.mpr ⟨into i,(Finset.mem_filter.mp hi).2⟩) inj.injOn
    have add:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin m))) (fun i=>f i∈L)
    simp only [Finset.card_univ,Fintype.card_fin] at add
    omega
  rcases one_injective hm root wu apart pn with a|c
  · apply aux _ a _ old₁
    intro i
    apply Finset.mem_union_left
    simpa [bank] using (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩ :
      dist p (1*z^i.val)∈bank (m:=m) p 1 z)
  · apply aux _ c _ old₂
    intro i
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

end Erdos132.UnitSpokeReflection
#print axioms Erdos132.UnitSpokeReflection.chord_iff
#print axioms Erdos132.UnitSpokeReflection.fiber_le_two
#print axioms Erdos132.UnitSpokeReflection.missing_le_twice
#print axioms Erdos132.UnitSpokeReflection.one_bank
#print axioms Erdos132.UnitSpokeReflection.one_injective
#print axioms Erdos132.UnitSpokeReflection.cross_axis
#print axioms Erdos132.UnitSpokeReflection.mark_missing
#print axioms Erdos132.UnitSpokeReflection.cross_matches
#print axioms Erdos132.UnitSpokeReflection.coincident_banks
#print axioms Erdos132.UnitSpokeReflection.example_on_axis
#print axioms Erdos132.UnitSpokeReflection.fresh_lower
