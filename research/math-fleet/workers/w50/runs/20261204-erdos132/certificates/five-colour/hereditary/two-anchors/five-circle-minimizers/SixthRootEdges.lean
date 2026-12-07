import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

namespace Erdos132.SixthRootEdges
open Finset
open scoped Classical Pointwise

private theorem inv_ratio {G : Type*} [CommGroup G] (S : Finset G) {u : G} (hu : u∈S/S) :
    u⁻¹∈S/S := by
  classical
  obtain ⟨a,ha,b,hb,rfl⟩:=mem_div.mp hu
  exact mem_div.mpr ⟨b,hb,a,ha,by simp [div_eq_mul_inv,mul_comm]⟩

private theorem different_fibers {G : Type*} [CommGroup G] {U V : Finset G} {a b : G}
    (hu : ∀x∈U,x^6=a) (hv : ∀x∈V,x^6=b) (ne : a≠b) : Disjoint U V :=
  disjoint_left.mpr (fun x hU hV=>ne ((hu x hU).symm.trans (hv x hV)))

/-- Two distinct step edges 1,z and w,wz in a set with at most seven
quotients force the relative phase w to be a twelfth root. -/
theorem separated {G : Type*} [CommGroup G] (S : Finset G) {z w : G}
    (prim : IsPrimitiveRoot z 6) (one : 1∈S) (step : z∈S) (base : w∈S)
    (next : w*z∈S) (bound : (S/S).card≤7) : w^12=1 := by
  classical
  by_contra bad
  have nz : z≠1 := by
    intro e
    have d:=prim.dvd_of_pow_eq_one (show z^1=1 by simpa using e)
    omega
  have zinv : z≠z⁻¹ := by
    intro e
    have sq : z^2=1 := calc
      _=z*z := pow_two z
      _=z⁻¹*z := congrArg (fun x=>x*z) e
      _=1 := by simp
    have d:=prim.dvd_of_pow_eq_one sq
    omega
  have sixth : w^6≠1 := by
    intro e
    apply bad
    calc
      w^12=(w^6)^2 := by rw [←pow_mul]
      _=1 := by rw [e,one_pow]
  have different : w^6≠(w^6)⁻¹ := by
    intro e
    apply bad
    calc
      w^12=w^6*w^6 := (pow_add w 6 6)
      _=(w^6)⁻¹*w^6 := congrArg (fun u=>u*w^6) e
      _=1 := by simp
  let V : Finset G:={1,z,z⁻¹}
  let W:=V.image (fun x=>w*x)
  let I:=W.image Inv.inv
  have v3 : V.card=3 := by
    have invne : z⁻¹≠1 := by simpa using nz
    simp [V,nz,nz.symm,zinv,invne,invne.symm]
  have w3 : W.card=3 := by rw [W,card_image_of_injective _ (fun _ _ eq=>mul_left_cancel eq),v3]
  have i3 : I.card=3 := by rw [I,card_image_of_injective _ inv_injective,w3]
  have hv (x : G) (hx : x∈V) : x^6=1 := by
    simp only [V,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp [prim.pow_eq_one]
  have hw (x : G) (hx : x∈W) : x^6=w^6 := by
    obtain ⟨v,hh,rfl⟩:=mem_image.mp hx
    rw [mul_pow,hv v hh,mul_one]
  have hi (x : G) (hx : x∈I) : x^6=(w^6)⁻¹ := by
    obtain ⟨v,hh,rfl⟩:=mem_image.mp hx
    simpa only [inv_pow,hw v hh]
  have qV : V⊆S/S := by
    intro x hx
    simp only [V,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact mem_div.mpr ⟨1,one,1,one,by simp⟩
    · exact mem_div.mpr ⟨z,step,1,one,by simp⟩
    · exact mem_div.mpr ⟨1,one,z,step,by simp⟩
  have qW : W⊆S/S := by
    intro x hx
    obtain ⟨v,hv',rfl⟩:=mem_image.mp hx
    simp only [V,mem_insert,mem_singleton] at hv'
    rcases hv' with rfl|rfl|rfl
    · exact mem_div.mpr ⟨w,base,1,one,by simp⟩
    · exact mem_div.mpr ⟨w*z,next,1,one,by simp⟩
    · exact mem_div.mpr ⟨w,base,z,step,by simp [div_eq_mul_inv]⟩
  have qI : I⊆S/S := by
    intro x hx
    obtain ⟨v,hh,rfl⟩:=mem_image.mp hx
    exact inv_ratio S (qW hh)
  have vi := different_fibers hv hi (show (1:G)≠(w^6)⁻¹ from (by simpa using sixth.symm))
  have wi := different_fibers hw hi different
  have vu := different_fibers hv hw sixth.symm
  have cross : Disjoint (V∪W) I := (disjoint_union_left.mpr ⟨vi,wi⟩)
  have count:=card_le_card (union_subset (union_subset qV qW) qI)
  rw [card_union_of_disjoint cross,card_union_of_disjoint vu,v3,w3,i3] at count
  omega

/-- Three consecutive sites along a primitive sixth-root orbit leave no
room for a point from another orbit when there are at most seven quotients. -/
theorem adjacent {G : Type*} [CommGroup G] (S : Finset G) {z w : G}
    (prim : IsPrimitiveRoot z 6) (one : 1∈S) (step : z∈S) (two : z^2∈S)
    (base : w∈S) (bound : (S/S).card≤7) : w^6=1 := by
  classical
  by_contra bad
  let E : Finset (Fin 6):={0,1,2,4,5}
  let F : Finset (Fin 6):={0,1,2}
  let J:=E.image (fun i=>z^i.val)
  let K:=F.image (fun i=>w/z^i.val)
  have po : Function.Injective (fun i : Fin 6=>z^i.val) :=
    fun i j h=>Fin.ext (prim.pow_inj i.isLt j.isLt h)
  have pd : Function.Injective (fun i : Fin 6=>w/z^i.val) := by
    intro i j eq
    rw [div_eq_mul_inv,div_eq_mul_inv] at eq
    exact po (inv_injective (mul_left_cancel eq))
  have cj : J.card=5 := by rw [J,card_image_of_injective _ po];decide
  have ck : K.card=3 := by rw [K,card_image_of_injective _ pd];decide
  have reverse2 : z^4=1/z^2 := by
    have h : z^4*z^2=(1/z^2)*z^2 := by rw [←pow_add];simpa using prim.pow_eq_one
    exact mul_right_cancel h
  have reverse1 : z^5=1/z := by
    have h : z^5*z=(1/z)*z := calc
      _=z^6 := (pow_succ z 5).symm
      _=_ := by rw [prim.pow_eq_one];simp
    exact mul_right_cancel h
  have qj : J⊆S/S := by
    intro x hx
    obtain ⟨i,ei,rfl⟩:=mem_image.mp hx
    fin_cases i
    · exact mem_div.mpr ⟨1,one,1,one,by simp⟩
    · exact mem_div.mpr ⟨z,step,1,one,by simp⟩
    · exact mem_div.mpr ⟨z^2,two,1,one,by simp⟩
    · simp [E] at ei
    · exact mem_div.mpr ⟨1,one,z^2,two,reverse2.symm⟩
    · exact mem_div.mpr ⟨1,one,z,step,reverse1.symm⟩
  have qk : K⊆S/S := by
    intro x hx
    obtain ⟨i,fi,rfl⟩:=mem_image.mp hx
    have old : z^i.val∈S := by
      simp only [F,mem_insert,mem_singleton] at fi
      rcases fi with rfl|rfl|rfl
      · simpa using one
      · simpa using step
      · exact two
    exact mem_div.mpr ⟨w,base,z^i.val,old,rfl⟩
  have root (m : Nat) : (z^m)^6=1 := calc
    _=(z^6)^m := by simp only [←pow_mul];rw [Nat.mul_comm]
    _=1 := by rw [prim.pow_eq_one,one_pow]
  have jpow (x : G) (hx : x∈J) : x^6=1 := by
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    exact root i.val
  have kpow (x : G) (hx : x∈K) : x^6=w^6 := by
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    rw [div_pow,root,div_one]
  have dis:=different_fibers jpow kpow bad.symm
  have count:=card_le_card (union_subset qj qk)
  rw [card_union_of_disjoint dis,cj,ck] at count
  omega

/-- Translation of a finite configuration in an abelian group preserves
the entire quotient set. -/
theorem translated_quotients {G : Type*} [CommGroup G] (S : Finset G) (a : G) :
    (S.image (fun x=>x/a))/(S.image (fun x=>x/a))=S/S := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨_,hx,_,hy,rfl⟩:=mem_div.mp ht
    obtain ⟨x,xs,rfl⟩:=mem_image.mp hx
    obtain ⟨y,ys,rfl⟩:=mem_image.mp hy
    exact mem_div.mpr ⟨x,xs,y,ys,by group⟩
  · intro ht
    obtain ⟨x,xs,y,ys,rfl⟩:=mem_div.mp ht
    exact mem_div.mpr ⟨x/a,mem_image_of_mem _ xs,y/a,mem_image_of_mem _ ys,by group⟩

private theorem twelve_of_six {G : Type*} [CommGroup G] {x : G} (root : x^6=1) :
    x^12=1 := calc
  _=(x^6)^2 := by rw [←pow_mul]
  _=1 := by rw [root,one_pow]

/-- Exhaust the possible incidences of two distinct oriented sixth-root
steps on four sites. The result is a containment theorem for all four sites,
including the fourth arbitrary site when the two selected edges meet. -/
theorem four_sites {G : Type*} [CommGroup G] (S : Finset G) {z w : G}
    (prim : IsPrimitiveRoot z 6) (one : 1∈S) (step : z∈S) (base : w∈S)
    (next : w*z∈S) (diff : w≠1) (size : S.card=4) (bound : (S/S).card≤7) :
    ∀x∈S,x^12=1 := by
  classical
  have z1 : z≠1 := by
    intro e
    have fail:=prim.dvd_of_pow_eq_one (show z^1=1 by simpa using e)
    omega
  by_cases forward : w=z
  · subst w
    have square : z^2∈S := by simpa only [pow_two] using next
    exact fun x hx=>twelve_of_six (adjacent S prim one step square hx bound)
  by_cases backward : w*z=1
  · let T:=S.image (fun s=>s/w)
    have shift (x : G) (hx : x∈S) : x/w∈T := mem_image_of_mem _ hx
    have oneT : (1:G)∈T := by simpa only [div_self] using shift w base
    have zT : z∈T := by
      have eq : w*z/w=z := by simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
      exact eq ▸ shift (w*z) next
    have invw : w⁻¹=z := calc
      _=w⁻¹*(w*z) := by rw [backward,mul_one]
      _=z := by group
    have wPower : w^6=1 := by
      have p : (w⁻¹)^6=1 := invw.symm ▸ prim.pow_eq_one
      simpa using p
    have zz : z^2∈T := by
      have eq : z/w=z^2 := by rw [div_eq_mul_inv,invw,pow_two]
      exact eq ▸ shift z step
    have tbound : (T/T).card≤7 := by rw [T,translated_quotients];exact bound
    intro x hx
    have rel:=adjacent T prim oneT zT zz (shift x hx) tbound
    apply twelve_of_six
    calc
      _=(x/w*w)^6 := by rw [div_mul_cancel]
      _=1 := by rw [mul_pow,rel,wPower,one_mul]
  have wPow:=separated S prim one step base next bound
  have wz_z : w*z≠z := by intro e;exact diff (mul_right_cancel (e.trans (one_mul z).symm))
  have wz_w : w*z≠w := by intro e;exact z1 (mul_left_cancel (e.trans (mul_one w).symm))
  let T : Finset G:={1,z,w,w*z}
  have inS : T⊆S := by
    intro x hx
    simp only [T,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have tsize : T.card=4 := by
    simp [T,z1,z1.symm,diff,diff.symm,forward,forward.symm,backward,backward.symm,wz_z,wz_z.symm,wz_w,wz_w.symm]
  have eq : T=S := eq_of_subset_of_card_le inS (by omega)
  intro x hx
  rw [←eq] at hx
  simp only [T,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact one_pow _
  · exact twelve_of_six prim.pow_eq_one
  · exact wPow
  · rw [mul_pow,wPow,twelve_of_six prim.pow_eq_one,one_mul]

end Erdos132.SixthRootEdges
#print axioms Erdos132.SixthRootEdges.translated_quotients
#print axioms Erdos132.SixthRootEdges.four_sites
#print axioms Erdos132.SixthRootEdges.separated
#print axioms Erdos132.SixthRootEdges.adjacent
