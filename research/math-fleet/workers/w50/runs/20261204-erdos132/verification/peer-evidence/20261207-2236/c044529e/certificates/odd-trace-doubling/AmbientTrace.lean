import TraceInterpolation

namespace Erdos132.AmbientTrace

open TraceDoubling TraceInterpolation
open scoped Classical

variable {F : Type*} [Field F] [CharZero F]

def Trace (K : Subfield F) (σ : K→+*K) (x : F) : Prop :=
  ∃h : x∈K, doubled σ (⟨x,h⟩ : K)

def Power (K : Subfield F) (σ : K→+*K) (x : F) : Prop :=
  ∃h : x∈K, σ (⟨x,h⟩ : K)=(⟨x,h⟩ : K)^2

theorem affine_three (K : Subfield F) (σ : K→+*K) {a b x y z : F} (an : a≠0)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (hx : Trace K σ x) (hy : Trace K σ y) (hz : Trace K σ z)
    (ex : Trace K σ (a*x+b)) (ey : Trace K σ (a*y+b)) (ez : Trace K σ (a*z+b)) :
    a=1 ∧ b=0 := by
  obtain ⟨kx,dx⟩ := hx
  obtain ⟨ky,dy⟩ := hy
  obtain ⟨kz,dz⟩ := hz
  obtain ⟨ku,du⟩ := ex
  obtain ⟨kv,dv⟩ := ey
  obtain ⟨kw,dw⟩ := ez
  obtain ⟨ka,kb⟩ := affine_coefficients K kx ky xy ku kv
  let A : K := ⟨a,ka⟩
  let B : K := ⟨b,kb⟩
  let X : K := ⟨x,kx⟩
  let Y : K := ⟨y,ky⟩
  let Z : K := ⟨z,kz⟩
  obtain ⟨one,zero⟩ := affine_identity σ (a:=A) (b:=B) (x:=X) (y:=Y) (z:=Z)
    (fun eq => an (congrArg Subtype.val eq)) (fun eq => xy (congrArg Subtype.val eq))
    (fun eq => xz (congrArg Subtype.val eq)) (fun eq => yz (congrArg Subtype.val eq))
    dx dy dz du dv dw
  exact ⟨congrArg Subtype.val one,congrArg Subtype.val zero⟩

/-- The input field need not contain the observer coordinates. Three recorded
spokes recover every coefficient from elements of the selected subfield. -/
theorem arbitrary_spokes (K : Subfield F) (σ : K→+*K) (S : Finset F) {a b c : F}
    (ha : a≠0) (hb : b≠0) (site : ∀x∈S,x≠0 ∧ Power K σ x ∧ Trace K σ (spoke a b c x)) :
    S.card≤4 := by
  classical
  by_cases small : S.card≤2
  · omega
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := Finset.two_lt_card.mp (by omega : 2<S.card)
  obtain ⟨xn,⟨kx,_⟩,⟨fx,_⟩⟩ := site x hx
  obtain ⟨yn,⟨ky,_⟩,⟨fy,_⟩⟩ := site y hy
  obtain ⟨zn,⟨kz,_⟩,⟨fz,_⟩⟩ := site z hz
  obtain ⟨ka,kb,kc⟩ := spoke_coefficients K kx ky kz xn yn zn xy xz yz fx fy fz
  let A : K := ⟨a,ka⟩
  let B : K := ⟨b,kb⟩
  let C : K := ⟨c,kc⟩
  let lift (v : {v // v∈S}) : K := ⟨v.1,(site v.1 v.2).2.1.choose⟩
  let T := S.attach.image lift
  have inj : Function.Injective lift := by
    intro p q eq
    exact Subtype.ext (congrArg (fun w : K => (w : F)) eq)
  have same : T.card=S.card := by
    change (S.attach.image lift).card=_
    rw [Finset.card_image_of_injective _ inj,Finset.card_attach]
  rw [←same]
  apply at_most_four (a:=A) (b:=B) (c:=C) σ T (fun eq => ha (congrArg Subtype.val eq))
    (fun eq => hb (congrArg Subtype.val eq))
  intro p hp
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨ne,⟨_km,squared⟩,⟨_kf,hit⟩⟩ := site v.1 v.2
  exact ⟨fun eq => ne (congrArg Subtype.val eq),squared,hit⟩

noncomputable def bank (G : Finset F) (a b : F) : Finset F := G.image (fun t => a+b*t)

theorem banks_overlap (K : Subfield F) (σ : K→+*K) (G : Finset F) (valid : ∀t∈G,Trace K σ t)
    {a b u v : F} (bn : b≠0) (vn : v≠0) (different : ¬(a=u ∧ b=v)) :
    (bank G a b∩bank G u v).card≤2 := by
  classical
  by_contra! many
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := Finset.two_lt_card.mp many
  let w := b/v
  let k := (a-u)/v
  have select {d : F} (hd : d∈bank G a b∩bank G u v) :
      ∃t∈G,d=a+b*t ∧ Trace K σ (w*t+k) := by
    obtain ⟨l,r⟩ := Finset.mem_inter.mp hd
    obtain ⟨s,hs,left⟩ := Finset.mem_image.mp l
    obtain ⟨t,ht,right⟩ := Finset.mem_image.mp r
    have eq : w*s+k=t := by
      dsimp [w,k]
      field_simp [vn]
      linear_combination left-right
    refine ⟨s,hs,left.symm,?_⟩
    rw [eq]
    exact valid t ht
  obtain ⟨X,hX,Xx,tX⟩ := select hx
  obtain ⟨Y,hY,Yy,tY⟩ := select hy
  obtain ⟨Z,hZ,Zz,tZ⟩ := select hz
  have neq {d e s t : F} (u1 : d=a+b*s) (u2 : e=a+b*t) (de : d≠e) : s≠t := by
    intro st
    exact de (by rw [u1,u2,st])
  obtain ⟨one,zero⟩ := affine_three K σ (div_ne_zero bn vn)
    (neq Xx Yy xy) (neq Xx Zz xz) (neq Yy Zz yz)
    (valid X hX) (valid Y hY) (valid Z hZ) tX tY tZ
  have bEq : b=v := by
    change b/v=1 at one
    simpa using (div_eq_iff vn).mp one
  have aEq : a=u := by
    change (a-u)/v=0 at zero
    have e := (div_eq_iff vn).mp zero
    exact sub_eq_zero.mp (by simpa using e)
  exact different ⟨aEq,bEq⟩

#print axioms affine_three
#print axioms arbitrary_spokes
#print axioms banks_overlap

end Erdos132.AmbientTrace
