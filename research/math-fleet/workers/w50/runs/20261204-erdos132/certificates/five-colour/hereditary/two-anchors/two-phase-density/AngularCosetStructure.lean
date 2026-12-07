import ThreeAngularCosets
import CircleRootEnclosure

namespace Erdos132.AngularCosetStructure
open Finset
open scoped Classical Pointwise

/-- A finite subgroup of nonzero complex numbers consists of all the roots
of unity of its order. Cardinality and Lagrange's theorem suffice. -/
theorem membership (H : Subgroup ℂˣ) [Fintype H] (u : ℂˣ) :
    u∈H ↔ u^(Fintype.card H)=1 := by
  classical
  let m:=Fintype.card H
  have positive : 0<m := Fintype.card_pos
  letI : NeZero m:=⟨positive.ne'⟩
  letI : Fintype (rootsOfUnity m ℂ):=RegularRingCoordinates.rootsFintype m
  let K:=(univ : Finset H).image (fun h=>(h:ℂˣ))
  let P:=(univ : Finset (rootsOfUnity m ℂ)).image (fun q=>(q:ℂˣ))
  have hp (h : H) : (h:ℂˣ)^m=1 := by
    have base : h^(Nat.card H)=1 := pow_card_eq_one'
    rw [Nat.card_eq_fintype_card] at base
    exact congrArg Subtype.val base
  have eq : K=P := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨h,_,rfl⟩:=mem_image.mp hx
      let q : rootsOfUnity m ℂ:=⟨h,(mem_rootsOfUnity m (h:ℂˣ)).mpr (hp h)⟩
      exact mem_image.mpr ⟨q,mem_univ _,rfl⟩
    · have sk : K.card=m := by simp [K,m,card_image_of_injective _ Subtype.val_injective]
      have sp : P.card=m := by
        rw [P,card_image_of_injective _ Subtype.val_injective,card_univ,←Nat.card_eq_fintype_card,Complex.card_rootsOfUnity]
      omega
  constructor
  · intro hu
    exact hp ⟨u,hu⟩
  · intro hu
    let v : rootsOfUnity m ℂ:=⟨u,(mem_rootsOfUnity m u).mpr hu⟩
    have key : u∈P:=mem_image.mpr ⟨v,mem_univ _,rfl⟩
    rw [←eq] at key
    obtain ⟨h,_,rfl⟩:=mem_image.mp key
    exact h.property

private theorem image_div (X : Finset ℂˣ) (m : ℕ) :
    (X/X).image (fun u=>u^m)=(X.image (fun u=>u^m))/(X.image (fun u=>u^m)) := by
  classical
  ext z
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩:=mem_image.mp h
    obtain ⟨u,hu,v,hv,rfl⟩:=mem_div.mp hq
    exact mem_div.mpr ⟨u^m,mem_image_of_mem _ hu,v^m,mem_image_of_mem _ hv,(div_pow u v m).symm⟩
  · intro h
    obtain ⟨_,hu,_,hv,rfl⟩:=mem_div.mp h
    obtain ⟨u,xu,rfl⟩:=mem_image.mp hu
    obtain ⟨v,xv,rfl⟩:=mem_image.mp hv
    exact mem_image.mpr ⟨u/v,mem_div.mpr ⟨u,xu,v,xv,rfl⟩,div_pow u v m⟩

private theorem product_closed {X : Finset ℂˣ} (nonempty : X.Nonempty)
    (closed : ∀a∈X/X,∀b∈X/X,a*b∈X/X) : ∀q∈X/X,q^(X/X).card=1 := by
  classical
  obtain ⟨u,hu⟩:=nonempty
  let Q:=X/X
  let H : Subgroup ℂˣ := {
    carrier:=(Q:Set ℂˣ)
    one_mem':=Finset.mem_div.mpr ⟨u,hu,u,hu,div_self _⟩
    mul_mem':=fun a b=>closed _ a _ b
    inv_mem':=fun a=>CircleMajority.inverse_mem_quotients X a
  }
  have card : Nat.card H=Q.card := by
    change Nat.card ↥Q=Q.card
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  intro q hq
  let a : H:=⟨q,hq⟩
  have power : a^(Nat.card H)=1 := pow_card_eq_one'
  rw [card] at power
  exact congrArg Subtype.val power

/-- Either the complete angular difference set is itself a finite group, or
there are exactly two observed cosets of the m-th roots and exactly three
whole cosets of differences. Both orders and their exact factor are retained. -/
theorem dichotomy (X : Finset ℂˣ) (nonempty : X.Nonempty) (budget : 15*(X/X).card≤23*X.card) :
    (∀q∈X/X,q^(X/X).card=1) ∨
    ∃m : ℕ, 0<m ∧ (X/X).card=3*m ∧ (X.image (fun u=>u^m)).card=2 ∧
      ∀q : ℂˣ, q∈X/X ↔ q^m∈(X.image (fun u=>u^m))/(X.image (fun u=>u^m)) := by
  classical
  obtain ⟨H,inst,Z,three,cover⟩:=ThreeAngularCosets.three X budget
  letI:=inst
  let m:=Fintype.card H
  have positive : 0<m := Fintype.card_pos
  let Q:=X/X
  let T:=X.image (fun u=>u^m)
  let D:=Q.image (fun q=>q^m)
  have projected : D=T/T := image_div X m
  have step (u : ℂˣ) (hu : u∈H) (q : ℂˣ) (hq : q∈Q) : u*q∈Q := by
    have h : q∈(H:Set ℂˣ)*(Z:Set ℂˣ) := cover.symm ▸ hq
    obtain ⟨t,ht,z,hz,eq⟩:=Set.mem_mul.mp h
    have next : u*q∈(H:Set ℂˣ)*(Z:Set ℂˣ) := Set.mem_mul.mpr ⟨u*t,H.mul_mem hu ht,z,hz,by rw [mul_assoc,eq]⟩
    exact cover ▸ next
  have saturated (u v : ℂˣ) (hv : v∈Q) (eq : u^m=v^m) : u∈Q := by
    have inside : u/v∈H := (membership H _).mpr (by rw [div_pow,eq,div_self])
    simpa only [div_mul_cancel] using step _ inside _ hv
  have few : D.card≤3 := by
    have sub : D⊆Z.image (fun z=>z^m) := by
      intro q hq
      obtain ⟨v,hv,rfl⟩:=mem_image.mp hq
      have h : v∈(H:Set ℂˣ)*(Z:Set ℂˣ) := cover.symm ▸ hv
      obtain ⟨t,ht,z,hz,rfl⟩:=Set.mem_mul.mp h
      refine mem_image.mpr ⟨z,hz,?_⟩
      rw [mul_pow,(membership H _).mp ht,one_mul]
    exact (card_le_card sub).trans (card_image_le.trans three)
  by_cases dense : 2*D.card<3*T.card
  · left
    apply product_closed nonempty
    intro a ha b hb
    have am : a^m∈T/T := projected ▸ mem_image_of_mem (fun q=>q^m) ha
    have bm : b^m∈T/T := projected ▸ mem_image_of_mem (fun q=>q^m) hb
    have closed:=CircleMajority.mul_mem_quotients T (by rwa [←projected]) am bm
    rw [←projected] at closed
    obtain ⟨v,hv,eq⟩:=mem_image.mp closed
    exact saturated (a*b) v hv ((mul_pow _ _ _).trans eq.symm)
  · right
    have tn : T.Nonempty:=nonempty.image _
    have two : T.card=2 := by
      have pos:=card_pos.mpr tn
      by_contra off
      have one : T.card=1 := by omega
      obtain ⟨u,eq⟩:=card_eq_one.mp one
      have single : D.card=1 := by rw [projected,eq];simp
      omega
    have threeD : D.card=3 := by omega
    have fiber (d : ℂˣ) (hd : d∈D) : (Q.filter (fun q=>q^m=d)).card=m := by
      obtain ⟨v,hv,dv⟩:=mem_image.mp hd
      let f : H ↪ ℂˣ:=⟨fun h=>(h:ℂˣ)*v,fun a b eq=>Subtype.ext (mul_right_cancel eq)⟩
      have eq : (univ : Finset H).map f=Q.filter (fun z=>z^m=d) := by
        ext u
        constructor
        · intro h
          obtain ⟨a,_,rfl⟩:=mem_map.mp h
          exact mem_filter.mpr ⟨step _ a.property v hv,by
            change ((a:ℂˣ)*v)^m=d
            rw [mul_pow,(membership H _).mp a.property,one_mul,dv]⟩
        · intro h
          obtain ⟨_,pow⟩:=mem_filter.mp h
          have factor : u/v∈H := (membership H _).mpr (by rw [div_pow,pow,dv,div_self])
          exact mem_map.mpr ⟨⟨u/v,factor⟩,mem_univ _,div_mul_cancel _ _⟩
      rw [←eq,card_map,card_univ]
    have tally : Q.card=∑d∈D,(Q.filter (fun q=>q^m=d)).card :=
      card_eq_sum_card_fiberwise (fun q hq=>mem_image_of_mem (fun z=>z^m) hq)
    have replace : (∑d∈D,(Q.filter (fun q=>q^m=d)).card)=∑_d∈D,m :=
      sum_congr rfl fiber
    rw [replace,sum_const,nsmul_eq_mul,threeD] at tally
    refine ⟨m,positive,tally,two,?_⟩
    intro q
    rw [←projected]
    refine ⟨fun h=>mem_image_of_mem _ h,?_⟩
    intro h
    obtain ⟨v,hv,pow⟩:=mem_image.mp h
    exact saturated q v hv pow.symm

end Erdos132.AngularCosetStructure
#print axioms Erdos132.AngularCosetStructure.membership
#print axioms Erdos132.AngularCosetStructure.dichotomy
