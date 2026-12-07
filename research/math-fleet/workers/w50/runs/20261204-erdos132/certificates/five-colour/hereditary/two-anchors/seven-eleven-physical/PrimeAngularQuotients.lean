import Mathlib.Combinatorics.Additive.VerySmallDoubling
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination

namespace Erdos132.PrimeAngularQuotients
open Finset
open scoped Classical Pointwise goldenRatio

/-- A prime-order angular difference set whose growth is at most 11/7 is
the prime-order subgroup when it has more than six elements. -/
theorem powers {G : Type*} [CommGroup G] (X : Finset G) {p : ℕ}
    (prime : p.Prime) (large : 6<p) (size : (X/X).card=p)
    (budget : 7*(X/X).card≤11*X.card) : ∀q∈X/X,q^p=1 := by
  classical
  let Q:=X/X
  have sizeQ : Q.card=p:=size
  have phi : (11/7:ℝ)<φ := by
    by_contra h
    have bound : φ≤11/7 := le_of_not_gt h
    have pos : (0:ℝ)≤φ+4/7 := by linarith [Real.goldenRatio_pos]
    nlinarith only [mul_nonneg (sub_nonneg.mpr bound) pos,Real.goldenRatio_sq]
  have denom : (φ-(11/7:ℝ))*((11/7:ℝ)-ψ)=5/49 := by
    linear_combination -Real.goldenRatio_mul_goldenConj+(11/7:ℝ)*Real.goldenRatio_add_goldenConj
  have cast : 7*((X/X).card:ℝ)≤11*(X.card:ℝ) := by exact_mod_cast budget
  have direct : ((X*X⁻¹).card : ℝ)≤(11/7:ℝ)*X.card := by
    have eq : X*X⁻¹=X/X := (div_eq_mul_inv X X).symm
    rw [eq];linarith
  have reverse : ((X⁻¹*X).card : ℝ)≤(11/7:ℝ)*X.card := by rw [mul_comm X⁻¹ X]; exact direct
  obtain ⟨H,inst,Z,number,cover⟩ := Finset.doubling_lt_golden_ratio
    (A:=X) (by norm_num : (1:ℝ)<11/7) phi reverse direct
  letI := inst
  have cz : Z.card<p := by
    rw [denom] at number
    have cap : (Z.card:ℝ)≤33/5 := by convert number using 1 <;> norm_num
    have small : Z.card<7 := by exact_mod_cast (show (Z.card:ℝ)<7 by linarith)
    omega
  have identity : (H:Set G)*(Z:Set G)=(Q:Set G) := by
    simpa only [Q,div_eq_mul_inv,Finset.coe_mul,Finset.coe_inv] using cover
  obtain ⟨x,hx⟩:=card_pos.mp (by rw [size] at budget;omega : 0<X.card)
  have one : (1:G)∈Q := Finset.mem_div.mpr ⟨x,hx,x,hx,div_self _⟩
  have stable (u : G) (hu : u∈H) (v : G) (hv : v∈Q) : u*v∈Q := by
    have hin : v∈(H:Set G)*(Z:Set G) := identity.symm ▸ hv
    obtain ⟨a,ha,b,hb,eq⟩:=Set.mem_mul.mp hin
    have hit : u*v∈(H:Set G)*(Z:Set G) := Set.mem_mul.mpr
      ⟨u*a,H.mul_mem hu ha,b,hb,by rw [mul_assoc,eq]⟩
    exact identity ▸ hit
  obtain ⟨h,hh,ne⟩ : ∃h∈H,h≠(1:G) := by
    by_contra! trivial
    have sub : Q⊆Z := by
      intro v hv
      have natural : v∈(H:Set G)*(Z:Set G) := identity.symm ▸ hv
      obtain ⟨a,ha,b,hb,eq⟩:=Set.mem_mul.mp natural
      rw [trivial a ha,one_mul] at eq
      exact eq ▸ hb
    have cap:=card_le_card sub
    omega
  let f : G ↪ G:=⟨fun a=>h*a,fun _ _ e=>mul_left_cancel e⟩
  have perm : Q.map f=Q := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨a,ha,rfl⟩:=mem_map.mp hy
      exact stable _ hh _ ha
    · rw [card_map]
  have equality : (∏u∈Q,h*u)=(∏u∈Q,u) := calc
    _=(∏v∈Q.map f,v) := by simp [f]
    _=_ := by rw [perm]
  have cleanup : h^p*(∏u∈Q,u)=(∏u∈Q,u) := by
    simpa only [prod_mul_distrib,prod_const,sizeQ] using equality
  have power : h^p=1 := mul_right_cancel (cleanup.trans (one_mul _).symm)
  have order : orderOf h=p := ((Nat.dvd_prime prime).mp
      (orderOf_dvd_of_pow_eq_one power)).resolve_left (fun e=>ne (orderOf_eq_one_iff.mp e))
  have primitive : IsPrimitiveRoot h p := by rw [←order];exact IsPrimitiveRoot.orderOf h
  let vals:=(univ : Finset (Fin p)).image (fun j=>h^j.val)
  have small (j : Fin p) : h^j.val∈Q := by
    simpa only [mul_one] using stable (h^j.val) (H.pow_mem hh _) 1 one
  have coverQ : vals=Q := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨j,_,rfl⟩:=mem_image.mp hv
      exact small j
    · have inj : Function.Injective (fun j : Fin p=>h^j.val) :=
        fun u v eq=>Fin.ext (primitive.pow_inj u.isLt v.isLt eq)
      rw [show vals.card=p by simp [vals,card_image_of_injective _ inj],sizeQ]
  intro q hq
  change q∈Q at hq
  rw [←coverQ] at hq
  obtain ⟨j,_,rfl⟩:=mem_image.mp hq
  calc
    _=(h^p)^j.val := by simp only [←pow_mul];rw [Nat.mul_comm]
    _=1 := by rw [power,one_pow]

end Erdos132.PrimeAngularQuotients
#print axioms Erdos132.PrimeAngularQuotients.powers
