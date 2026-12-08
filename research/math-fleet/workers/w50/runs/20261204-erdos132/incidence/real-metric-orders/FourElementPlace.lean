import MetricPhaseTrace
import FourElementTrace

namespace Erdos132.FourElementPlace

open Erdos132.MetricPhaseTrace

variable {K L : Type*} [Field K] [Field L]

def singlesAndPairs (S : Set K) : Set K :=
  S ∪ {z | ∃ u ∈ S, ∃ v ∈ S, z = u*v}

def uniformAt (S : Set K) (V : ValuationSubring K) (exponent : Nat) : Prop :=
  ∀ u ∈ S, ∃ a : V, (a : K) = u ∧ (IsLocalRing.residue V a)^exponent = 1

/-- A single extension place simultaneously chooses the cubic or the fifth-root
alternative for every measured phase. The target can be any copy of F₂ or F₄. -/
theorem lift (S : Set K) (nonzero : ∀ u ∈ S, u ≠ 0)
    (φ : traceRing (singlesAndPairs S) →+* L)
    (two : (2 : L) = 0) (fourth : ∀ t : L, t^4=t) :
    ∃ V : ValuationSubring K, (2 : IsLocalRing.ResidueField V) = 0 ∧
      (uniformAt S V 3 ∨ uniformAt S V 5) := by
  let P := singlesAndPairs S
  let T := traceRing P
  have proper : RingHom.ker φ ≠ ⊤ := by
    intro h
    have z : (1 : T) ∈ RingHom.ker φ := by rw [h]; exact Submodule.mem_top
    have bad : φ 1 = 0 := z
    exact one_ne_zero (by simpa only [map_one] using bad)
  obtain ⟨V, contains, killed⟩ :=
    Ideal.image_subset_nonunits_valuationSubring (RingHom.ker φ) proper
  let f : T →+* V := T.subtype.codRestrict V.toSubring (fun x => contains x.property)
  let red := IsLocalRing.residue V
  have zeroAt (t : T) (ht : t ∈ RingHom.ker φ) : red (f t)=0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    apply ValuationSubring.coe_mem_nonunits_iff.mp
    exact killed ⟨t,ht,rfl⟩
  have twoKer : (2 : T) ∈ RingHom.ker φ := by
    change φ (2 : T) = 0
    simpa using two
  have charTwo : (2 : IsLocalRing.ResidueField V)=0 := by
    simpa [red] using zeroAt (2:T) twoKer
  letI : CharP (IsLocalRing.ResidueField V) 2 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).2 charTwo
  have traceMem (u : K) (hu : u ∈ P) : u+u⁻¹ ∈ T :=
    Subring.subset_closure ⟨u,hu,rfl⟩
  have alternative (a : V) (hu : (a : K) ∈ P) (hn : (a : K) ≠ 0) :
      (red a)^3=1 ∨ (red a)^5=1 := by
    have tr := traceMem (a:K) hu
    have unit := trace_in_valuation_ring V (a:K) (contains tr)
    let b : V := ⟨(a:K)⁻¹,unit.2⟩
    let t : T := ⟨(a:K)+(a:K)⁻¹,tr⟩
    have ab : a*b=1 := Subtype.ext (mul_inv_cancel₀ hn)
    have rab : red a*red b=1 := by simpa only [map_mul,map_one] using congrArg red ab
    have nz : red a ≠ 0 := by
      intro h
      rw [h,zero_mul] at rab
      exact zero_ne_one rab
    have inv : red b=(red a)⁻¹ := by
      rw [← one_div]
      apply (eq_div_iff nz).2
      simpa only [mul_comm] using rab
    have ker : t^4-t ∈ RingHom.ker φ := by
      change φ (t^4-t) = 0
      rw [map_sub,map_pow,fourth,sub_self]
    have fixed : (red (f t))^4=red (f t) := by
      simpa only [map_sub,map_pow,sub_eq_zero] using zeroAt _ ker
    have split : f t = a+b := Subtype.ext rfl
    rw [split,map_add,inv] at fixed
    exact Erdos132.FourElementTrace.third_or_fifth nz fixed
  let W : Set (IsLocalRing.ResidueField V) :=
    {z | ∃ a : V, (a:K) ∈ S ∧ red a=z}
  have singles : ∀ z∈W,z^3=1 ∨ z^5=1 := by
    rintro z ⟨a,ha,rfl⟩
    exact alternative a (Or.inl ha) (nonzero _ ha)
  have pairs : ∀ x∈W,∀ y∈W,(x*y)^3=1 ∨ (x*y)^5=1 := by
    rintro x ⟨a,ha,rfl⟩ y ⟨b,hb,rfl⟩
    have member : ((a*b : V):K) ∈ P := Or.inr ⟨a,ha,b,hb,rfl⟩
    have nz : ((a*b : V):K) ≠ 0 := mul_ne_zero (nonzero _ ha) (nonzero _ hb)
    simpa only [map_mul] using alternative (a*b) member nz
  have transfer (k : Nat) (ok : ∀ z∈W,z^k=1) : uniformAt S V k := by
    intro u hu
    have inV := (trace_in_valuation_ring V u (contains (traceMem u (Or.inl hu)))).1
    let a : V := ⟨u,inV⟩
    exact ⟨a,rfl,ok (red a) ⟨a,hu,rfl⟩⟩
  exact ⟨V,charTwo,(Erdos132.FourElementTrace.uniform_exponent W singles pairs).imp
      (transfer 3) (transfer 5)⟩

#print axioms lift
end Erdos132.FourElementPlace
