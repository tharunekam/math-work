import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic

namespace BealCM.FiveFibre.FormalPicard
noncomputable section

def saturatedAt {R:Type*} [CommRing R] (π:R) (I:Ideal R) : Prop :=
  ∀x:R,π*x∈I→x∈I

/-- Multiplying a saturated ideal by a function with nonzero reduction
preserves saturation. This holds on the entire integral surface. -/
theorem primitive_product_saturated {R k:Type*} [CommRing R] [IsDomain R]
    [CommRing k] [IsDomain k] (red:R→+*k) (π g:R) (hπ:π≠0)
    (ker:RingHom.ker red=Ideal.span {π}) (hg:red g≠0)
    (I:Ideal R) (hs:saturatedAt π I) :
    saturatedAt π (Ideal.span {g}*I) := by
  intro x hx
  obtain ⟨t,ht,he⟩:=Ideal.mem_span_singleton_mul.mp hx
  have hzero:red π=0:=by
    apply RingHom.mem_ker.mp
    rw [ker]
    exact Ideal.subset_span rfl
  have eq:=congrArg red he
  simp only [map_mul,hzero,zero_mul] at eq
  have ht0:= (mul_eq_zero.mp eq).resolve_left hg
  have htπ:t∈Ideal.span ({π}:Set R):=ker ▸ RingHom.mem_ker.mpr ht0
  obtain ⟨s,hst⟩:=Ideal.mem_span_singleton.mp htπ
  have hsi:s∈I:=hs s (hst ▸ ht)
  have ex:x=g*s:=mul_left_cancel₀ hπ (by
    calc π*x=g*t:=he.symm
         _=π*(g*s):=by rw [hst]; ring)
  exact Ideal.mem_span_singleton_mul.mpr ⟨s,hsi,ex.symm⟩

/-- A factor of a saturated nonzero principal product is saturated.
For conjugate horizontal ideals, the generator is the monic product
of their x-coordinate projection factors. -/
theorem factor_of_saturated_principal {R:Type*} [CommRing R] [IsDomain R]
    (π h:R) (hne:h≠0) (I J:Ideal R) (pair:I*J=Ideal.span {h})
    (sat:saturatedAt π (Ideal.span {h})) : saturatedAt π I := by
  intro x hx
  have bound:Ideal.span {x}*J≤Ideal.span {h}:=by
    apply Ideal.span_singleton_mul_le_iff.mpr
    intro z hz
    apply sat
    rw [←pair,←mul_assoc]
    exact Ideal.mul_mem_mul hx hz
  apply (Ideal.span_singleton_le_iff_mem _).mp
  apply (Ideal.span_singleton_mul_left_mono hne).mp
  calc Ideal.span {x}*Ideal.span {h}=(Ideal.span {x}*J)*I := by rw [←pair]; ac_rfl
       _≤Ideal.span {h}*I:=mul_le_mul' bound le_rfl
       _=I*Ideal.span {h}:=mul_comm _ _

private theorem cancel_power {R:Type*} [CommRing R] {π:R} {I:Ideal R} (s:saturatedAt π I)
    (n:ℕ) (x:R) (h:π^n*x∈I):x∈I := by
  induction n with
  | zero=>simpa using h
  | succ n ih=>
    apply ih
    apply s
    simpa only [pow_succ',mul_assoc] using h

/-- Two saturated integral ideals that agree after inverting the vertical
uniformizer agree before reduction. -/
theorem saturated_eq_of_generic_eq {R S:Type*} [CommRing R] [CommRing S] [Algebra R S]
    (π:R) [IsLocalization.Away π S] (I J:Ideal R)
    (hi:saturatedAt π I) (hj:saturatedAt π J)
    (eq:I.map (algebraMap R S)=J.map (algebraMap R S)) : I=J := by
  have step (M N:Ideal R) (hn:saturatedAt π N)
      (le:M.map (algebraMap R S)≤N.map (algebraMap R S)): M≤N := by
    intro x hx
    have mem:=le (Ideal.mem_map_of_mem (algebraMap R S) hx)
    obtain ⟨m,⟨n,rfl⟩,hm⟩:=(IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers π) S N x).mp mem
    exact cancel_power hn n x hm
  exact le_antisymm (step I J hj eq.le) (step J I hi eq.ge)

#print axioms primitive_product_saturated
#print axioms factor_of_saturated_principal
#print axioms saturated_eq_of_generic_eq
end
end BealCM.FiveFibre.FormalPicard
