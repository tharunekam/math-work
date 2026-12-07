import OddPrimaryGeometry

namespace Erdos132.OddChordProducts

open AmbientTrace OddGridAxis PhysicalOddSpokes OddGridSpectrum OddSignedOrbit CyclotomicPowerWitness
open scoped Classical

variable {F : Type*} [Field F] [CharZero F]

/-- Doubling an angular root sends the associated squared chord x to x(4-x). -/
theorem chord_action (σ : F→+*F) {t : F} (ht : TraceDoubling.doubled σ t) :
    σ (2-t)=(2-t)*(4-(2-t)) := by
  change σ t=t^2-2 at ht
  rw [map_sub,map_ofNat,ht]
  ring

theorem products (σ : F→+*F) {a b c d : F} (an : a≠0) (bn : b≠0)
    (fa : σ a=a*(4-a)) (fb : σ b=b*(4-b)) (fc : σ c=c*(4-c)) (fd : σ d=d*(4-d))
    (eq : a*b=c*d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have conjugate := congrArg (fun x => σ x) eq
  rw [map_mul,map_mul,fa,fb,fc,fd] at conjugate
  have paired : (a*b)*((4-a)*(4-b))=(a*b)*((4-c)*(4-d)) := calc
    _ = (a*(4-a))*(b*(4-b)) := by ring
    _ = (c*(4-c))*(d*(4-d)) := conjugate
    _ = (c*d)*((4-c)*(4-d)) := by ring
    _ = _ := by rw [←eq]
  have sums : a+b=c+d := by
    have factors := mul_left_cancel₀ (mul_ne_zero an bn) paired
    linear_combination (eq - factors)/4
  have roots : (a-c)*(a-d)=0 := by linear_combination a*sums-eq
  rcases mul_eq_zero.mp roots with ac|ad
  · have h := sub_eq_zero.mp ac
    exact Or.inl ⟨h,by linear_combination sums-h⟩
  · have h := sub_eq_zero.mp ad
    exact Or.inr ⟨h,by linear_combination sums-h⟩

theorem lift_chord {q : ℕ} (K : Subfield ℂ) (σ : K→+*K)
    (valid : ∀t∈traces q,Trace K σ t) {d : ℂ} (hd : d∈chordBank q) :
    ∃h : d∈K,σ (⟨d,h⟩ : K)=(⟨d,h⟩ : K)*(4-(⟨d,h⟩ : K)) := by
  obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp hd
  obtain ⟨kt,act⟩ := valid t ht
  let T : K := ⟨t,kt⟩
  have e : d=2-t := by change 2+(-1)*t=d at eq;linear_combination -eq
  clear eq
  subst d
  have two : (2:ℂ)∈K := by simpa only [one_add_one_eq_two] using K.add_mem K.one_mem K.one_mem
  exact ⟨K.sub_mem two kt,chord_action σ (t:=T) act⟩

theorem physical {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    {a b c d : ℂ} (ha : a∈(chordBank q).erase 0) (hb : b∈(chordBank q).erase 0)
    (hc : c∈(chordBank q).erase 0) (hd : d∈(chordBank q).erase 0) (eq : a*b=c*d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have pos := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨σ,rule⟩ := physical_double hz odd
  let K := (circleField ζ).toSubfield
  let hom : K →+* K := σ.toRingEquiv.toRingHom
  have valids := valid_traces pos K hom (fun t ht => root_mem hz ((mem_grid pos).mp ht)) rule
  obtain ⟨ka,fa⟩ := lift_chord K hom valids (Finset.mem_of_mem_erase ha)
  obtain ⟨kb,fb⟩ := lift_chord K hom valids (Finset.mem_of_mem_erase hb)
  obtain ⟨kc,fc⟩ := lift_chord K hom valids (Finset.mem_of_mem_erase hc)
  obtain ⟨kd,fd⟩ := lift_chord K hom valids (Finset.mem_of_mem_erase hd)
  have an : (⟨a,ka⟩:K)≠0 := fun e => (Finset.mem_erase.mp ha).1 (congrArg Subtype.val e)
  have bn : (⟨b,kb⟩:K)≠0 := fun e => (Finset.mem_erase.mp hb).1 (congrArg Subtype.val e)
  rcases products hom an bn fa fb fc fd (Subtype.ext eq) with l|r
  · exact Or.inl ⟨congrArg Subtype.val l.1,congrArg Subtype.val l.2⟩
  · exact Or.inr ⟨congrArg Subtype.val r.1,congrArg Subtype.val r.2⟩

/-- A nonidentity scalar can carry at most one positive chord value back to
the positive chord spectrum of any odd regular polygon. -/
theorem scaled_overlap {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    {s : ℂ} (sn : s≠1) :
    (((chordBank q).erase 0)∩(((chordBank q).erase 0).image (fun x => s*x))).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨xo,xi⟩ := Finset.mem_inter.mp hx
  obtain ⟨yo,yi⟩ := Finset.mem_inter.mp hy
  obtain ⟨u,uo,ux⟩ := Finset.mem_image.mp xi
  obtain ⟨v,vo,vy⟩ := Finset.mem_image.mp yi
  have eq : x*v=y*u := by rw [←ux,←vy];ring
  rcases physical hz odd xo vo yo uo eq with h|h
  · exact h.1
  · have force : (s-1)*u=0 := by linear_combination ux+h.1
    exact (sn (sub_eq_zero.mp ((mul_eq_zero.mp force).resolve_right (Finset.mem_erase.mp uo).1))).elim

#print axioms scaled_overlap
#print axioms chord_action
#print axioms products
#print axioms lift_chord
#print axioms physical

end Erdos132.OddChordProducts
