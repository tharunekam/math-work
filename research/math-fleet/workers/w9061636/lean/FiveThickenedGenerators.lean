import FiveSaturatedRelations

namespace BealCM.FiveFibre.FormalPicard
noncomputable section

/-- A single lift of a principal closed generator generates the horizontal
ideal at every thickening. The remainder stays in the same ideal. -/
theorem compatible_principal_lifts {B D:Type*} [CommRing B] [CommRing D]
    (red:B→+*D) (sur:Function.Surjective red) (π:B) (ker:RingHom.ker red=Ideal.span {π})
    (I:Ideal B) (sat:saturatedAt π I) (h:B) (hin:h∈I) (special:I.map red=Ideal.span {red h}) :
    ∀n:ℕ,∀x∈I,∃b z:B,z∈I ∧ x=h*b+π^n*z := by
  have step {x:B} (hx:x∈I) : ∃b z:B,z∈I ∧ x=h*b+π*z := by
    have H:=Ideal.mem_map_of_mem red hx
    rw [special,Ideal.mem_span_singleton] at H
    obtain ⟨v,hv⟩:=H
    obtain ⟨b,rfl⟩:=sur v
    have eq:red (x-h*b)=0:=by rw [map_sub,map_mul,hv,sub_self]
    obtain ⟨z,hz⟩:=Ideal.mem_span_singleton.mp (ker ▸ RingHom.mem_ker.mpr eq)
    have hzI:z∈I:=sat z (hz ▸ I.sub_mem hx (I.mul_mem_right _ hin))
    exact ⟨b,z,hzI,by linear_combination hz⟩
  intro n
  induction n with
  | zero=>intro x hx;exact ⟨0,x,hx,by ring⟩
  | succ n ih=>
    intro x hx
    obtain ⟨b,z,hz,ex⟩:=step hx
    obtain ⟨c,v,hv,ez⟩:=ih z hz
    exact ⟨b+π*c,v,hv,by rw [ex,ez]; ring⟩

/-- First-order expansion of arbitrary positive integer powers in a
commutative ring. The explicit square remainder is needed at every
successive mixed-characteristic thickening. -/
theorem power_first_order {B:Type*} [CommRing B] (x z v:B) (m:ℕ) :
    ∃w:B,(x+z*v)^(m+1)=x^(m+1)+z*((m+1:B)*x^m*v)+z^2*w := by
  induction m with
  | zero=>exact ⟨0,by simp; ring⟩
  | succ m ih=>
    obtain ⟨w,e⟩:=ih
    refine ⟨x*w+z*v*w+(m+1:B)*x^m*v^2,?_⟩
    rw [pow_succ (x+z*v) (m+1),e]
    push_cast
    ring

#print axioms compatible_principal_lifts
#print axioms power_first_order
end
end BealCM.FiveFibre.FormalPicard
