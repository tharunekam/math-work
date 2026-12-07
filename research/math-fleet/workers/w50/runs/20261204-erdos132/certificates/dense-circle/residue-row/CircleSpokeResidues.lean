import CircleSpokeTable

namespace Erdos132.CircleSpokeResidues

open Erdos132.CircleSpokeTable

variable {p : ℕ} [Fact p.Prime]

/-- The positive padding controls the subtraction in Nat before reduction. -/
theorem subtraction_safe (x y u v : ZMod p) :
    x.val*v.val+y.val*u.val ≤ 1+x.val*y.val+2*p*p := by
  have h₁ := Nat.mul_le_mul (ZMod.val_lt x).le (ZMod.val_lt v).le
  have h₂ := Nat.mul_le_mul (ZMod.val_lt y).le (ZMod.val_lt u).le
  nlinarith

theorem code_value (x y u v : ZMod p) (conic : u*v=1) :
    lengthCode p x.val y.val u.val v.val = ((x-u)*(y-v)).val := by
  have cast : ((lengthCode p x.val y.val u.val v.val : ℕ) : ZMod p)=(x-u)*(y-v) := by
    simp only [lengthCode,ZMod.natCast_mod,Nat.cast_sub (subtraction_safe x y u v),Nat.cast_add,
      Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,ZMod.natCast_zmod_val,ZMod.natCast_self,
      mul_zero,zero_mul,add_zero]
    linear_combination -conic
  have lt : lengthCode p x.val y.val u.val v.val < p := Nat.mod_lt _ (Fact.out : p.Prime).pos
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt lt] using congrArg ZMod.val cast

theorem nonzero_inverse_power {x : ZMod p} (nz : x≠0) :
    x^(p-2)=x⁻¹ := by
  have hp := (Fact.out : p.Prime).two_le
  have prod : x^(p-2)*x=1 := by
    rw [←pow_succ,show p-2+1=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one nz
  calc
    x^(p-2) = (x^(p-2)*x)*x⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ nz,mul_one]
    _ = x⁻¹ := by rw [prod,one_mul]

theorem pinned_value (x d : ZMod p) (nx : x≠1) :
    pinnedCode p x.val d.val = (1+d*(x-1)⁻¹).val := by
  have hp := (Fact.out : p.Prime).two_le
  have safe : 1≤x.val+p := by omega
  have cast : ((pinnedCode p x.val d.val : ℕ) : ZMod p) = 1+d*(x-1)⁻¹ := by
    simp only [pinnedCode,ZMod.natCast_mod,Nat.cast_sub safe,Nat.cast_add,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_one,ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero]
    rw [nonzero_inverse_power (sub_ne_zero.mpr nx)]
  have lt : pinnedCode p x.val d.val<p := Nat.mod_lt _ (Fact.out : p.Prime).pos
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt lt] using congrArg ZMod.val cast

/-- The table searches every observer carrying the prescribed nonzero
old label at the normalized vertex 1. -/
theorem pinned_y (x y d : ZMod p) (nz : d≠0) (pin : (x-1)*(y-1)=d) :
    x.val≠1 ∧ pinnedCode p x.val d.val=y.val := by
  have nx : x≠1 := by intro h; apply nz; rw [←pin,h,sub_self,zero_mul]
  have hn : x.val≠1 := by
    intro h
    apply nx
    calc
      x=(x.val:ZMod p) := (ZMod.natCast_zmod_val x).symm
      _=1 := by rw [h]; simp
  refine ⟨hn,?_⟩
  rw [pinned_value x d nx,←pin]
  congr 1
  field_simp [sub_ne_zero.mpr nx] <;> ring

/-- The finite exceptional flag vanishes for every noncentral point
outside the full split unit conic, without a root-flag hypothesis. -/
theorem ordinary (s : Row) [Fact s.prime.Prime] (x y : ZMod s.prime)
    (center : (x,y)≠(0,0)) (off : x*y≠1) : exceptional s x.val y.val=false := by
  have nc : ¬(x.val=0 ∧ y.val=0) := by
    rintro ⟨hx,hy⟩
    apply center
    apply Prod.ext
    · exact (ZMod.natCast_zmod_val x).symm.trans (by rw [hx]; simp)
    · exact (ZMod.natCast_zmod_val y).symm.trans (by rw [hy]; simp)
  have unequal : x.val*y.val%s.prime≠1 := by
    intro h
    apply off
    have eh := congrArg (fun a : ℕ => (a : ZMod s.prime)) h
    simpa only [ZMod.natCast_mod,Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_one] using eh
  by_cases hx : x.val=0
  · have hy : y.val≠0 := fun h => nc ⟨hx,h⟩
    simp [exceptional,hx,hy,unequal]
  · simp [exceptional,hx,unequal]

theorem table_spokes (s : Row) [Fact s.prime.Prime] (cert : certified s=true)
    (x y d : ZMod s.prime) (old : d.val∈oldCodes s) (nz : d≠0)
    (pin : (x-1)*(y-1)=d) (center : (x,y)≠(0,0)) (off : x*y≠1) :
    hitCount s x.val y.val ≤ s.upper := by
  obtain ⟨hne,yp⟩ := pinned_y x y d nz pin
  have ord : exceptional s x.val (pinnedCode s.prime x.val d.val)=false := by
    rw [yp]
    exact ordinary s x y center off
  simpa only [yp] using certified_spokes s cert old (ZMod.val_lt x) hne ord

#print axioms Erdos132.CircleSpokeResidues.subtraction_safe
#print axioms Erdos132.CircleSpokeResidues.code_value
#print axioms Erdos132.CircleSpokeResidues.nonzero_inverse_power
#print axioms Erdos132.CircleSpokeResidues.pinned_y
#print axioms Erdos132.CircleSpokeResidues.ordinary
#print axioms Erdos132.CircleSpokeResidues.table_spokes

end Erdos132.CircleSpokeResidues
