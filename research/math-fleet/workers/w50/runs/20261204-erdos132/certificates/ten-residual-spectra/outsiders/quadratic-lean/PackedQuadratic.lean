import ResidualPageBindings
import ActualObserverSpecialization
import Mathlib.Tactic.LinearCombination

namespace Erdos132.PackedQuadratic
open Erdos132.QuadraticPages (RawChart plus minus product scaled)

def encode (p a b : ℕ) : ℕ := a%p+p*(b%p)
def parts (p x : ℕ) : ZMod p×ZMod p := ((x%p : ℕ),(x/p : ℕ))

theorem parts_encode {p : ℕ} [NeZero p] (a b : ℕ) :
    parts p (encode p a b)=((a:ZMod p),(b:ZMod p)) := by
  have hp:=NeZero.pos p
  simp [parts,encode,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (Nat.mod_lt a hp)]

theorem parts_injective {p x y : ℕ} [NeZero p] (hx : x<p*p) (hy : y<p*p)
    (same : parts p x=parts p y) : x=y := by
  have hp:=NeZero.pos p
  have xsmall : x/p<p := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using hx)
  have ysmall : y/p<p := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using hy)
  have left:=congrArg (fun z:ZMod p×ZMod p=>z.1.val) same
  have right:=congrArg (fun z:ZMod p×ZMod p=>z.2.val) same
  simp only [parts,ZMod.val_natCast,Nat.mod_mod] at left
  simp only [parts,ZMod.val_natCast,Nat.mod_eq_of_lt xsmall,Nat.mod_eq_of_lt ysmall] at right
  exact ((Nat.mod_add_div x p).symm.trans
    (congrArg₂ (fun a b:ℕ=>a+p*b) left right)).trans (Nat.mod_add_div y p)

section basis
variable {F K : Type*} [Field F] [Field K] (ι : F →+* K) (w : K)
def read (z : F×F) : K := ι z.1+ι z.2*w

theorem basis_injective (apart : ∀ t : F,ι t≠w) : Function.Injective (read ι w) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ same
  change ι a+ι b*w=ι c+ι d*w at same
  by_cases eq : b=d
  · subst d
    exact Prod.ext (ι.injective (add_right_cancel same)) rfl
  · have nz : ι (d-b)≠0 := by
      intro h
      have z : d-b=0 := ι.injective (by simpa only [map_zero] using h)
      exact eq (sub_eq_zero.mp z).symm
    have div : ι (a-c)=w*ι (d-b) := by
      rw [map_sub,map_sub]
      linear_combination same
    exact False.elim (apart ((a-c)/(d-b)) (by
      rw [map_div]
      exact (div_eq_iff nz).mpr div))

theorem nonsquare_basis (ν : F) (root : w^2=ι ν) (nonsquare : ∀ x:F,x^2≠ν) :
    Function.Injective (read ι w) := by
  apply basis_injective
  intro t same
  apply nonsquare t
  apply ι.injective
  rw [map_pow,same,root]
end basis

section raw
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] (ι : ZMod p →+* K) (w : K)
def value (x : ℕ) : K := read ι w (parts p x)

theorem value_encode (a b : ℕ) :
    value ι w (encode p a b)=ι (a:ZMod p)+ι (b:ZMod p)*w := by
  rw [value,parts_encode]
  rfl

theorem value_plus (x y : ℕ) : value ι w (plus p x y)=value ι w x+value ι w y := by
  change value ι w (encode p (x%p+y%p) (x/p+y/p))=_
  rw [value_encode]
  simp [value,read,parts]
  <;> ring

theorem value_scaled (k x : ℕ) :
    value ι w (scaled p k x)=ι (k:ZMod p)*value ι w x := by
  change value ι w (encode p (x%p*k) (x/p*k))=_
  rw [value_encode]
  simp [value,read,parts]
  <;> ring

theorem value_product (ν x y : ℕ) (root : w^2=ι (ν:ZMod p)) :
    value ι w (product p ν x y)=value ι w x*value ι w y := by
  change value ι w (encode p (x%p*(y%p)+ν*(x/p)*(y/p))
    (x%p*(y/p)+x/p*(y%p)))=_
  rw [value_encode]
  simp only [value,read,parts,Nat.cast_add,Nat.cast_mul,map_add,map_mul]
  linear_combination -(ι ((x/p : ℕ) : ZMod p)*ι ((y/p : ℕ) : ZMod p))*root

theorem value_minus {x y : ℕ} (hy : y<p*p) :
    value ι w (minus p x y)=value ι w x-value ι w y := by
  have hp:=NeZero.pos p
  have hr:=Nat.mod_lt y hp
  have hi : y/p<p := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using hy)
  have leR : y%p≤x%p+p := by omega
  have leI : y/p≤x/p+p := by omega
  change value ι w (encode p ((x%p+p)-y%p) ((x/p+p)-y/p))=_
  rw [value_encode]
  simp [value,read,parts,Nat.cast_sub leR,Nat.cast_sub leI]
  <;> ring

theorem value_injective {ν x y : ℕ} (root : w^2=ι (ν:ZMod p))
    (nonsquare : ∀ t:ZMod p,t^2≠ν) (hx : x<p*p) (hy : y<p*p)
    (same : value ι w x=value ι w y) : x=y :=
  parts_injective hx hy (nonsquare_basis ι w ν root nonsquare same)
theorem raw_squared (c : RawChart) (hp : c.p=p)
    (root : w^2=ι (c.nu:ZMod p)) (z v : ℕ×ℕ)
    (hx : v.1<p*p) (hy : v.2<p*p) :
    value ι w (c.squared z v) =
      ι (c.a:ZMod p)*(value ι w z.1-value ι w v.1)^2 +
      2*ι (c.u:ZMod p)*(value ι w z.1-value ι w v.1)*(value ι w z.2-value ι w v.2) +
      ι (c.b:ZMod p)*(value ι w z.2-value ι w v.2)^2 := by
  unfold RawChart.squared
  simp only [hp,value_plus,value_scaled,
    fun x y=>value_product ι w c.nu x y root,value_minus ι w hx,value_minus ι w hy]
  simp only [Nat.cast_mul,Nat.cast_ofNat,map_mul,map_ofNat]
  ring

end raw

#print axioms parts_injective
#print axioms basis_injective
#print axioms value_minus
#print axioms value_product
#print axioms value_injective
#print axioms raw_squared
end Erdos132.PackedQuadratic
