module

prelude
public import MovingCubicPriceShell

@[expose] public section
namespace Erdos41.CofinalCubicViolation
open FiniteUnitCubicHorizon MovingCubicPriceShell

def lowerRank := q*K J
def upperRank := q*K 0

theorem lower_positive : 0<lowerRank := by
  unfold lowerRank
  rw [endpoints.1]
  exact Nat.mul_pos (by decide : 0<q) (Nat.pow_pos (by decide : 0<64))

/-- The global B₃ assumption is enough on every dilated shell. -/
theorem every_shell (a : Nat → Nat) (inj : ∀i j,a i=a j → i=j)
    (B3 : ListTripleBridge.Unique (fun x => ∃i,a i=x)) (t : Nat) (ht : 0<t) :
    ∃i,lowerRank*t<i ∧ i≤upperRank*t ∧ 1089*i^3<1000*a i := by
  have U : ListTripleBridge.Unique (fun x => ∃i,rankScale t*K J<i ∧ i≤rankScale t*K 0 ∧ a i=x) := by
    intro left right hl hr nl nr eq
    apply B3 left right _ _ nl nr eq
    · intro x hx
      obtain ⟨i,_,_,same⟩ := hl x hx
      exact ⟨i,same⟩
    · intro x hx
      obtain ⟨i,_,_,same⟩ := hr x hx
      exact ⟨i,same⟩
  obtain ⟨i,lo,hi,price⟩ := MovingCubicPriceShell.violation t ht a
    (fun i j _ _ _ _ => inj i j) U
  have l : rankScale t*K J=lowerRank*t := by unfold rankScale lowerRank; ac_rfl
  have h : rankScale t*K 0=upperRank*t := by unfold rankScale upperRank; ac_rfl
  exact ⟨i,l ▸ lo,h ▸ hi,price⟩

/-- Every late cutoff admits a bad rank within the fixed multiplicative
factor 2*(65/64)^8192. The conclusion is integral throughout. -/
theorem bounded_wait (a : Nat → Nat) (inj : ∀i j,a i=a j → i=j)
    (B3 : ListTripleBridge.Unique (fun x => ∃i,a i=x)) (n : Nat) (late : lowerRank≤n) :
    ∃i,n<i ∧ lowerRank*i≤2*n*upperRank ∧ 1089*i^3<1000*a i := by
  let t := n/lowerRank+1
  have sum := Nat.div_add_mod n lowerRank
  have rem := Nat.mod_lt n lower_positive
  have eq : lowerRank*t=lowerRank*(n/lowerRank)+lowerRank := by
    unfold t
    rw [Nat.mul_add,Nat.mul_one]
  have before : n<lowerRank*t := by omega
  have after : lowerRank*t≤2*n := by omega
  obtain ⟨i,lo,hi,price⟩ := every_shell a inj B3 t (Nat.zero_lt_succ _)
  have iw := Nat.mul_le_mul_left lowerRank hi
  have uw := Nat.mul_le_mul_right upperRank after
  have perm : lowerRank*(upperRank*t)=(lowerRank*t)*upperRank := by ac_rfl
  rw [perm] at iw
  exact ⟨i,Nat.lt_trans before lo,Nat.le_trans iw uw,price⟩

/-- The exact cubic rescaling that propagates a violation to a short
interval of consecutive ranks. -/
theorem propagation (a : Nat → Nat) (mono : ∀i j,i≤j → a i≤a j)
    (i j : Nat) (ij : i≤j) (close : 1000*j≤1002*i) (bad : 1089*i^3<1000*a i) :
    1080*j^3<1000*a j := by
  have cube := Nat.pow_le_pow_left close 3
  have c := Nat.mul_le_mul_left 1080 cube
  have exactRate : 1080*1002^3≤1089*1000^3 := by decide
  have rate := Nat.mul_le_mul_right (i^3) exactRate
  have first : 1000^3*(1080*j^3)≤1000^3*(1089*i^3) := by
    calc
      _ = 1080*(1000*j)^3 := by grind
      _ ≤ 1080*(1002*i)^3 := c
      _ = (1080*1002^3)*i^3 := by grind
      _ ≤ (1089*1000^3)*i^3 := rate
      _ = _ := by grind
  have second := Nat.mul_lt_mul_of_pos_left bad (by decide : 0<1000^3)
  have large := Nat.lt_of_le_of_lt first second
  have unscaled : 1080*j^3<1000*a i := by
    by_cases h : 1080*j^3<1000*a i
    · exact h
    · have rev := Nat.mul_le_mul_left (1000^3) (Nat.le_of_not_lt h)
      omega
  exact Nat.lt_of_lt_of_le unscaled (Nat.mul_le_mul_left 1000 (mono i j ij))

/-- Cofinal long runs with cubic price exceeding 1080/1000. -/
theorem runs (a : Nat → Nat) (inj : ∀i j,a i=a j → i=j)
    (B3 : ListTripleBridge.Unique (fun x => ∃i,a i=x))
    (mono : ∀i j,i≤j → a i≤a j) (n : Nat) :
    ∃i,n<i ∧ 1089*i^3<1000*a i ∧ ∀j,i≤j → 1000*j≤1002*i → 1080*j^3<1000*a j := by
  obtain ⟨i,late,_,bad⟩ := bounded_wait a inj B3 (n+lowerRank) (by omega)
  exact ⟨i,by omega,bad,fun j hj close => propagation a mono i j hj close bad⟩

end Erdos41.CofinalCubicViolation
#print axioms Erdos41.CofinalCubicViolation.every_shell
#print axioms Erdos41.CofinalCubicViolation.bounded_wait
#print axioms Erdos41.CofinalCubicViolation.propagation
#print axioms Erdos41.CofinalCubicViolation.runs
