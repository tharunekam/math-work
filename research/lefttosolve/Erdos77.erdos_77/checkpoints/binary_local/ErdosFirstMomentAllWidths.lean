import ErdosFirstMomentExponentialWidth

namespace Erdos77Modular

private theorem exponential_ge_linear (n : ℕ) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ];omega

private theorem doubled_width (b : ℕ) :
    32*obstructionWidth (b+1)≤80*obstructionWidth b := by
  unfold obstructionWidth
  rw [show b+1+3=(b+3)+1 by omega,Nat.pow_succ 2 (b+3)]
  nlinarith [Nat.zero_le (b*2^(b+3))]

/-- Consecutive explicit levels have ratio at most five halves after
subtracting the common additive offset. -/
theorem obstruction_window {k : ℕ} (large : 1026≤k) :
    ∃b,32*obstructionWidth b+2≤k ∧ k≤80*obstructionWidth b+2 := by
  classical
  let cross (b : ℕ):=k<32*obstructionWidth (b+1)+2
  have ex : ∃b,cross b := by
    refine ⟨k,?_⟩
    have positive:=Nat.two_pow_pos (k+1+3)
    have grow : k+1+4≤(k+1+4)*2^(k+1+3) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (k+1+4) positive
    change k<32*((k+1+4)*2^(k+1+3))+2
    omega
  let b:=Nat.find ex
  have after : k<32*obstructionWidth (b+1)+2 := Nat.find_spec ex
  have before : 32*obstructionWidth b+2≤k := by
    cases hb:b with
    | zero => exact large
    | succ j =>
      have earlier : j<Nat.find ex := by change j<b;omega
      have uncrossed : ¬cross j := Nat.find_min ex earlier
      change ¬k<32*obstructionWidth (j+1)+2 at uncrossed
      omega
  have step:=doubled_width b
  exact ⟨b,before,by omega⟩

/-- Every (k,k)-avoider already reaching the classical first-moment
exponential scale has an exponentially large minimum modular arity.
The graph need not be a maximum-order Ramsey avoider. -/
theorem every_large_avoider_exponential_arity {k n : ℕ} (large : 1026≤k)
    (H : SimpleGraph (Fin n)) (red : H.CliqueFree k) (blue : Hᶜ.CliqueFree k)
    (size : 2^((k-2)/2)≤n) : (k-2)/80<widthExponent H := by
  obtain ⟨b,lo,hi⟩:=obstruction_window large
  let a:=b+3
  let s:=2^a
  let D:=obstructionWidth b
  let m:=2*a+7
  have D_eq : D=(a+1)*s := rfl
  have eight : 8≤s := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤a by dsimp [a];omega)
  have Dpos : 0<D := by rw [D_eq];exact Nat.mul_pos (by omega) (by omega)
  have enough : D+1≤a*(2*s+1) := by rw [D_eq];dsimp only [a];nlinarith [Nat.zero_le (b*s)]
  have square : 2^m=128*(s*s) := by dsimp only [m,s];rw [Nat.pow_add,Nat.mul_comm 2 a,Nat.pow_mul];ring
  have Dsquare : D≤s*s := by rw [D_eq];exact Nat.mul_le_mul_right _ (exponential_ge_linear a)
  change 32*D+2≤k at lo
  change k≤80*D+2 at hi
  have ceiling : k-1≤2^m := by rw [square];omega
  have separate : (m+m)*(2*s+2)<16*D := by
    have gain:=Nat.mul_le_mul_left (b+2) eight
    rw [D_eq]
    dsimp only [m,a]
    nlinarith [gain,Nat.zero_le (b*s)]
  by_contra! small
  have room : widthExponent H+1≤a*(2*s+1) := by omega
  have level : 16*D≤(k-2)/2 := by omega
  have threshold : 2^(16*D)≤n := (Nat.pow_le_pow_right (by decide) level).trans size
  apply no_quantile_presentation_of_order red blue (d:=widthExponent H) (a:=a) (m:=m) (t:=16*D)
    (by simpa only [Fintype.card_fin] using threshold) ceiling room separate
  exact widthExponent_attained H

/-- Every native k-critical graph at every k≥1026 has least modular
arity exponent strictly greater than floor((k−2)/80). Thus no
bounded-depth or arbitrary-depth substitution with all quotients of
arity at most 2^floor((k−2)/80) can present it. -/
theorem every_critical_exponential_arity {k n : ℕ} (large : 1026≤k)
    (H : SimpleGraph (Fin n)) (red : H.CliqueFree k) (blue : Hᶜ.CliqueFree k)
    (critical : SimpleGraph.diagonalRamsey k≤n+1) : (k-2)/80<widthExponent H := by
  apply every_large_avoider_exponential_arity large H red blue
  have lower:=Erdos77FirstMoment.two_pow_lt_diagonalRamsey ((k-2)/2) k (by omega) (by omega)
  omega

/-- The exclusion is nonvacuous at each level: there is an actual
native complement pair at the critical order. -/
theorem exists_every_level_exponential_arity {k : ℕ} (large : 1026≤k) :
    ∃H : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1)),
      H.CliqueFree k ∧ Hᶜ.CliqueFree k ∧ (k-2)/80<widthExponent H := by
  obtain ⟨H,r,b⟩:=Erdos77Bounds.exists_critical_graph (k:=k) (by omega)
  have hR:=Erdos77Bounds.le_diagonalRamsey k
  exact ⟨H,r,b,every_critical_exponential_arity large H r b (by omega)⟩

end Erdos77Modular

#print axioms Erdos77Modular.obstruction_window
#print axioms Erdos77Modular.every_large_avoider_exponential_arity
#print axioms Erdos77Modular.every_critical_exponential_arity
#print axioms Erdos77Modular.exists_every_level_exponential_arity
