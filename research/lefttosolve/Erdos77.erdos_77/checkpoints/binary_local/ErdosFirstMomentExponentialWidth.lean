import ErdosFirstMomentWidthMinimum
import RamseyWidthDyadic
import Mathlib.Tactic.Linarith

namespace Erdos77Modular

private theorem max_le_cap {G : Block} {c : Bool} {v : ℕ} (cap : Cap G c v) :
    maxSize G c≤v := by
  obtain ⟨S,mono,size⟩:=max_attained G c
  have h:=cap S mono
  rwa [size] at h

/-- A certificate on order and the two clique caps applies directly to
any native graph, without requiring maximality at a Ramsey threshold. -/
theorem no_quantile_presentation_of_order {V : Type} [Fintype V] {H : SimpleGraph V}
    {k d a m t : ℕ} (red : H.CliqueFree k) (blue : Hᶜ.CliqueFree k)
    (size : 2^t≤Fintype.card V) (ceiling : k-1≤2^m)
    (arity : d+1≤a*(2*2^a+1)) (separation : (m+m)*(2*2^a+2)<t) :
    ¬Nonempty (GraphPresentation H d) := by
  rintro ⟨P⟩
  have card:=P.order_eq_card
  have threshold : 2^t≤order P.block := by omega
  have r:=max_le_cap (P.cap_of_cliqueFree true red)
  have b:=max_le_cap (P.cap_of_cliqueFree false blue)
  have weights : cliqueWeight P.block≤(2^m)*(2^m) :=
    Nat.mul_le_mul (r.trans ceiling) (b.trans ceiling)
  have upper : order P.block≤2^((m+m)*(2*2^a+2)) := calc
    order P.block≤(cliqueWeight P.block)^(2*2^a+2) := graph_quantile_dyadic P.built a arity
    _ ≤ ((2^m)*(2^m))^(2*2^a+2) := Nat.pow_le_pow_left weights _
    _ = 2^((m+m)*(2*2^a+2)) := by rw [Nat.pow_mul,Nat.pow_add]
  exact (Nat.not_lt_of_ge (threshold.trans upper)) (Nat.pow_lt_pow_right (by decide) separation)

/-- Numeric obstruction applicable to any actual native graph whose
order is at least one less than the exact diagonal Ramsey threshold. -/
theorem no_critical_quantile_presentation {V : Type} [Fintype V] {H : SimpleGraph V}
    {k d a m t : ℕ} (red : H.CliqueFree k) (blue : Hᶜ.CliqueFree k)
    (critical : SimpleGraph.diagonalRamsey k≤Fintype.card V+1)
    (positive : 0<t) (scale : 2*t+2≤k) (ceiling : k-1≤2^m)
    (arity : d+1≤a*(2*2^a+1)) (separation : (m+m)*(2*2^a+2)<t) :
    ¬Nonempty (GraphPresentation H d) := by
  apply no_quantile_presentation_of_order red blue (t:=t) _ ceiling arity separation
  have lower:=Erdos77FirstMoment.two_pow_lt_diagonalRamsey t k positive scale
  omega

def obstructionWidth (b : ℕ) := (b+4)*2^(b+3)
def obstructionLevel (b : ℕ) := 32*obstructionWidth b+2

private theorem one_above (n : ℕ) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ];omega

/-- Infinitely many explicit levels k=32D+2 admit native k-critical
graphs whose least possible modular arity exponent is strictly bigger
than D. Every modular decomposition therefore has a quotient of arity
greater than 2^((k-2)/32). -/
theorem exists_exponential_modular_arity (b : ℕ) :
    ∃H : SimpleGraph (Fin (SimpleGraph.diagonalRamsey (obstructionLevel b)-1)),
      H.CliqueFree (obstructionLevel b) ∧ Hᶜ.CliqueFree (obstructionLevel b) ∧
      obstructionWidth b<widthExponent H := by
  let a:=b+3
  let s:=2^a
  let D:=obstructionWidth b
  let k:=obstructionLevel b
  let m:=2*a+6
  have D_eq : D=(a+1)*s := rfl
  have k_eq : k=32*D+2 := rfl
  have eight : 8≤s := (Nat.pow_le_pow_right (by decide : 0<2) (show 3≤a by dsimp [a];omega))
  have Dpos : 0<D := by rw [D_eq];exact Nat.mul_pos (by omega) (by omega)
  have enough : D+1≤a*(2*s+1) := by
    rw [D_eq]
    dsimp only [a]
    nlinarith [Nat.zero_le (b*s)]
  have square : 2^m=64*(s*s) := by
    dsimp only [m,s]
    rw [Nat.pow_add,Nat.mul_comm 2 a,Nat.pow_mul]
    ring
  have Dsquare : D≤s*s := by rw [D_eq];exact Nat.mul_le_mul_right _ (one_above a)
  have ceiling : k-1≤2^m := by rw [k_eq,square];omega
  have separate : (m+m)*(2*s+2)<16*D := by
    have gain:=Nat.mul_le_mul_left (b+2) eight
    rw [D_eq]
    dsimp only [m,a]
    nlinarith [gain]
  obtain ⟨H,red,blue⟩:=Erdos77Bounds.exists_critical_graph (k:=k) (by omega)
  refine ⟨H,red,blue,?_⟩
  by_contra! low
  have room : widthExponent H+1≤a*(2*s+1) := by omega
  have hR:=Erdos77Bounds.le_diagonalRamsey k
  apply no_critical_quantile_presentation red blue (d:=widthExponent H) (a:=a) (m:=m) (t:=16*D)
    (by rw [Fintype.card_fin];omega) (by omega) (by omega) ceiling room separate
  exact widthExponent_attained H

end Erdos77Modular

#print axioms Erdos77Modular.no_quantile_presentation_of_order
#print axioms Erdos77Modular.no_critical_quantile_presentation
#print axioms Erdos77Modular.exists_exponential_modular_arity
