import FleetHelpers.FiniteMultipartite
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.OrderClosed

noncomputable section
namespace FleetHelpers.MultipartiteLimit
open Filter
open scoped Topology

theorem choose_polynomial (n : ℕ) (hn : 3≤n) :
    (6:ℝ)*n.choose 3=(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2) := by
  have natEq : (n-2)*((n-1)*n)=6*n.choose 3 := by
    calc
      _ = n.descFactorial 3 := by simp [Nat.descFactorial]
      _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl
  have val := congrArg (fun z : ℕ=>(z:ℝ)) natEq
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : 2≤n),
    Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at val
  linarith only [val]

theorem normalized (n e : ℕ) (hn : 3≤n) (bound : 54*e≤5*n^3) :
    (e:ℝ)/n.choose 3 ≤ 5/9+5*(3*(n:ℝ)-2)/(9*((n:ℝ)-1)*((n:ℝ)-2)) := by
  have pos : 0<(n.choose 3:ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hi : (3:ℝ)≤n := by exact_mod_cast hn
  have h₁ : (n:ℝ)-1≠0 := by linarith only [hi]
  have h₂ : (n:ℝ)-2≠0 := by linarith only [hi]
  have choose : (n.choose 3:ℝ)=(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)/6 := by
    linarith only [choose_polynomial n hn]
  apply (div_le_iff₀ pos).mpr
  rw [choose]
  have identity : (5/9+5*(3*(n:ℝ)-2)/(9*((n:ℝ)-1)*((n:ℝ)-2)))*
      ((n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)/6)=5*(n:ℝ)^3/54 := by
    field_simp
    ring
  rw [identity]
  have r : (54:ℝ)*e≤5*(n:ℝ)^3 := by exact_mod_cast bound
  linarith only [r]

theorem rate (n e : ℕ) (hn : 4≤n) (bound : 54*e≤5*n^3) :
    (e:ℝ)/n.choose 3 ≤ 5/9+5/(n:ℝ) := by
  have hi : (4:ℝ)≤n := by exact_mod_cast hn
  have pos : 0<9*((n:ℝ)-1)*((n:ℝ)-2) := mul_pos (mul_pos (by norm_num) (by linarith only [hi])) (by linarith only [hi])
  have npos : 0<(n:ℝ) := by linarith only [hi]
  have correction : 5*(3*(n:ℝ)-2)/(9*((n:ℝ)-1)*((n:ℝ)-2))≤5/(n:ℝ) := by
    apply (div_le_div_iff₀ pos npos).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (by linarith only [hi] : 0≤6*(n:ℝ)-1)]
  linarith only [normalized n e (by omega) bound,correction]

theorem limiting (e : ℕ→ℕ) (d : ℝ) (bound : ∀ᶠ n in atTop,54*e n≤5*n^3)
    (hd : Tendsto (fun n=>(e n:ℝ)/n.choose 3) atTop (𝓝 d)) : d≤5/9 := by
  have h : Tendsto (fun n : ℕ=>(5/9:ℝ)+5/(n:ℝ)) atTop (𝓝 (5/9)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=(5/9:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (5:ℝ))
  apply le_of_tendsto_of_tendsto hd h
  filter_upwards [bound,eventually_ge_atTop 4] with n hb hn
  exact rate n (e n) hn hb

/-- A sequence of ordinary hypergraphs may use a different oriented partition
at each order. Every convergent binomial edge density still satisfies the
five-ninths bound once the families are eventually representable. -/
theorem families (H : (n : ℕ)→Finset (Finset (Fin n))) (d : ℝ)
    (represented : ∀ᶠ n in atTop,(∀ e∈H n,e.card=3) ∧
      ∃ (c : Fin n → Fin n) (r : Fin n → Fin n → Prop),
        (∀ {i j},r i j → ¬r j i) ∧ (∀ {i j},c i=c j → ¬r i j) ∧
        (∀ {i j},c i≠c j → r i j ∨ r j i) ∧ MultipartiteOrder.SquareFree c r ∧
        ∀ i j k,({i,j,k}:Finset (Fin n))∈H n → FiniteMultipartite.Face c r i j k)
    (hd : Tendsto (fun n=>((H n).card:ℝ)/n.choose 3) atTop (𝓝 d)) : d≤5/9 := by
  apply limiting (fun n=>(H n).card) d _ hd
  filter_upwards [represented] with n h
  obtain ⟨hu,c,r,asym,inside,across,free,sub⟩ := h
  simpa only [Fintype.card_fin] using
    FiniteMultipartite.edge_bound (H n) hu id c r asym inside across free sub

#print axioms normalized
#print axioms limiting
#print axioms families
end FleetHelpers.MultipartiteLimit
