import Mathlib

namespace Erdos552

/-- Two disjoint leave cliques with the same hole set: any set having
no original edges to their cores has at most the product of the boundary
sizes of points outside the hole set. This is a genuine codegree injection. -/
theorem cubic_hole_boundary_injection {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q H B C : Finset V)
    (hdisj : Disjoint B C)
    (hunique : ∀ i j : V, i ≠ j → ∀ u v : V,
      G.Adj i u → G.Adj j u → G.Adj i v → G.Adj j v → u=v)
    (hB : ∀ x ∈ Q \ H, ∃ b ∈ B, G.Adj b x)
    (hC : ∀ x ∈ Q \ H, ∃ c ∈ C, G.Adj c x) :
    (Q \ H).card ≤ B.card*C.card := by
  classical
  have hB' (x : ↥(Q \ H)) : ∃ b ∈ B, G.Adj b x := hB x x.property
  have hC' (x : ↥(Q \ H)) : ∃ c ∈ C, G.Adj c x := hC x x.property
  choose b hb using hB'
  choose c hc using hC'
  let f (x : ↥(Q \ H)) : ↥B × ↥C := (⟨b x,(hb x).1⟩,⟨c x,(hc x).1⟩)
  have hinj : Function.Injective f := by
    intro x y he
    have hbxy : b x = b y := congrArg (fun t : ↥B × ↥C => t.1.val) he
    have hcxy : c x = c y := congrArg (fun t : ↥B × ↥C => t.2.val) he
    have hne : b x ≠ c x := by
      intro hz
      exact Finset.disjoint_left.mp hdisj (hb x).1 (by simpa only [hz] using (hc x).1)
    apply Subtype.ext
    exact hunique (b x) (c x) hne x y (hb x).2 (hc x).2
      (by simpa only [hbxy] using (hb y).2)
      (by simpa only [hcxy] using (hc y).2)
  simpa only [Fintype.card_coe, Fintype.card_prod] using Fintype.card_le_of_injective f hinj

/-- The two coefficients of the three-dimensional quotient have opposite
unit limits. An integral trace pins their sum exactly once the bounded
boundary is small compared with the degree. -/
theorem cubic_hole_trace_round (d b h l e T a c : ℝ) (z : ℤ)
    (hT : 0 ≤ T) (hb : 0 ≤ b) (hbT : b ≤ T)
    (hh : 0 ≤ h) (hhl : h ≤ l) (hl : l ≤ T*T)
    (he : 0 ≤ e) (heT : e ≤ T*T)
    (hlarge : 2*(T+3)*T*T < d-T*T)
    (hc : -c*(d-h)=d-l)
    (ha : a*(d-h)+b*h=d+e)
    (hz : (z : ℝ)=d+b-c-a)
    (hdint : ∃ k : ℤ, d+b=(k : ℝ)) :
    c+a=0 := by
  obtain ⟨k,hk⟩ := hdint
  have hdh : 0 < d-h := by nlinarith [mul_nonneg (show 0 ≤ T+3 by linarith) (sq_nonneg T)]
  have hc0 : (c+1)*(d-h)=l-h := by nlinarith only [hc]
  have ha0 : (a-1)*(d-h)=e+(1-b)*h := by nlinarith only [ha]
  have hsum : (c+a)*(d-h)=l+e-b*h := by nlinarith only [hc0,ha0]
  have hbh : 0 ≤ b*h := mul_nonneg hb hh
  have hbhT : b*h ≤ T*(T*T) := by
    calc
      b*h ≤ T*h := mul_le_mul_of_nonneg_right hbT hh
      _ ≤ T*(T*T) := mul_le_mul_of_nonneg_left (hhl.trans hl) hT
  have hup : l+e-b*h < d-h := by nlinarith only [hl,heT,hbh,hhl,hlarge,hT,mul_nonneg hT (sq_nonneg T)]
  have hdown : -(d-h) < l+e-b*h := by
    nlinarith only [hbhT,hh,hhl,hl,he,hlarge,hT,mul_nonneg hT (sq_nonneg T)]
  have h1 : c+a < 1 := by
    by_contra! hn
    have hp := mul_nonneg (show 0 ≤ c+a-1 by linarith) hdh.le
    nlinarith only [hp,hsum,hup]
  have h2 : -1 < c+a := by
    by_contra! hn
    have hp := mul_nonneg (show 0 ≤ -(c+a)-1 by linarith) hdh.le
    nlinarith only [hp,hsum,hdown]
  have hcast : ((k-z : ℤ) : ℝ)=c+a := by push_cast; linarith
  have hpos : (-1 : ℤ) < k-z := by exact_mod_cast (show (-1 : ℝ) < ((k-z : ℤ) : ℝ) by rw [hcast]; exact h2)
  have hneg : k-z < (1 : ℤ) := by exact_mod_cast (show ((k-z : ℤ) : ℝ) < 1 by rw [hcast]; exact h1)
  have hzero : k-z=0 := by omega
  rw [hzero, Int.cast_zero] at hcast
  exact hcast.symm

/-- The principal-sector trace is a multiple of the odd square root.
The boundary overlap is smaller than that root and must vanish. -/
theorem cubic_hole_boundary_mod (m b p : ℤ)
    (hm : 0 < m) (hb : 0 ≤ b) (hsmall : b < m)
    (htrace : m*m+b=m*p) :
    b=0 := by
  have hdiv : b=m*(p-m) := by linarith
  by_contra hn
  have hp : 0 < p-m := by
    by_contra! hp
    have hnon := mul_nonpos_of_nonneg_of_nonpos hm.le hp
    omega
  have hge := mul_le_mul_of_nonneg_left (show 1 ≤ p-m by omega) hm.le
  nlinarith only [hge,hdiv,hsmall]

/-- The quotient coefficient ledger forces A(g-h)=d g when the
boundary overlap vanishes and the trace is pinned. -/
theorem cubic_hole_quotient_eliminate (d s a₁ a₂ b₁ b₂ c₁ c₂ : ℝ)
    (h1 : a₁+c₁=d) (h2 : a₂+c₂=0)
    (h3 : b₁=s+d*c₁) (h4 : b₂=s-d*a₂)
    (htrace : c₁+a₂=0) :
    a₁-a₂=d ∧ b₁=b₂ ∧ c₁=c₂ := by
  have hmul : d*(c₁+a₂)=0 := by rw [htrace,mul_zero]
  constructor
  · linarith
  constructor
  · nlinarith only [h3,h4,hmul]
  · linarith

/-- A low row entirely supported in the hole set has no low original
neighbors; the required odd-degree unmatched neighbor contradicts this.
The graph-level counting hypothesis is the exact closed-leave row ledger. -/
theorem cubic_hole_final_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q H T : Finset V) (v : V)
    (hH : H ⊆ T) (hQ : Q ⊆ H)
    (hrow : Q.card = H.card + ((G.neighborFinset v).filter (fun x => x ∈ T)).card)
    (hodd : ∃ w ∈ Q, G.Adj v w) :
    False := by
  obtain ⟨w, hw, ha⟩ := hodd
  have hwT : w ∈ T := hH (hQ hw)
  have hm : w ∈ (G.neighborFinset v).filter (fun x => x ∈ T) :=
    Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v w).2 ha,hwT⟩
  have hp := Finset.card_pos.mpr ⟨w,hm⟩
  have hle := Finset.card_le_card hQ
  omega

end Erdos552

#print axioms Erdos552.cubic_hole_boundary_injection
#print axioms Erdos552.cubic_hole_trace_round
#print axioms Erdos552.cubic_hole_boundary_mod
#print axioms Erdos552.cubic_hole_quotient_eliminate
#print axioms Erdos552.cubic_hole_final_contradiction
