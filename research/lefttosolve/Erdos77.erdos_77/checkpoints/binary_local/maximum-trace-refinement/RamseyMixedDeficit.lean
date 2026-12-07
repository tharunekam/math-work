import RamseyGraphDensity
import RamseyMixedRegular

namespace Erdos77Overlap

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mixed_count_self (u : V) : mixedCount G u u = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := Finset.mem_inter.mp hx
  exact (SimpleGraph.mem_neighborFinset.mp h.2).2 (SimpleGraph.mem_neighborFinset.mp h.1)

/-- The exact weighted deficit of all off-diagonal pairs. -/
def mixedGap (D : ℕ) (u v : V) : ℕ :=
  if u=v then 0 else (1+G.degree u+Gᶜ.degree v)*(D-mixedCount G u v)

private theorem off_diagonal_const (u : V) (C : ℕ) :
    (∑ v : V, if u=v then 0 else C) = (Fintype.card V-1)*C := by
  classical
  let f := fun v : V => if u=v then 0 else C
  have off (v : V) (hv : v ∈ Finset.univ.erase u) : f v=C :=
    if_neg (Finset.mem_erase.mp hv).1.symm
  change (∑ v, f v)=_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u),
    show f u=0 from if_pos rfl,Nat.add_zero,Finset.sum_congr rfl off]
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_erase_of_mem
    (Finset.mem_univ u),Finset.card_univ]

/-- The degree-product deficit equals the sum of positive local weights
times the missing opposite-color neighbors. This also gives an integer
stability estimate away from a graph with constant mixed intersections. -/
theorem graph_mixed_deficit (D : ℕ) (cap : ∀ u v, mixedCount G u v ≤ D) :
    (∑ u, G.degree u)*(∑ v,Gᶜ.degree v) + (∑ u,∑ v,mixedGap G D u v) =
      Fintype.card V * Fintype.card V * (Fintype.card V-1) * D := by
  classical
  let N := Fintype.card V
  let W := fun u v : V => 1+G.degree u+Gᶜ.degree v
  let F := fun u v : V => W u v*mixedCount G u v
  let H := mixedGap G D
  have colors (u : V) : G.degree u+Gᶜ.degree u+1=N := by
    have rg := G.degree_lt_card_verts u
    rw [SimpleGraph.degree_compl]
    dsimp [N]
    omega
  have pair (u v : V) : F u v+F v u+H u v+H v u = if u=v then 0 else 2*N*D := by
    by_cases same : u=v
    · subst v
      simp only [F,H,mixedGap,mixed_count_self,Nat.mul_zero,if_pos rfl,Nat.add_zero]
    · have w : W u v+W v u=2*N := by
        dsimp [W]
        have := colors u
        have := colors v
        omega
      have uv : mixedCount G u v+(D-mixedCount G u v)=D := by have := cap u v; omega
      have vu : mixedCount G v u+(D-mixedCount G v u)=D := by have := cap v u; omega
      rw [if_neg same]
      change W u v*mixedCount G u v+W v u*mixedCount G v u+
        (if u=v then 0 else W u v*(D-mixedCount G u v))+
        (if v=u then 0 else W v u*(D-mixedCount G v u))=2*N*D
      rw [if_neg same,if_neg same.symm]
      calc
        _ = W u v*(mixedCount G u v+(D-mixedCount G u v))+
              W v u*(mixedCount G v u+(D-mixedCount G v u)) := by
              simp only [Nat.mul_add]; ac_rfl
        _ = _ := by rw [uv,vu,←Nat.add_mul,w]
  have flipF : (∑ u,∑ v,F v u)=(∑ u,∑ v,F u v) := Finset.sum_comm
  have flipH : (∑ u,∑ v,H v u)=(∑ u,∑ v,H u v) := Finset.sum_comm
  have twos : ((∑ u,∑ v,F u v)+(∑ u,∑ v,H u v))+
      ((∑ u,∑ v,F u v)+(∑ u,∑ v,H u v)) =
      (N*N*(N-1)*D)+(N*N*(N-1)*D) := by
    calc
      _ = ∑ u, ∑ v, (F u v+F v u+H u v+H v u) := by
        simp only [Finset.sum_add_distrib,flipF,flipH]
        ac_rfl
      _ = ∑ u : V, (N-1)*(2*N*D) := by
        apply Finset.sum_congr rfl
        intro u _
        calc
          _ = ∑ v : V, (if u=v then 0 else 2*N*D) :=
            Finset.sum_congr rfl (fun v _ => pair u v)
          _ = _ := off_diagonal_const u (2*N*D)
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
        change N*((N-1)*(2*N*D))=_
        rw [←Nat.two_mul]
        ac_rfl
  have weighted : (∑ u,∑ v,F u v)=(∑ u,G.degree u)*(∑ v,Gᶜ.degree v) :=
    graph_weighted_mixed_identity G
  rw [weighted] at twos
  change _+(∑ u,∑ v,H u v) = N*N*(N-1)*D
  omega

theorem graph_density_bound (D : ℕ) (cap : ∀ u v, mixedCount G u v ≤ D) :
    (∑ u, G.degree u)*(∑ v, Gᶜ.degree v) ≤
      Fintype.card V * Fintype.card V * (Fintype.card V-1) * D := by
  have h := graph_mixed_deficit G D cap
  omega

/-- Equality characterizes the per-pair saturation condition. -/
theorem graph_density_equality_iff (D : ℕ) (cap : ∀ u v, mixedCount G u v ≤ D) :
    (∑ u, G.degree u)*(∑ v, Gᶜ.degree v) =
      Fintype.card V * Fintype.card V * (Fintype.card V-1) * D ↔
      ∀ u v : V, u≠v → mixedCount G u v=D := by
  classical
  have total := graph_mixed_deficit G D cap
  constructor
  · intro eq u v ne
    have allZero : (∑ a,∑ b,mixedGap G D a b)=0 := by omega
    have R := Finset.single_le_sum (s:=Finset.univ) (f:=fun a => ∑ b,mixedGap G D a b)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    have C := Finset.single_le_sum (s:=Finset.univ) (f:=mixedGap G D u)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    have z : mixedGap G D u v=0 := by omega
    rw [mixedGap,if_neg ne,Nat.mul_eq_zero] at z
    have pos := cap u v
    omega
  · intro uniform
    have zero (u v : V) : mixedGap G D u v=0 := by
      by_cases ne : u=v
      · simp only [mixedGap,if_pos ne]
      · simp only [mixedGap,if_neg ne,uniform u v ne,Nat.sub_self,Nat.mul_zero]
    simpa only [zero,Finset.sum_const_zero,Nat.add_zero] using total

/-- A graph attaining the density bound has the indicated exact strongly
regular parameters, with its actual red degree at any chosen vertex. -/
theorem strongly_regular_of_density_equality (D : ℕ) (pole : V)
    (cap : ∀ u v, mixedCount G u v ≤ D)
    (equal : (∑ u, G.degree u)*(∑ v, Gᶜ.degree v) =
      Fintype.card V * Fintype.card V * (Fintype.card V-1) * D) :
    G.IsSRGWith (Fintype.card V) (G.degree pole) (G.degree pole-D-1) (G.degree pole-D) :=
  strongly_regular_of_uniform_mixed G D pole ((graph_density_equality_iff G D cap).mp equal)

end Erdos77Overlap

#print axioms Erdos77Overlap.mixed_count_self
#print axioms Erdos77Overlap.graph_mixed_deficit
#print axioms Erdos77Overlap.graph_density_bound
#print axioms Erdos77Overlap.graph_density_equality_iff
#print axioms Erdos77Overlap.strongly_regular_of_density_equality
