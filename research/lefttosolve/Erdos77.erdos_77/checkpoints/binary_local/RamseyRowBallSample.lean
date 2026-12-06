import RamseyRowBallDiversity
import Mathlib.Combinatorics.SetFamily.Shatter

namespace Erdos77RowBalls

open Erdos77Moments
variable {V : Type*} [Fintype V]

/-- The ordinary adjacency row restricted to a sample of coordinates. -/
noncomputable def traceAt (G : SimpleGraph V) {q : ℕ} (t : Fin q → V) (v : V) :
    Finset (Fin q) := by
  classical
  exact Finset.univ.filter (fun i => G.Adj v (t i))

@[simp] theorem mem_traceAt (G : SimpleGraph V) {q : ℕ} (t : Fin q → V) (v : V) (i : Fin q) :
    i∈traceAt G t v ↔ G.Adj v (t i) := by
  classical
  simp [traceAt]

/-- One coordinate sample distinguishes all the selected graph vertices. -/
theorem separating_sample (G : SimpleGraph V) (S : Finset V) (D q : ℕ)
    (separated : ∀u∈S,∀v∈S,u≠v → D≤externalDistance G u v)
    (room : S.card^2*(Fintype.card V-D)^q<(Fintype.card V)^q) :
    ∃t : Fin q → V,Set.InjOn (traceAt G t) (S : Set V) := by
  classical
  let A := fun p : V×V => Finset.univ.filter (fun x : V => G.Adj p.2 x ↔ G.Adj p.1 x)
  let I := (S×ˢS).filter (fun p : V×V => p.1≠p.2)
  let Bad := fun p : V×V => Finset.univ.filter (fun t : Fin q → V => ∀i,t i∈A p)
  have size (p : V×V) : (A p).card+ordinaryDistance G p.1 p.2=Fintype.card V := by
    dsimp only [A,ordinaryDistance]
    simp only [bit,Finset.sum_boole,Nat.cast_id,Finset.card_filter_add_card_filter_not,Finset.card_univ]
  have cap (p : V×V) (hp : p∈I) : (Bad p).card≤(Fintype.card V-D)^q := by
    have good:=Finset.mem_filter.mp hp
    obtain ⟨u,v⟩:=Finset.mem_product.mp good.1
    have ext:=separated p.1 u p.2 v good.2
    have cnt:=size p
    rw [ordinary_eq_external] at cnt
    change (Finset.univ.filter (fun t : Fin q → V => ∀i,t i∈A p)).card≤_
    rw [card_tuples_mem]
    exact Nat.pow_le_pow_left (by omega) _
  have ci : I.card≤S.card^2 := by
    calc
      _ ≤ (S×ˢS).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = S.card^2 := by rw [Finset.card_product,pow_two]
  have cb : (I.biUnion Bad).card<(Finset.univ : Finset (Fin q → V)).card := calc
    _ ≤ ∑p∈I,(Bad p).card := Finset.card_biUnion_le
    _ ≤ ∑_p∈I,(Fintype.card V-D)^q := Finset.sum_le_sum cap
    _ = I.card*(Fintype.card V-D)^q := by simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
    _ ≤ S.card^2*(Fintype.card V-D)^q := Nat.mul_le_mul_right _ ci
    _ < (Fintype.card V)^q := room
    _ = _ := by simp
  obtain ⟨t,_,ht⟩:=Finset.exists_mem_notMem_of_card_lt_card cb
  refine ⟨t,?_⟩
  intro u hu v hv eqn
  by_contra ne
  apply ht
  apply Finset.mem_biUnion.mpr
  refine ⟨(u,v),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hv⟩,ne⟩,?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro i
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have he : i∈traceAt G t u ↔ i∈traceAt G t v := by rw [eqn]
  simpa only [mem_traceAt] using he.symm

/-- Sauer–Shelah bounds the realized number of sampled graph profiles. -/
theorem separated_trace_growth (G : SimpleGraph V) (S : Finset V) (D q : ℕ)
    (separated : ∀u∈S,∀v∈S,u≠v → D≤externalDistance G u v)
    (room : S.card^2*(Fintype.card V-D)^q<(Fintype.card V)^q) :
    ∃t : Fin q → V,S.card≤∑j∈Finset.Iic (S.image (traceAt G t)).vcDim,q.choose j := by
  classical
  obtain ⟨t,inj⟩:=separating_sample G S D q separated room
  let F:=S.image (traceAt G t)
  have sz : F.card=S.card:=Finset.card_image_of_injOn inj
  have h := (Finset.card_le_card_shatterer F).trans (Finset.card_shatterer_le_sum_vcDim (𝒜:=F))
  refine ⟨t,?_⟩
  simpa only [sz,Fintype.card_fin] using h

end Erdos77RowBalls

#print axioms Erdos77RowBalls.mem_traceAt
#print axioms Erdos77RowBalls.separating_sample
#print axioms Erdos77RowBalls.separated_trace_growth
