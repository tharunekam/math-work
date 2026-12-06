import RamseyRowBallDiversity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos77RowBalls

variable {V : Type*} [Fintype V]

/-- Exact adjacency-row distance from the two degrees and the ordinary
common-neighbor count, keeping all diagonal conventions explicit. -/
theorem distance_degree_identity (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (u v : V) :
    externalDistance G u v+2*bit (G.Adj u v)+
      2*(G.neighborFinset u∩G.neighborFinset v).card=G.degree u+G.degree v := by
  classical
  have term (x : V) : bit (¬(G.Adj v x ↔ G.Adj u x))+2*bit (G.Adj u x ∧ G.Adj v x)
      = bit (G.Adj u x)+bit (G.Adj v x) := by
    by_cases ux : G.Adj u x <;> by_cases vx : G.Adj v x <;> simp [bit,ux,vx]
  have all : (∑x : V,(bit (¬(G.Adj v x ↔ G.Adj u x))+2*bit (G.Adj u x ∧ G.Adj v x)))=
      ∑x : V,(bit (G.Adj u x)+bit (G.Adj v x)) := Finset.sum_congr rfl (fun x _ => term x)
  have deg (w : V) : (∑x,bit (G.Adj w x))=G.degree w := by
    rw [←G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter]
    exact sum_bit_card Finset.univ (G.Adj w)
  have inter : (∑x : V,bit (G.Adj u x ∧ G.Adj v x))=(G.neighborFinset u∩G.neighborFinset v).card := by
    have eqn : Finset.univ.filter (fun x => G.Adj u x ∧ G.Adj v x)=G.neighborFinset u∩G.neighborFinset v := by
      ext x
      simp
    exact (sum_bit_card Finset.univ (fun x => G.Adj u x ∧ G.Adj v x)).trans (congrArg Finset.card eqn)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,deg,deg,inter] at all
  change ordinaryDistance G u v+_= _ at all
  rwa [ordinary_eq_external] at all

/-- In a conference graph, every pair of distinct vertices has exactly the
same exterior disagreement count, including pairs of each edge color. -/
theorem conference_exterior_distance (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (B : ℕ) (bp : 0<B)
    (regular : ∀w,G.degree w=2*B)
    (red : ∀u v,G.Adj u v → (G.neighborFinset u∩G.neighborFinset v).card=B-1)
    (blue : ∀u v,u≠v → ¬G.Adj u v → (G.neighborFinset u∩G.neighborFinset v).card=B)
    {u v : V} (ne : u≠v) : externalDistance G u v=2*B := by
  have eqn := distance_degree_identity G u v
  rw [regular,regular] at eqn
  by_cases e : G.Adj u v
  · rw [red u v e] at eqn
    simp only [bit,e,if_true] at eqn
    omega
  · rw [blue u v ne e] at eqn
    simp only [bit,e,if_false] at eqn
    omega

/-- If both colors have degree at least a and the common neighborhood in
the color of each edge has at most B−1 vertices, then all pairs are
separated by at least 2a−2B exterior coordinates. -/
theorem separation_of_degree_window (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (S : Finset V) {a B : ℕ} (bp : 0<B)
    (dr : ∀x∈S,a≤G.degree x) (db : ∀x∈S,a≤Gᶜ.degree x)
    (cr : ∀u∈S,∀v∈S,G.Adj u v → (G.neighborFinset u∩G.neighborFinset v).card≤B-1)
    (cb : ∀u∈S,∀v∈S,Gᶜ.Adj u v → (Gᶜ.neighborFinset u∩Gᶜ.neighborFinset v).card≤B-1)
    {u v : V} (hu : u∈S) (hv : v∈S) (ne : u≠v) : 2*a≤externalDistance G u v+2*B := by
  by_cases edge : G.Adj u v
  · have h:=distance_degree_identity G u v
    have c:=cr u hu v hv edge
    simp only [bit,edge,if_true] at h
    have p:=dr u hu
    have q:=dr v hv
    omega
  · have alt : Gᶜ.Adj u v := ⟨ne,edge⟩
    have h:=distance_degree_identity Gᶜ u v
    have c:=cb u hu v hv alt
    rw [externalDistance_compl] at h
    simp only [bit,alt,if_true] at h
    have p:=db u hu
    have q:=db v hv
    omega

/-- Absolute imbalance of the two colored degrees, in natural arithmetic. -/
def degreeImbalance (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (v : V) : ℕ :=
  max (G.degree v-Gᶜ.degree v) (Gᶜ.degree v-G.degree v)

/-- The energy of the vertex imbalances controls the number of exceptional
vertices. All the other vertices are mutually separated, provided each edge
has at most B−1 common neighbors in its own color. -/
theorem separated_core_of_imbalance_energy (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (L B E : ℕ) (bp : 0<B)
    (bound : (∑w : V,(degreeImbalance G w)^2)≤E)
    (cr : ∀u v,G.Adj u v → (G.neighborFinset u∩G.neighborFinset v).card≤B-1)
    (cb : ∀u v,Gᶜ.Adj u v → (Gᶜ.neighborFinset u∩Gᶜ.neighborFinset v).card≤B-1) :
    ∃S : Finset V,(Fintype.card V-S.card)*(L+1)^2≤E ∧
      ∀u∈S,∀v∈S,u≠v → Fintype.card V-1≤externalDistance G u v+2*B+L := by
  classical
  let S:=Finset.univ.filter (fun w : V => degreeImbalance G w≤L)
  let T:=Finset.univ.filter (fun w : V => ¬degreeImbalance G w≤L)
  have size : S.card+T.card=Fintype.card V := by
    dsimp only [S,T]
    rw [Finset.card_filter_add_card_filter_not,Finset.card_univ]
  have charge : T.card*(L+1)^2≤E := calc
    _ = ∑_w∈T,(L+1)^2 := by simp
    _ ≤ ∑w∈T,(degreeImbalance G w)^2 := Finset.sum_le_sum (fun w hw =>
      Nat.pow_le_pow_left (Nat.lt_of_not_ge (Finset.mem_filter.mp hw).2) 2)
    _ ≤ ∑w : V,(degreeImbalance G w)^2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ E := bound
  refine ⟨S,?_,?_⟩
  · simpa only [show Fintype.card V-S.card=T.card by omega] using charge
  intro u hu v hv ne
  have each (x : V) (hx : x∈S) :
      Fintype.card V-1≤2*G.degree x+L ∧ Fintype.card V-1≤2*Gᶜ.degree x+L := by
    have b := (Finset.mem_filter.mp hx).2
    change max (G.degree x-Gᶜ.degree x) (Gᶜ.degree x-G.degree x)≤L at b
    have pair := max_le_iff.mp b
    have d := G.degree_lt_card_verts x
    have eqn := G.degree_compl x
    omega
  obtain ⟨ur,ub⟩ := each u hu
  obtain ⟨vr,vb⟩ := each v hv
  by_cases red : G.Adj u v
  · have eqn := distance_degree_identity G u v
    have c := cr u v red
    simp only [bit,red,if_true] at eqn
    omega
  · have blue : Gᶜ.Adj u v:=⟨ne,red⟩
    have eqn:=distance_degree_identity Gᶜ u v
    rw [externalDistance_compl] at eqn
    have c:=cb u v blue
    simp only [bit,blue,if_true] at eqn
    omega

end Erdos77RowBalls

#print axioms Erdos77RowBalls.distance_degree_identity
#print axioms Erdos77RowBalls.conference_exterior_distance
#print axioms Erdos77RowBalls.separation_of_degree_window

#print axioms Erdos77RowBalls.separated_core_of_imbalance_energy
