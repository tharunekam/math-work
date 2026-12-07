import RamseyGridBinomial
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace Erdos77Traces

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertices outside a maximum red clique whose non-neighbors in it
are confined to the allowed set T. -/
def face (S I T : Finset V) : Finset V :=
  (S \ I).filter (fun x => ∀ i ∈ I \ T, G.Adj i x)

/-- Finite form of the Erdős–Szemerédi maximum-clique argument.
A red clique of order |T|+1 in this face replaces T in I, increasing
the red clique number. Blue cliques already obey the ambient cap. -/
theorem face_bound (S I T : Finset V) (k : ℕ) (hI : I ⊆ S)
    (red : G.IsClique (I : Set V))
    (maximal : ∀ J ⊆ S, G.IsClique (J : Set V) → J.card ≤ I.card)
    (sub : T ⊆ I) (blue : Gᶜ.CliqueFree (k+1)) :
    (face G S I T).card < classicalRamsey (T.card+1) (k+1) := by
  classical
  by_contra! enough
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G
    (T.card+1) (k+1) _ enough with ⟨C,hC,hit⟩ | ⟨C,_,hit⟩
  · have outside : C ⊆ S \ I := fun x hx => (mem_filter.mp (hC hx)).1
    have disj : Disjoint (I \ T) C := Finset.disjoint_left.mpr (by
      intro x hx hc
      exact (mem_sdiff.mp (outside hc)).2 (mem_sdiff.mp hx).1)
    have cross {i x : V} (hi : i ∈ I \ T) (hx : x ∈ C) : G.Adj i x :=
      (mem_filter.mp (hC hx)).2 i hi
    have combined : G.IsClique (((I \ T) ∪ C : Finset V) : Set V) := by
      intro x hx y hy ne
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · exact red (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 ne
      · exact cross hx hy
      · exact (cross hy hx).symm
      · exact hit.isClique hx hy ne
    have subS : (I \ T) ∪ C ⊆ S := Finset.union_subset
      (Finset.sdiff_subset.trans hI) (outside.trans Finset.sdiff_subset)
    have bound := maximal _ subS combined
    rw [Finset.card_union_of_disjoint disj, Finset.card_sdiff_of_subset sub, hit.card_eq] at bound
    have hcard := Finset.card_le_card sub
    omega
  · exact blue _ hit

/-- Each vertex of small trace belongs to the face of a t-subset. -/
theorem small_trace_cover (S I : Finset V) (t : ℕ) (room : t ≤ I.card) :
    (S \ I).filter (fun x => (I.filter (fun i => ¬G.Adj i x)).card ≤ t) ⊆
      (I.powersetCard t).biUnion (face G S I) := by
  classical
  intro x hx
  obtain ⟨outside,small⟩ := Finset.mem_filter.mp hx
  obtain ⟨T,subtrace,subI,size⟩ := Finset.exists_subsuperset_card_eq (Finset.filter_subset _ _) small room
  refine Finset.mem_biUnion.mpr ⟨T,Finset.mem_powersetCard.mpr ⟨subI,size⟩,
    Finset.mem_filter.mpr ⟨outside,?_⟩⟩
  intro i hi
  by_contra absent
  exact (Finset.mem_sdiff.mp hi).2
    (subtrace (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,absent⟩))

theorem small_trace_count (S I : Finset V) (k t : ℕ) (hI : I ⊆ S)
    (red : G.IsClique (I : Set V))
    (maximal : ∀ J ⊆ S, G.IsClique (J : Set V) → J.card ≤ I.card)
    (blue : Gᶜ.CliqueFree (k+1)) (room : t ≤ I.card) :
    ((S \ I).filter (fun x => (I.filter (fun i => ¬G.Adj i x)).card ≤ t)).card ≤
      I.card.choose t * (classicalRamsey (t+1) (k+1)-1) := by
  classical
  calc
    _ ≤ ((I.powersetCard t).biUnion (face G S I)).card :=
      Finset.card_le_card (small_trace_cover G S I t room)
    _ ≤ ∑ T ∈ I.powersetCard t, (face G S I T).card := Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ I.powersetCard t, (classicalRamsey (t+1) (k+1)-1) := by
      apply Finset.sum_le_sum
      intro T hT
      obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hT
      have b := face_bound G S I T k hI red maximal sub blue
      rw [card] at b
      omega
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_powersetCard]

/-- For every trace omitted by the cover, count its blue incidence with I.
The argument is the degree double count in the Erdős–Szemerédi proof. -/
theorem large_trace_count (S I : Finset V) (D t : ℕ)
    (cap : ∀ i ∈ I, ((S \ I).filter (fun x => ¬G.Adj i x)).card ≤ D) :
    ((S \ I).filter (fun x => ¬ (I.filter (fun i => ¬G.Adj i x)).card ≤ t)).card * (t+1)
      ≤ I.card * D := by
  classical
  let H := (S \ I).filter (fun x => ¬ (I.filter (fun i => ¬G.Adj i x)).card ≤ t)
  have lo (x : V) (hx : x ∈ H) : t+1 ≤ (I.filter (fun i => ¬G.Adj i x)).card := by
    have h := (Finset.mem_filter.mp hx).2
    omega
  have hi (i : V) (hi : i ∈ I) : (H.filter (fun x => ¬G.Adj i x)).card ≤ D := by
    apply (Finset.card_le_card ?_).trans (cap i hi)
    intro x hx
    obtain ⟨xh,absent⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp xh).1,absent⟩
  have count := Finset.card_nsmul_le_card_nsmul (r := fun x i : V => ¬G.Adj i x)
    (s := H) (t := I) (m := (t+1:ℕ)) (n := D) lo hi
  simpa only [nsmul_eq_mul,Nat.cast_id] using count

/-- The finite certificate allows any integer trace width t and any local
degree cap D. No density estimate or limiting argument is assumed. -/
theorem maximum_trace_order (S I : Finset V) (k t D : ℕ) (hI : I ⊆ S)
    (red : G.IsClique (I : Set V))
    (maximal : ∀ J ⊆ S, G.IsClique (J : Set V) → J.card ≤ I.card)
    (blue : Gᶜ.CliqueFree (k+1)) (room : t ≤ I.card)
    (cap : ∀ i ∈ I, ((S \ I).filter (fun x => ¬G.Adj i x)).card ≤ D) :
    S.card ≤ I.card + I.card.choose t * (classicalRamsey (t+1) (k+1)-1) +
      I.card * D / (t+1) := by
  classical
  have low := small_trace_count G S I k t hI red maximal blue room
  have high := (Nat.le_div_iff_mul_le (by omega : 0<t+1)).mpr (large_trace_count G S I D t cap)
  have split := (S \ I).card_filter_add_card_filter_not
    (fun x => (I.filter (fun i => ¬G.Adj i x)).card ≤ t)
  rw [Finset.card_sdiff_of_subset hI] at split
  have inc := Finset.card_le_card hI
  omega

end Erdos77Traces

#print axioms Erdos77Traces.face_bound
#print axioms Erdos77Traces.small_trace_cover
#print axioms Erdos77Traces.small_trace_count
#print axioms Erdos77Traces.large_trace_count
#print axioms Erdos77Traces.maximum_trace_order
