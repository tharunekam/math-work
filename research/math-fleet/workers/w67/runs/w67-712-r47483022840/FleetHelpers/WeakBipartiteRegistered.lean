import FleetHelpers.WeakBipartiteOrdinary
import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

noncomputable section
namespace FleetHelpers.WeakBipartiteRegistered
open Finset WeakBipartiteOrdinary
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def actualA (H : Finset (Finset (I⊕J))) (i k : I) (j : J) : Bool :=
  decide (({Sum.inl i,Sum.inl k,Sum.inr j}:Finset (I⊕J))∈H)
def actualB (H : Finset (Finset (I⊕J))) (i : I) (j l : J) : Bool :=
  decide (({Sum.inl i,Sum.inr j,Sum.inr l}:Finset (I⊕J))∈H)

theorem four_subsets {V : Type*} [DecidableEq V] (i k j l : V) (t : Finset V)
    (ht : t∈({i,k,j,l}:Finset V).powersetCard 3) :
    t={i,k,j} ∨ t={i,k,l} ∨ t={i,j,l} ∨ t={k,j,l} := by
  obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp card
  subst t
  have ha := sub (show a∈({a,b,c}:Finset V) by simp)
  have hb := sub (show b∈({a,b,c}:Finset V) by simp)
  have hc := sub (show c∈({a,b,c}:Finset V) by simp)
  simp only [mem_insert,mem_singleton] at ha hb hc
  rcases ha with h|h|h|h <;> subst a <;>
    rcases hb with h|h|h|h <;> subst b <;>
    rcases hc with h|h|h|h <;> subst c <;> simp_all [insert_comm,pair_comm]

theorem no_rectangle (H : Finset (Finset (I⊕J))) (hu : H.IsUniform 3)
    (hf : ¬H.ContainsCompleteHypergraph 3 4) : WeakBipartiteSampling.squareFree (actualA H) (actualB H) := by
  intro i k j l all
  simp only [actualA,actualB,decide_eq_true_eq] at all
  obtain ⟨a,b,c,d⟩ := all
  have ik : i≠k := by
    rintro rfl
    have h := hu _ a
    simp at h
  have jl : j≠l := by
    rintro rfl
    have h := hu _ c
    simp at h
  apply hf
  refine ⟨{Sum.inl i,Sum.inl k,Sum.inr j,Sum.inr l},by simp [ik,jl],?_⟩
  intro t ht
  rcases four_subsets _ _ _ _ t ht with h|h|h|h <;> subst t <;> first | exact a | exact b | exact c | exact d

theorem upper (H : Finset (Finset (I⊕J))) (hu : H.IsUniform 3)
    (hf : ¬H.ContainsCompleteHypergraph 3 4)
    (left : ∀ i k l : I,({Sum.inl i,Sum.inl k,Sum.inl l}:Finset (I⊕J))∉H)
    (right : ∀ i k l : J,({Sum.inr i,Sum.inr k,Sum.inr l}:Finset (I⊕J))∉H)
    (hj : 0<Fintype.card J) (sized : Fintype.card J≤Fintype.card I) :
    729*(6*H.card)≤400*(Fintype.card I+Fintype.card J)^3 := by
  apply normalized H hu (actualA H) (actualB H) _ (no_rectangle H hu hf) hj sized
  intro i j k h
  rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k
  all_goals first
    | exact (left _ _ _ h).elim
    | exact (right _ _ _ h).elim
    | simpa only [rule,actualA,actualB,decide_eq_true_eq,insert_comm,pair_comm] using h

def mixed (H : Finset (Finset (I⊕J))) : Finset (Finset (I⊕J)) := by
  classical
  exact H.filter fun e=>(∃ i : I,Sum.inl i∈e) ∧ (∃ j : J,Sum.inr j∈e)

theorem mixed_bound (H : Finset (Finset (I⊕J))) (hu : H.IsUniform 3)
    (hf : ¬H.ContainsCompleteHypergraph 3 4) (hj : 0<Fintype.card J)
    (sized : Fintype.card J≤Fintype.card I) :
    729*(6*(mixed H).card)≤400*(Fintype.card I+Fintype.card J)^3 := by
  classical
  have sub : mixed H ⊆ H := filter_subset _ _
  apply upper _ (fun e he=>hu e (sub he)) _ _ _ hj sized
  · rintro ⟨s,hs,h⟩
    exact hf ⟨s,hs,h.trans sub⟩
  · intro i k l he
    obtain ⟨j,hj⟩ := (mem_filter.mp he).2.2
    simpa using hj
  · intro j k l he
    obtain ⟨i,hi⟩ := (mem_filter.mp he).2.1
    simpa using hi

/-- At the five-ninths ordered density, every two-colouring of a
tetrahedron-free triple family leaves a positive mass of monochromatic edges. -/
theorem monochromatic_gap (H : Finset (Finset (I⊕J))) (hu : H.IsUniform 3)
    (hf : ¬H.ContainsCompleteHypergraph 3 4) (hj : 0<Fintype.card J)
    (sized : Fintype.card J≤Fintype.card I)
    (dense : 5*(Fintype.card I+Fintype.card J)^3≤54*H.card) :
    5*(Fintype.card I+Fintype.card J)^3≤729*(6*(H\mixed H).card) := by
  classical
  have bound := mixed_bound H hu hf hj sized
  have sub : mixed H⊆H := filter_subset _ _
  have count := card_sdiff_add_card_eq_card sub
  omega

end FleetHelpers.WeakBipartiteRegistered
