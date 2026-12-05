module
public import ReducedExcluded
public import ProfileRules
public section
namespace Erdos132.Coverage.ProfileOrbit
open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.Coverage.ProfileRules
open Erdos132.Coverage.ReducedExcluded

abbrev Graph (n : Nat) := Fin n → Fin n → Fin 4

@[expose] def model (n code : Nat) : Graph n :=
  fun i j => packed n code (lower i j) (upper i j)

@[expose] def Embeds {m n : Nat} (small : Graph m) (large : Graph n) : Prop :=
  ∃ (f : Fin m → Fin n) (π : Fin 4 → Fin 4),
    (∀ i j, f i = f j → i = j) ∧ (∀ a b, π a = π b → a = b) ∧
    ∀ i j, i ≠ j → large (f i) (f j) = π (small i j)

theorem compose {m n k : Nat} {x : Graph m} {y : Graph n} {z : Graph k}
    (hxy : Embeds x y) (hyz : Embeds y z) : Embeds x z := by
  obtain ⟨f,a,finj,ainj,ef⟩ := hxy
  obtain ⟨g,b,ginj,binj,eg⟩ := hyz
  refine ⟨fun i => g (f i),fun c => b (a c),?_,?_,?_⟩
  · exact fun i j eq => finj i j (ginj _ _ eq)
  · exact fun i j eq => ainj i j (binj _ _ eq)
  · intro i j ne
    rw [eg _ _ (fun h => ne (finj _ _ h)),ef _ _ ne]

theorem embeds_of_full {t m parent small w : Nat} {ht : 0<t}
    {rows : Fin t → Fin 6 → Fin 4} {cross : Fin t → Fin t → Fin 4}
    (h : ProfileGraph.FullValid ht m parent small w rows cross) :
    Embeds (model m small) (ProfileGraph.graph ht parent id rows cross) :=
  ⟨site (by omega) w,colour w,h.1,h.2.1,h.2.2⟩

structure Entry where
  n : Nat
  code : Nat
  word : Nat

@[expose] def check (o : Entry) : Bool :=
  if h : 0<o.n then excluded (modelId o.word) && (sites (modelId o.word) == o.n) &&
    decide (Valid (sites (modelId o.word)) o.n h (codes (modelId o.word)) o.code o.word)
  else false

theorem checked_embeds (o : Entry) (h : check o = true) :
    excluded (modelId o.word) = true ∧
    Embeds (model (sites (modelId o.word)) (codes (modelId o.word))) (model o.n o.code) := by
  unfold check at h
  split at h
  next hn =>
    obtain ⟨allowed,checked⟩ := Bool.and_eq_true_iff.mp h
    have hv := of_decide_eq_true checked
    exact ⟨(Bool.and_eq_true_iff.mp allowed).1,site hn o.word,colour o.word,hv.1,hv.2.1,hv.2.2⟩
  next => simp at h

/-- One kernel check of an orbit representative supplies its obstruction for
every later placement of that representative in any ambient graph. -/
theorem forbidden_of_subgraph {k : Nat} (o : Entry) (h : check o = true)
    (ambient : Graph k) (placement : Embeds (model o.n o.code) ambient) :
    ∃ id : Id, excluded id = true ∧ Embeds (model (sites id) (codes id)) ambient :=
  ⟨modelId o.word,(checked_embeds o h).1,compose (checked_embeds o h).2 placement⟩

end Erdos132.Coverage.ProfileOrbit
#print axioms Erdos132.Coverage.ProfileOrbit.compose
#print axioms Erdos132.Coverage.ProfileOrbit.embeds_of_full
#print axioms Erdos132.Coverage.ProfileOrbit.forbidden_of_subgraph
