import CyclicPalette

namespace EFL11.Cyclic

def triples (L : Finset Block) : Finset Block := L.filter (fun E => 3 ≤ E.card)

def hasPalette (P : Finset Block) : Prop :=
  ∃ lab : Point → Point, Function.Injective lab ∧ ∃ g : Block → Point,
    (∀ E ∈ P, available P lab E (g E)) ∧
    ∀ E ∈ P, ∀ F ∈ P, E ≠ F → (E ∩ F).Nonempty → g E ≠ g F

def packing (P : Finset Block) : Prop :=
  (∀ E ∈ P, E.card = 3) ∧ ∀ E ∈ P, ∀ F ∈ P, E ≠ F → (E ∩ F).card ≤ 1

theorem extracted_packing (L : Finset Block)
    (linear : ∀ P ∈ L, ∀ Q ∈ L, P ≠ Q → (P ∩ Q).card ≤ 1)
    (rank : ∀ E ∈ L, E.card ≤ 3) : packing (triples L) := by
  constructor
  · intro E hE
    rcases Finset.mem_filter.mp hE with ⟨h,h'⟩
    exact le_antisymm (rank E h) h'
  · intro E hE F hF ne
    exact linear _ (Finset.mem_filter.mp hE).1 _ (Finset.mem_filter.mp hF).1 ne

theorem palette_completes (L : Finset Block)
    (low : ∀ E ∈ L, 2 ≤ E.card)
    (linear : ∀ P ∈ L, ∀ Q ∈ L, P ≠ Q → (P ∩ Q).card ≤ 1)
    (hp : hasPalette (triples L)) :
    ∃ c : L → Point, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨lab,hinj,g,uses,proper⟩ := hp
  apply extend L low linear lab hinj g
  · intro E hE ht v hv w hw
    rcases uses E (Finset.mem_filter.mpr ⟨hE,ht⟩) v hv w hw with eq | ⟨K,hK,hc,hvK,hwK⟩
    · exact Or.inl eq
    · exact Or.inr ⟨K,(Finset.mem_filter.mp hK).1,hc,hvK,hwK⟩
  · intro E hE F hF htE htF ne meet
    exact proper E (Finset.mem_filter.mpr ⟨hE,htE⟩)
      F (Finset.mem_filter.mpr ⟨hF,htF⟩) ne meet

def rename (p : Point ≃ Point) (E : Block) : Block := E.map p.toEmbedding

def relabel (p : Point ≃ Point) (P : Finset Block) : Finset Block := P.image (rename p)

theorem mem_rename (p : Point ≃ Point) (E : Block) (v : Point) :
    p v ∈ rename p E ↔ v ∈ E := by simp [rename]

theorem rename_injective (p : Point ≃ Point) : Function.Injective (rename p) := by
  intro E F eqn
  ext v
  rw [← mem_rename p E v, eqn, mem_rename]

theorem card_rename (p : Point ≃ Point) (E : Block) : (rename p E).card = E.card := by
  simp [rename]

theorem mapped_mem (p : Point ≃ Point) {E : Block} {P : Finset Block} (h : E ∈ P) :
    rename p E ∈ relabel p P := Finset.mem_image.mpr ⟨E,h,rfl⟩

theorem palette_pullback (p : Point ≃ Point) (P : Finset Block)
    (h : hasPalette (relabel p P)) : hasPalette P := by
  obtain ⟨lab,hinj,g,uses,proper⟩ := h
  refine ⟨lab ∘ p,hinj.comp p.injective,g ∘ rename p,?_,?_⟩
  · intro E hE v hv w eqc
    have hU := uses _ (mapped_mem p hE)
    rcases hU (p v) ((mem_rename p E v).2 hv) (p w) eqc with hEq | ⟨K,hK,hc,hvK,hwK⟩
    · exact Or.inl (p.injective hEq)
    · obtain ⟨K0,h0,rfl⟩ := Finset.mem_image.mp hK
      exact Or.inr ⟨K0,h0,(card_rename p K0) ▸ hc,(mem_rename p K0 v).1 hvK,
        (mem_rename p K0 w).1 hwK⟩
  · intro E hE F hF ne meet
    apply proper _ (mapped_mem p hE) _ (mapped_mem p hF) (fun he => ne (rename_injective p he))
    obtain ⟨v,hv⟩ := meet
    exact ⟨p v,Finset.mem_inter.mpr
      ⟨(mem_rename p E v).2 (Finset.mem_inter.mp hv).1,
       (mem_rename p F v).2 (Finset.mem_inter.mp hv).2⟩⟩

#print axioms palette_completes
#print axioms palette_pullback
end EFL11.Cyclic
