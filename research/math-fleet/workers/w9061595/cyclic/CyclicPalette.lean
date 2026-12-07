import Mathlib

namespace EFL11.Cyclic

abbrev Point := Fin 11
abbrev Block := Finset Point

/-- Two points with a given sum share a color in the cyclic coloring of the complete graph. -/
def pairColor (label : Point → Point) (e : Block) : Point := ∑ v ∈ e, label v

private theorem partner {P : Block} (hp : P.card = 2) {v : Point} (hv : v ∈ P) :
    ∃ w, v ≠ w ∧ P = {v,w} := by
  obtain ⟨a,b,hab,habP⟩ := Finset.card_eq_two.mp hp
  subst P
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨b,hab,rfl⟩
  · exact ⟨a,hab.symm,Finset.pair_comm _ _⟩

theorem pairColor_at {P : Block} (lab : Point → Point) {v w : Point}
    (hvw : v ≠ w) (hp : P = {v,w}) :
    pairColor lab P = lab v + lab w := by
  simp [pairColor, hp, hvw]

theorem pairs_proper (lab : Point → Point) (hinj : Function.Injective lab)
    {P Q : Block} (hp : P.card = 2) (hq : Q.card = 2) (hne : P ≠ Q)
    (meet : (P ∩ Q).Nonempty) : pairColor lab P ≠ pairColor lab Q := by
  obtain ⟨v,hv⟩ := meet
  obtain ⟨a,hva,pa⟩ := partner hp (Finset.mem_inter.mp hv).1
  obtain ⟨b,hvb,qb⟩ := partner hq (Finset.mem_inter.mp hv).2
  rw [pairColor_at lab hva pa, pairColor_at lab hvb qb]
  intro heq
  have : a=b := hinj (add_left_cancel heq)
  exact hne (pa.trans (by simpa [this] using qb.symm))

/-- At every vertex of a large block, the partner of its proposed color is the
vertex itself or lies with it in another occupied large block. -/
def available (L : Finset Block) (lab : Point → Point) (e : Block) (c : Point) : Prop :=
  ∀ v ∈ e, ∀ w : Point, lab v + lab w = c →
    v = w ∨ ∃ K ∈ L, 3 ≤ K.card ∧ v ∈ K ∧ w ∈ K

theorem available_avoids_pairs (L : Finset Block)
    (linear : ∀ P ∈ L, ∀ Q ∈ L, P ≠ Q → (P ∩ Q).card ≤ 1)
    (lab : Point → Point) {T P : Block} {c : Point} (hpL : P ∈ L) (hp : P.card = 2)
    (hA : available L lab T c) (meet : (T ∩ P).Nonempty) :
    c ≠ pairColor lab P := by
  obtain ⟨v,hv⟩ := meet
  obtain ⟨w,hvw,he⟩ := partner hp (Finset.mem_inter.mp hv).2
  intro eqc
  have sumc := (pairColor_at lab hvw he).symm.trans eqc.symm
  rcases hA v (Finset.mem_inter.mp hv).1 w sumc with bad | ⟨K,hKL,hK,hvK,hwK⟩
  · exact hvw bad
  · have hne : P ≠ K := fun h => by subst K; omega
    have upper := linear P hpL K hKL hne
    have sub : P ⊆ K := by
      intro x hx
      rw [he] at hx
      rcases Finset.mem_insert.mp hx with h | h
      · simpa only [h] using hvK
      · simpa only [Finset.mem_singleton.mp h] using hwK
    rw [Finset.inter_eq_left.mpr sub] at upper
    omega

/-- List-color only the large blocks. Every remaining two-block keeps its
cyclic pair color. The matching constraints at shared vertices prove the
combined coloring directly. -/
theorem extend (L : Finset Block)
    (low : ∀ E ∈ L, 2 ≤ E.card)
    (linear : ∀ P ∈ L, ∀ Q ∈ L, P ≠ Q → (P ∩ Q).card ≤ 1)
    (lab : Point → Point) (hinj : Function.Injective lab)
    (f : Block → Point)
    (uses : ∀ E ∈ L, 3 ≤ E.card → available L lab E (f E))
    (proper : ∀ E ∈ L, ∀ F ∈ L, 3 ≤ E.card → 3 ≤ F.card → E ≠ F →
      (E ∩ F).Nonempty → f E ≠ f F) :
    ∃ c : L → Point, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  refine ⟨fun E => if 3 ≤ E.val.card then f E.val else pairColor lab E.val, ?_⟩
  intro A B hAB meet
  have ne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
  have ha := low A.val A.property
  have hb := low B.val B.property
  by_cases tA : 3 ≤ A.val.card <;> by_cases tB : 3 ≤ B.val.card
  · simpa [tA,tB] using proper _ A.property _ B.property tA tB ne meet
  · simpa [tA,tB] using available_avoids_pairs L linear lab B.property (by omega)
      (uses _ A.property tA) meet
  · have rev : (B.val ∩ A.val).Nonempty := by simpa [Finset.inter_comm] using meet
    simpa [tA,tB] using (available_avoids_pairs L linear lab A.property (by omega)
      (uses _ B.property tB) rev).symm
  · simpa [tA,tB] using pairs_proper lab hinj (by omega) (by omega) ne meet

#print axioms extend
end EFL11.Cyclic
