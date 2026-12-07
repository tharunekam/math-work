import SidonRepairMatching

namespace SidonRepairEquivalence

open SidonInsertion (Row Valid Incident)
open SidonRepairMatching (Covers Matching hitRows)

private theorem insert_of_no_collision {T : Set ℕ} {x : ℕ} (sid : IsSidon T)
    (regular : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, x+a ≠ b+c)
    (mid : ∀ b ∈ T, ∀ c ∈ T, x+x ≠ b+c) : IsSidon (insert x T) := by
  intro a ha b hb c hc d hd hs
  rcases ha with rfl | ha <;> rcases hb with rfl | hb <;>
    rcases hc with rfl | hc <;> rcases hd with rfl | hd
  all_goals first
    | omega
    | exact sid _ ha _ hb _ hc _ hd hs
    | exact (mid _ hb _ hd (by omega)).elim
    | exact (mid _ ha _ hc (by omega)).elim
    | exact (regular _ hc _ hb _ hd (by omega)).elim
    | exact (regular _ hd _ ha _ hc (by omega)).elim
    | exact (regular _ ha _ hb _ hd (by omega)).elim
    | exact (regular _ hb _ ha _ hc (by omega)).elim

/-- Covering all regular collisions and the possible unique midpoint pair
is necessary and sufficient for the repaired set itself to be Sidon. -/
theorem repair_iff {S : Set ℕ} (sid : IsSidon S) {x : ℕ} (hx : x ∉ S)
    (E : Finset Row) (complete : ∀ r, r ∈ E ↔ Valid S x r) (D : Finset ℕ) :
    IsSidon (insert x (S \ (D : Set ℕ))) ↔
      Covers E (hitRows E) D ∧
      ∀ b ∈ S, ∀ c ∈ S, x+x = b+c → b ∈ D ∨ c ∈ D := by
  constructor
  · intro restored
    constructor
    · intro e he
      obtain ⟨m, hm, hi⟩ := SidonInsertion.deletion_meets_row hx D restored
        ((complete e).mp he)
      exact ⟨m, hm, Finset.mem_filter.mpr ⟨he, hi⟩⟩
    · intro b hb c hc eqn
      by_contra hn
      obtain ⟨hbd, hcd⟩ := not_or.mp hn
      have h := restored x (Set.mem_insert _ _)
        b (Set.mem_insert_of_mem _ ⟨hb,hbd⟩) x (Set.mem_insert _ _)
        c (Set.mem_insert_of_mem _ ⟨hc,hcd⟩) eqn
      rcases h with he | he
      · exact hx (by simpa only [he.1] using hb)
      · exact hx (by simpa only [he.1] using hc)
  · rintro ⟨cover, midpoint⟩
    apply insert_of_no_collision (T := S \ (D : Set ℕ))
    · intro a ha b hb c hc d hd eqn
      exact sid _ ha.1 _ hb.1 _ hc.1 _ hd.1 eqn
    · have sorted (a b c : ℕ) (ha : a ∈ S \ (D : Set ℕ)) (hb : b ∈ S \ (D : Set ℕ))
          (hc : c ∈ S \ (D : Set ℕ)) (order : b ≤ c) (eqn : x+a = b+c) : False := by
        let r : Row := ⟨a,b,c⟩
        have valid : Valid S x r := ⟨ha.1,hb.1,hc.1,order,eqn⟩
        obtain ⟨m, hm, hh⟩ := cover r ((complete r).mpr valid)
        have incident : a=m ∨ b=m ∨ c=m := (Finset.mem_filter.mp hh).2
        rcases incident with he | he | he
        · exact ha.2 (Finset.mem_coe.mpr (he.symm ▸ hm))
        · exact hb.2 (Finset.mem_coe.mpr (he.symm ▸ hm))
        · exact hc.2 (Finset.mem_coe.mpr (he.symm ▸ hm))
      intro a ha b hb c hc eqn
      rcases le_total b c with h | h
      · exact sorted a b c ha hb hc h eqn
      · exact sorted a c b ha hc hb h (by omega)
    · intro b hb c hc eqn
      rcases midpoint b hb.1 c hc.1 eqn with h | h
      · exact hb.2 h
      · exact hc.2 h

/-- When x has no old midpoint pair, the optimal covering cost from the
matching theorem is the minimum cost of an actual Sidon repair. -/
theorem optimal_repair_no_midpoint {S : Set ℕ} (sid : IsSidon S) {x : ℕ} (hx : x ∉ S)
    (E : Finset Row) (complete : ∀ r, r ∈ E ↔ Valid S x r) (P : Finset ℕ)
    (old : ∀ m ∈ P, m ∈ S) (available : Covers E (hitRows E) P)
    (mid : ∀ b ∈ S, ∀ c ∈ S, x+x ≠ b+c) :
    ∃ D ⊆ P, IsSidon (insert x (S \ (D : Set ℕ))) ∧ ∃ M ⊆ P, Matching (hitRows E) M ∧
      E.card = D.card + M.card ∧
      (∀ D' ⊆ P, IsSidon (insert x (S \ (D' : Set ℕ))) → D.card ≤ D'.card) ∧
      (∀ M' ⊆ P, Matching (hitRows E) M' → M'.card ≤ M.card) := by
  obtain ⟨D, hDP, cover, M, hMP, hM, eqn, hD, maxM⟩ :=
    SidonRepairMatching.sidon_regular_matching sid hx E (fun e h => (complete e).mp h) P old available
  have repaired := (repair_iff sid hx E complete D).mpr
    ⟨cover, fun b hb c hc eqn' => (mid b hb c hc eqn').elim⟩
  exact ⟨D, hDP, repaired, M, hMP, hM, eqn,
    fun D' hp hsid => hD D' hp ((repair_iff sid hx E complete D').mp hsid).1, maxM⟩

end SidonRepairEquivalence
