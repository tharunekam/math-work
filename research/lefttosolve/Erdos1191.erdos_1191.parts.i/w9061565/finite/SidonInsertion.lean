import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Basic

namespace SidonInsertion

/-- With x outside S, fixing either old partner b in x+a=b+c fixes both
remaining positions. The argument works on naturals without truncated differences. -/
theorem fixed_partner {S : Set ℕ} (sid : IsSidon S) {x b a c a' c' : ℕ}
    (hx : x ∉ S) (hb : b ∈ S) (ha : a ∈ S) (hc : c ∈ S)
    (ha' : a' ∈ S) (hc' : c' ∈ S)
    (h1 : x+a = b+c) (h2 : x+a' = b+c') : a = a' ∧ c = c' := by
  have hxb : x ≠ b := by intro he; subst b; exact hx hb
  have heq : c+a' = c'+a := by omega
  rcases sid c hc c' hc' a' ha' a ha heq with h | h
  · exact ⟨h.2.symm, h.1⟩
  · omega

/-- For fixed a, one unordered pair of old partners is possible, including doubles. -/
theorem fixed_singleton {S : Set ℕ} (sid : IsSidon S) {x a b c b' c' : ℕ}
    (hb : b ∈ S) (hc : c ∈ S) (hb' : b' ∈ S) (hc' : c' ∈ S)
    (h1 : x+a = b+c) (h2 : x+a = b'+c') :
    (b = b' ∧ c = c') ∨ (b = c' ∧ c = b') :=
  sid b hb b' hb' c hc c' hc' (h1.symm.trans h2)

@[ext] structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

def Valid (S : Set ℕ) (x : ℕ) (r : Row) : Prop :=
  r.a ∈ S ∧ r.b ∈ S ∧ r.c ∈ S ∧ r.b ≤ r.c ∧ x+r.a = r.b+r.c

def Incident (m : ℕ) (r : Row) : Prop := r.a = m ∨ r.b = m ∨ r.c = m

instance (m : ℕ) (r : Row) : Decidable (Incident m r) := by unfold Incident; infer_instance

theorem singleton_rows_eq {S : Set ℕ} (sid : IsSidon S) {x : ℕ} {r v : Row}
    (hr : Valid S x r) (hv : Valid S x v) (ha : r.a = v.a) : r = v := by
  obtain ⟨_,hb,hc,hbc,he⟩ := hr
  obtain ⟨_,hb',hc',hbc',he'⟩ := hv
  have ht : x+r.a = v.b+v.c := by rw [ha]; exact he'
  rcases fixed_singleton sid hb hc hb' hc' he ht with h | h
  · exact Row.ext ha h.1 h.2
  · apply Row.ext <;> omega

private theorem other_partner {S : Set ℕ} {x m : ℕ} {r : Row}
    (hr : Valid S x r) (hm : r.b = m ∨ r.c = m) :
    ∃ c ∈ S, x+r.a = m+c := by
  obtain ⟨_,hb,hc,_,he⟩ := hr
  rcases hm with h | h
  · exact ⟨r.c, hc, by omega⟩
  · exact ⟨r.b, hb, by omega⟩

theorem partner_rows_eq {S : Set ℕ} (sid : IsSidon S) {x m : ℕ} (hx : x ∉ S)
    (hm : m ∈ S) {r v : Row} (hr : Valid S x r) (hv : Valid S x v)
    (h1 : r.b = m ∨ r.c = m) (h2 : v.b = m ∨ v.c = m) : r = v := by
  obtain ⟨c,hc,he⟩ := other_partner hr h1
  obtain ⟨c',hc',he'⟩ := other_partner hv h2
  exact singleton_rows_eq sid hr hv (fixed_partner sid hx hm hr.1 hc hv.1 hc' he he').1

theorem degree_le_two {S : Set ℕ} (sid : IsSidon S) {x m : ℕ} (hx : x ∉ S)
    (hm : m ∈ S) (E : Finset Row) (hE : ∀ r ∈ E, Valid S x r) :
    (E.filter (Incident m)).card ≤ 2 := by
  let A := E.filter (fun r => r.a = m)
  let B := E.filter (fun r => r.b = m ∨ r.c = m)
  have hA : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro r hr v hv
    obtain ⟨hr', h1⟩ := Finset.mem_filter.mp hr
    obtain ⟨hv', h2⟩ := Finset.mem_filter.mp hv
    exact singleton_rows_eq sid (hE r hr') (hE v hv') (h1.trans h2.symm)
  have hB : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro r hr v hv
    obtain ⟨hr', h1⟩ := Finset.mem_filter.mp hr
    obtain ⟨hv', h2⟩ := Finset.mem_filter.mp hv
    exact partner_rows_eq sid hx hm (hE r hr') (hE v hv') h1 h2
  have hsub : E.filter (Incident m) ⊆ A ∪ B := by
    intro r hr
    obtain ⟨he, hhit⟩ := Finset.mem_filter.mp hr
    rcases hhit with ha | hbc
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨he, ha⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨he, hbc⟩))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A B).trans (by omega))

theorem deletion_meets_row {S : Set ℕ} {x : ℕ} (hx : x ∉ S) (D : Finset ℕ)
    (restored : IsSidon (insert x (S \ (D : Set ℕ)))) {r : Row} (hr : Valid S x r) :
    ∃ m ∈ D, Incident m r := by
  obtain ⟨ha,hb,hc,_,he⟩ := hr
  by_contra! hn
  have haD : r.a ∉ D := fun hh => hn r.a hh (.inl rfl)
  have hbD : r.b ∉ D := fun hh => hn r.b hh (.inr (.inl rfl))
  have hcD : r.c ∉ D := fun hh => hn r.c hh (.inr (.inr rfl))
  have h := restored x (Set.mem_insert _ _) r.b (Set.mem_insert_of_mem _ ⟨hb,hbD⟩)
    r.a (Set.mem_insert_of_mem _ ⟨ha,haD⟩) r.c (Set.mem_insert_of_mem _ ⟨hc,hcD⟩) he
  rcases h with h | h
  · apply hx
    rw [h.1]
    exact hb
  · apply hx
    rw [h.1]
    exact hc

theorem deletion_bound {S : Set ℕ} (sid : IsSidon S) {x : ℕ} (hx : x ∉ S)
    (E : Finset Row) (hE : ∀ r ∈ E, Valid S x r)
    (D : Finset ℕ) (hD : ∀ m ∈ D, m ∈ S)
    (restored : IsSidon (insert x (S \ (D : Set ℕ)))) : E.card ≤ 2*D.card := by
  have hsub : E ⊆ D.biUnion (fun m => E.filter (Incident m)) := by
    intro r hr
    obtain ⟨m, hm, hi⟩ := deletion_meets_row hx D restored (hE r hr)
    exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨hr, hi⟩⟩
  calc
    E.card ≤ (D.biUnion (fun m => E.filter (Incident m))).card := Finset.card_le_card hsub
    _ ≤ ∑ m ∈ D, (E.filter (Incident m)).card := Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ D, 2 := Finset.sum_le_sum fun m hm => degree_le_two sid hx (hD m hm) E hE
    _ = 2*D.card := by simp [Nat.mul_comm]

end SidonInsertion
