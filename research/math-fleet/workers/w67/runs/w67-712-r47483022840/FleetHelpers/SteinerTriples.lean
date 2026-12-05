import FleetHelpers.SteinerDuality

/-! A commutative idempotent operation satisfying x*(x*y)=y gives a Steiner triple system. -/

namespace FleetHelpers.SteinerTriples

open Finset FleetHelpers.CoveringDuality

variable {α : Type*} [DecidableEq α]

def block (op : α → α → α) (x y : α) : Finset α := {x,y,op x y}

omit [DecidableEq α] in
theorem third_distinct (op : α → α → α) (idem : ∀ x, op x x = x)
    (sym : ∀ x y, op x y = op y x) (cancel : ∀ x y, op x (op x y) = y)
    {x y : α} (hne : x ≠ y) : op x y ≠ x ∧ op x y ≠ y := by
  constructor
  · intro eq
    have h := cancel x y
    rw [eq,idem] at h
    exact hne h
  · intro eq
    have h := cancel y x
    rw [sym y x,eq,idem] at h
    exact hne h.symm

private theorem swap_block (op : α → α → α) (sym : ∀ x y, op x y = op y x)
    (x y : α) : block op y x = block op x y := by
  ext a
  simp only [block, mem_insert, mem_singleton, sym y x]
  tauto

private theorem third_block (op : α → α → α) (cancel : ∀ x y, op x (op x y) = y)
    (x y : α) : block op x (op x y) = block op x y := by
  ext a
  simp only [block, mem_insert, mem_singleton, cancel]
  tauto

theorem determined_by_two (op : α → α → α) (sym : ∀ x y, op x y = op y x)
    (cancel : ∀ x y, op x (op x y) = y) {a b x y : α} (hxy : x ≠ y)
    (hx : x ∈ block op a b) (hy : y ∈ block op a b) : block op x y = block op a b := by
  have ab := swap_block op sym a b
  have at' := third_block op cancel a b
  have bt : block op b (op a b) = block op a b := by
    calc
      _ = block op b (op b a) := by rw [sym a b]
      _ = block op b a := third_block op cancel b a
      _ = _ := ab
  simp only [block, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first | exact (hxy rfl).elim | rfl | exact ab | exact at' | exact bt |
    exact (swap_block op sym _ _).trans at' | exact (swap_block op sym _ _).trans bt

def lines [Fintype α] (op : α → α → α) : Finset (Finset α) :=
  univ.biUnion fun x => (univ.erase x).image (block op x)

theorem lines_uniform [Fintype α] (op : α → α → α) (idem : ∀ x, op x x = x)
    (sym : ∀ x y, op x y = op y x) (cancel : ∀ x y, op x (op x y) = y) :
    (lines op).IsUniform 3 := by
  intro B hb
  obtain ⟨x,_,hs⟩ := mem_biUnion.mp hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
  have hxy := (mem_erase.mp hy).1.symm
  obtain ⟨h1,h2⟩ := third_distinct op idem sym cancel hxy
  simp [block,hxy,h1.symm,h2.symm]

theorem unique_line [Fintype α] (op : α → α → α)
    (sym : ∀ x y, op x y = op y x) (cancel : ∀ x y, op x (op x y) = y) :
    ∀ T ∈ (univ : Finset α).powersetCard 2, ((lines op).filter fun B => T ⊆ B).card = 1 := by
  intro T ht
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ht).2
  have hline : block op x y ∈ lines op :=
    mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨y,mem_erase.mpr ⟨hxy.symm,mem_univ _⟩,rfl⟩⟩
  have exactSet : ((lines op).filter fun B => ({x,y} : Finset α) ⊆ B) = {block op x y} := by
    ext B
    constructor
    · intro hb
      obtain ⟨hB,inside⟩ := mem_filter.mp hb
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp hB
      obtain ⟨b,_,rfl⟩ := mem_image.mp ha
      exact mem_singleton.mpr (determined_by_two op sym cancel hxy
        (inside (by simp)) (inside (by simp))).symm
    · intro hb
      rw [mem_singleton.mp hb]
      exact mem_filter.mpr ⟨hline, by simp [block]⟩
  rw [exactSet,card_singleton]

end FleetHelpers.SteinerTriples
