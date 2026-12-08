import Init

/-! Two layers of a supplier graph give twice as many distinct vertices as the seed layer. -/
namespace SeedExpansion

private theorem choose_children (eligible : Nat → Prop) (supplies : Nat → Nat → Prop)
    (seeds : List Nat) :
    (∀ q ∈ seeds, ∃ c, eligible c ∧ supplies q c) →
    ∃ child : Nat → Nat, ∀ q ∈ seeds, eligible (child q) ∧ supplies q (child q) := by
  induction seeds with
  | nil => exact fun _ => ⟨fun _ => 0, by simp⟩
  | cons p ps ih =>
    intro available
    obtain ⟨c, ec, pc⟩ := available p (List.mem_cons_self ..)
    obtain ⟨f, hf⟩ := ih (fun q hq => available q (List.mem_cons_of_mem p hq))
    refine ⟨fun q => if q = p then c else f q, ?_⟩
    intro q hq
    by_cases eq : q = p
    · subst q
      simp only [if_true]
      exact ⟨ec, pc⟩
    · simpa only [if_neg eq] using hf q ((List.mem_cons.mp hq).resolve_left eq)

/-- Each seed has an eligible child with a unique supplier. If a common parent supplied all
seeds and is outside the seed list, selecting one child per seed gives a support list of length
twice the seed count, without repeated vertices. The common parent may in particular be 53. -/
theorem two_layer_support {parent : Nat} {eligible : Nat → Prop} {supplies : Nat → Nat → Prop}
    (seeds : List Nat) (distinct : seeds.Nodup)
    (from_parent : ∀ q ∈ seeds, supplies parent q) (other : ∀ q ∈ seeds, q ≠ parent)
    (available : ∀ q ∈ seeds, ∃ c, eligible c ∧ supplies q c)
    (unique : ∀ {p r c}, eligible c → supplies p c → supplies r c → p = r) :
    ∃ children : List Nat, children.length = seeds.length ∧ (seeds ++ children).Nodup ∧
      (seeds ++ children).length = 2 * seeds.length ∧
      (∀ q ∈ seeds, ∃ c ∈ children, eligible c ∧ supplies q c) ∧
      (∀ c ∈ children, eligible c ∧ ∃ q ∈ seeds, supplies q c) := by
  obtain ⟨child, chosen⟩ := choose_children eligible supplies seeds available
  have child_distinct : (seeds.map child).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (p := distinct)
    intro p r hp hr ne eq
    have first := (chosen p hp).2
    rw [eq] at first
    exact ne (unique (chosen r hr).1 first (chosen r hr).2)
  have separated : ∀ a ∈ seeds, ∀ c ∈ seeds.map child, a ≠ c := by
    intro a ha c hc eq
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    have common := from_parent a ha
    rw [eq] at common
    exact other q hq (unique (chosen q hq).1 (chosen q hq).2 common)
  refine ⟨seeds.map child, List.length_map child, List.nodup_append.mpr ⟨distinct, child_distinct, separated⟩,
    ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]
    omega
  · intro q hq
    exact ⟨child q, List.mem_map_of_mem hq, chosen q hq⟩
  · intro c hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    exact ⟨(chosen q hq).1, q, hq, (chosen q hq).2⟩

end SeedExpansion
