module
prelude
public import OrderedIntegralAnchors
public import Init.Data.List.Perm
public import Init.Data.List.Pairwise

@[expose] public section
namespace Erdos41.OrderedIntegralAnchors

variable {G : Type u} [Zero G] [Add G] [Sub G]

/-- Pascal's binomial count, with the number of sites as its first parameter. -/
def ways : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => ways n (k+1) + ways n k

/-- Sums of k different list positions. Each choice occurs once before values are identified. -/
def level : List G → Nat → List G
  | _, 0 => [0]
  | [], _+1 => []
  | x::s, k+1 => level s (k+1) ++ (level s k).map (x+·)

omit [Sub G] in
theorem level_length (s : List G) (k : Nat) :
    (level s k).length = ways s.length k := by
  induction s generalizing k with
  | nil => cases k <;> rfl
  | cons x s ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [level, List.length_append, List.length_map, List.length_cons, ways, ih]

theorem level_mem_span (s : List G) (k : Nat) {z : G} (h : z ∈ level s k) :
    Span s z := by
  induction s generalizing k z with
  | nil =>
    cases k with
    | zero =>
      have hz : z = 0 := List.mem_singleton.mp h
      exact hz.symm ▸ Span.zero
    | succ k => cases h
  | cons x s ih =>
    cases k with
    | zero =>
      have hz : z = 0 := List.mem_singleton.mp h
      exact hz.symm ▸ Span.zero
    | succ k =>
      rcases List.mem_append.mp h with old | new
      · exact (ih _ old).cons x
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp new
        exact .add (.member (List.Mem.head _)) ((ih _ hy).cons x)

omit [Sub G] in
theorem level_sublist {a s : List G} (sub : a.Sublist s) (k : Nat) :
    level a k ⊆ level s k := by
  induction sub generalizing k with
  | slnil => exact fun _ h => h
  | cons x _ ih =>
    cases k with
    | zero => simpa only [level] using (List.Subset.refl ([0] : List G))
    | succ k => exact fun _ h => List.mem_append_left _ (ih _ h)
  | cons_cons x _ ih =>
    cases k with
    | zero => simpa only [level] using (List.Subset.refl ([0] : List G))
    | succ k =>
      intro z hz
      rcases List.mem_append.mp hz with old | new
      · exact List.mem_append_left _ (ih _ old)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp new
        exact List.mem_append_right _ (List.mem_map_of_mem (ih _ hy))

theorem level_nodup
    (cancel : ∀ a b c : G, a+b = a+c → b=c)
    (recover : ∀ a b : G, (a+b)-b=a)
    {s : List G} (hi : Independent s) (k : Nat) : (level s k).Nodup := by
  induction hi generalizing k with
  | nil => cases k <;> simp [level]
  | @cons x s fresh _ ih =>
    cases k with
    | zero => simp [level]
    | succ k =>
      apply List.nodup_append.mpr
      refine ⟨ih _, ?_, ?_⟩
      · exact List.Pairwise.map (x+·) (fun y z neq eq => neq (cancel x y z eq)) (ih k)
      · intro y hy z hz eq
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
        have hyspan : Span s (x+w) := eq ▸ level_mem_span s _ hy
        exact fresh (recover x w ▸ Span.sub hyspan (level_mem_span s _ hw))

/-- A single list of actual anchors spans all sites, and every k-subset capacity
bounds its k-th binomial coefficient simultaneously. -/
theorem anchors_with_capacity
    (cancel : ∀ a b c : G, a+b = a+c → b=c)
    (recover : ∀ a b : G, (a+b)-b=a) (sites : List G) :
    ∃ a : List G, a.Sublist sites ∧ (∀ x ∈ sites, Span a x) ∧
      ∀ (k : Nat) (allowed : List G), level sites k ⊆ allowed → ways a.length k ≤ allowed.length := by
  obtain ⟨a, sub, hi, spans⟩ := choose_anchors sites
  refine ⟨a, sub, spans, ?_⟩
  intro k allowed covers
  rw [← level_length a k]
  exact (level_nodup cancel recover hi k).length_le_of_subset
    (fun _ h => covers (level_sublist sub k h))

end Erdos41.OrderedIntegralAnchors
#print axioms Erdos41.OrderedIntegralAnchors.anchors_with_capacity
