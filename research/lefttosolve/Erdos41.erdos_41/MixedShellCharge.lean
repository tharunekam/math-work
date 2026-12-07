module
prelude
public import Init.Data.List.Perm
public import Init.Data.List.Lemmas
public import Init.Data.Int.Order
public import Init.RCases
public import Init.Omega

@[expose] public section
namespace Erdos41.MixedShellCharge

/-- A tagged signed triple with two positive roles and one negative role. -/
structure Record (σ : Type) where
  shell : σ
  old : Nat
  high : Nat
  neg : Nat
  deriving DecidableEq

def value {σ : Type} (r : Record σ) : Int := ((r.old + r.high : Nat) : Int) - r.neg

def Recover {σ : Type} (rows : List (Record σ)) : Prop :=
  ∀ r ∈ rows, ∀ s ∈ rows, value r = value s → r.neg = s.neg ∧
    ((r.old = s.old ∧ r.high = s.high) ∨ (r.old = s.high ∧ r.high = s.old))

/-- The signed high edge may occur in several chosen records but belongs to only one shell. -/
def EdgeTag {σ : Type} (rows : List (Record σ)) : Prop :=
  ∀ r ∈ rows, ∀ s ∈ rows, r.high = s.high → r.neg = s.neg → r.shell = s.shell

private theorem nodup_image {α β : Type} (f : α → β) (rows : List α)
    (distinct : rows.Nodup)
    (inj : ∀ r ∈ rows, ∀ s ∈ rows, f r = f s → r = s) : (rows.map f).Nodup := by
  induction rows with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    apply List.nodup_cons.mpr
    constructor
    · intro mem
      obtain ⟨b, hb, eq⟩ := List.mem_map.mp mem
      have same := inj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self eq
      exact fresh (same ▸ hb)
    · apply ih tail
      intro r hr s hs
      exact inj r (List.mem_cons_of_mem _ hr) s (List.mem_cons_of_mem _ hs)

private theorem card_image {α β : Type} (rows : List α) (palette : List β) (f : α → β)
    (distinct : rows.Nodup) (land : ∀ r ∈ rows, f r ∈ palette)
    (inj : ∀ r ∈ rows, ∀ s ∈ rows, f r = f s → r = s) :
    rows.length ≤ palette.length := by
  have noRepeat := nodup_image f rows distinct inj
  have sub : rows.map f ⊆ palette := by
    intro v hv
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    exact land r hr
  simpa only [List.length_map] using noRepeat.length_le_of_subset sub

private theorem ext_fields {σ : Type} {r s : Record σ}
    (a : r.shell = s.shell) (b : r.old = s.old) (c : r.high = s.high)
    (d : r.neg = s.neg) : r = s := by
  cases r
  cases s
  simp_all

/-- For an arbitrary orientation, each palette entry accommodates at most two records. -/
theorem two {σ : Type} (rows : List (Record σ)) (palette : List Int)
    (distinct : rows.Nodup) (land : ∀ r ∈ rows, value r ∈ palette)
    (recover : Recover rows) (tag : EdgeTag rows) : rows.length ≤ 2 * palette.length := by
  let code (r : Record σ) := (value r, decide (r.old ≤ r.high))
  let cells := palette.map (fun n => (n, true)) ++ palette.map (fun n => (n, false))
  have bound : rows.length ≤ cells.length := by
    apply card_image rows cells code distinct
    · intro r hr
      cases hb : decide (r.old ≤ r.high) with
      | false =>
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨value r, land r hr, by simp only [code, hb]⟩
      | true =>
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨value r, land r hr, by simp only [code, hb]⟩
    · intro r hr s hs eq
      have v : value r = value s := congrArg Prod.fst eq
      have b : decide (r.old ≤ r.high) = decide (s.old ≤ s.high) := congrArg Prod.snd eq
      obtain ⟨n, same | swap⟩ := recover r hr s hs v
      · exact ext_fields (tag r hr s hs same.2 n) same.1 same.2 n
      · have cmp : r.old ≤ r.high ↔ s.old ≤ s.high := by
          constructor
          · intro h
            exact of_decide_eq_true (b ▸ decide_eq_true h)
          · intro h
            exact of_decide_eq_true (b.symm ▸ decide_eq_true h)
        obtain ⟨x, y⟩ := swap
        have high : r.high = s.high := by omega
        exact ext_fields (tag r hr s hs high n) (by omega) high n
  simpa only [cells, List.length_append, List.length_map, Nat.two_mul] using bound

/-- A global ordering of the positive roles removes the factor two. -/
theorem ordered {σ : Type} (rows : List (Record σ)) (palette : List Int)
    (distinct : rows.Nodup) (land : ∀ r ∈ rows, value r ∈ palette)
    (recover : Recover rows) (tag : EdgeTag rows)
    (order : ∀ r ∈ rows, r.old ≤ r.high) : rows.length ≤ palette.length := by
  apply card_image rows palette value distinct land
  intro r hr s hs eq
  obtain ⟨n, same | swap⟩ := recover r hr s hs eq
  · exact ext_fields (tag r hr s hs same.2 n) same.1 same.2 n
  · obtain ⟨x, y⟩ := swap
    have u := order r hr
    have v := order s hs
    have high : r.high = s.high := by omega
    exact ext_fields (tag r hr s hs high n) (by omega) high n

/-- Alternatively the negative site can identify a shell with disjoint old and high roles. -/
theorem separated {σ : Type} (rows : List (Record σ)) (palette : List Int)
    (distinct : rows.Nodup) (land : ∀ r ∈ rows, value r ∈ palette)
    (recover : Recover rows)
    (tag : ∀ r ∈ rows, ∀ s ∈ rows, r.neg = s.neg → r.shell = s.shell)
    (roles : ∀ r ∈ rows, ∀ s ∈ rows, r.shell = s.shell → r.old ≠ s.high) :
    rows.length ≤ palette.length := by
  apply card_image rows palette value distinct land
  intro r hr s hs eq
  obtain ⟨n, same | swap⟩ := recover r hr s hs eq
  · exact ext_fields (tag r hr s hs n) same.1 same.2 n
  · exact False.elim (roles r hr s hs (tag r hr s hs n) swap.1)

end Erdos41.MixedShellCharge
#print axioms Erdos41.MixedShellCharge.two
#print axioms Erdos41.MixedShellCharge.ordered
#print axioms Erdos41.MixedShellCharge.separated
