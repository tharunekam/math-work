module
public import Init
public section
namespace Erdos132.Coverage.CanonicalRestriction

abbrev Colour := Fin 4

/-- Record colours in their order of first appearance. -/
@[expose] def alphabet (seen : List Colour) : List Colour → List Colour
  | [] => seen
  | x :: xs => alphabet (if x ∈ seen then seen else seen ++ [x]) xs

private theorem mem_image (q : Colour → Colour) (inj : ∀ a b, q a = q b → a = b)
    (x : Colour) (xs : List Colour) : q x ∈ xs.map q ↔ x ∈ xs := by
  constructor
  · intro h
    obtain ⟨y, member, same⟩ := List.mem_map.mp h
    simpa [inj y x same] using member
  · intro h
    exact List.mem_map.mpr ⟨x, h, rfl⟩

theorem alphabet_map (q : Colour → Colour) (inj : ∀ a b, q a = q b → a = b)
    (seen xs : List Colour) : alphabet (seen.map q) (xs.map q) = (alphabet seen xs).map q := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    by_cases mem : x ∈ seen
    · simpa only [List.map_cons, alphabet, (mem_image q inj x seen).2 mem, mem, if_true]
        using ih seen
    · have hn : q x ∉ seen.map q := fun h => mem ((mem_image q inj x seen).1 h)
      simpa only [List.map_cons, alphabet, hn, mem, if_false, List.map_append,
        List.map_nil] using ih (seen ++ [x])

private theorem idx_image (q : Colour → Colour) (inj : ∀ a b, q a = q b → a = b)
    (x : Colour) (xs : List Colour) : (xs.map q).idxOf (q x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases eq : x = y
    · subst y
      simp
    · have ne : q x ≠ q y := fun h => eq (inj _ _ h)
      simp [List.idxOf_cons, cond_eq_ite, beq_iff_eq, Ne.symm eq, Ne.symm ne, ih]

@[expose] def pack : List Nat → Nat
  | [] => 0
  | x :: xs => x + 4 * pack xs

@[expose] def key (base row : List Colour) : Nat × Nat :=
  let colours := alphabet [] base
  (pack (base.map colours.idxOf), pack (row.map colours.idxOf))

/-- Both coordinates of the test survive an arbitrary injective change of colour names. -/
theorem key_map (q : Colour → Colour) (inj : ∀ a b, q a = q b → a = b)
    (base row : List Colour) : key (base.map q) (row.map q) = key base row := by
  have names := alphabet_map q inj [] base
  change alphabet [] (base.map q) = (alphabet [] base).map q at names
  simp only [key, names, List.map_map]
  have ren : (fun c => ((alphabet [] base).map q).idxOf (q c)) = (alphabet [] base).idxOf :=
    funext fun c => idx_image q inj c (alphabet [] base)
  simp only [Function.comp_def, ren]

/-- Enumerate distinct site orders, pruning repetitions as soon as they appear. -/
@[expose] def orders (test : List (Fin 6) → Bool) : Nat → List (Fin 6) → Bool
  | 0, seen => test seen.reverse
  | n+1, seen => (List.finRange 6).all fun x =>
      if x ∈ seen then true else orders test n (x :: seen)

private theorem orders_suffix (test : List (Fin 6) → Bool) (xs seen : List (Fin 6))
    (uniq : xs.Nodup) (fresh : ∀ x ∈ xs, x ∉ seen)
    (h : orders test xs.length seen = true) : test (seen.reverse ++ xs) = true := by
  induction xs generalizing seen with
  | nil => simpa [orders] using h
  | cons x xs ih =>
    have hpart := List.nodup_cons.mp uniq
    have newSite := fresh x (by simp)
    have step := List.all_eq_true.mp h x (List.mem_finRange x)
    have checked : orders test xs.length (x :: seen) = true := by simpa [newSite] using step
    have distinct : ∀ y ∈ xs, y ∉ x :: seen := by
      intro y hy membership
      rcases List.mem_cons.mp membership with eq | prev
      · exact hpart.1 (eq ▸ hy)
      · exact fresh y (List.mem_cons_of_mem x hy) prev
    simpa [List.reverse_cons, List.append_assoc] using ih (x :: seen) hpart.2 distinct checked

theorem orders_sound (test : List (Fin 6) → Bool) (h : orders test 6 [] = true)
    (xs : List (Fin 6)) (len : xs.length = 6) (uniq : xs.Nodup) : test xs = true := by
  have checked : orders test xs.length [] = true := by simpa only [len] using h
  simpa using orders_suffix test xs [] uniq (by simp) checked

end Erdos132.Coverage.CanonicalRestriction
#print axioms Erdos132.Coverage.CanonicalRestriction.key_map
#print axioms Erdos132.Coverage.CanonicalRestriction.orders_sound
