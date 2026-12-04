import BoundedCount

namespace HouZengRough

def mass {α : Type*} (w : α → ℕ) (keep : α → Bool) : List α → ℕ
  | [] => 0
  | x :: xs => (if keep x then w x else 0) + mass w keep xs

def caught {α β : Type*} (hit : β → α → Bool) : List β → α → Bool
  | [], _ => false
  | p :: ps, x => hit p x || caught hit ps x

theorem mass_false {α : Type*} (w : α → ℕ) (xs : List α) :
    mass w (fun _ => false) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mass, ih]

theorem mass_or_le {α : Type*} (w : α → ℕ) (f g : α → Bool) (xs : List α) :
    mass w (fun x => f x || g x) xs ≤ mass w f xs + mass w g xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    cases hf : f x <;> cases hg : g x <;> simp [mass, hf, hg] <;> omega

theorem mass_partition {α : Type*} (w : α → ℕ) (f : α → Bool) (xs : List α) :
    mass w f xs + mass w (fun x => !(f x)) xs = mass w (fun _ => true) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hf : f x <;> simp [mass, hf] <;> omega

theorem weighted_union_bound {α β : Type*} (w : α → ℕ) (rows : List α)
    (hit : β → α → Bool) (tests : List β) :
    mass w (caught hit tests) rows ≤ (tests.map fun p => mass w (hit p) rows).sum := by
  induction tests with
  | nil => simpa [caught] using (mass_false w rows).le
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    change mass w (fun x => hit p x || caught hit ps x) rows ≤
      mass w (hit p) rows + (ps.map fun q => mass w (hit q) rows).sum
    exact (mass_or_le w (hit p) (caught hit ps) rows).trans (Nat.add_le_add_left ih _)

theorem mass_le_count {α : Type*} (w : α → ℕ) (keep : α → Bool) (cap : ℕ) (rows : List α)
    (h : ∀ x ∈ rows, w x ≤ cap) : mass w keep rows ≤ cap * (rows.filter keep).length := by
  induction rows with
  | nil => simp [mass]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hi := ih (fun y hy => h y (by simp [hy]))
    cases hf : keep x <;> simp [mass, hf, Nat.mul_succ] <;> omega

theorem sum_map_bounds {α : Type*} (ps : List α) (f g : α → ℕ)
    (h : ∀ p ∈ ps, f p ≤ g p) : (ps.map f).sum ≤ (ps.map g).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

/-- If the total uncovered mass exceeds the mass of k rows, at least k+1 rows survive. -/
theorem weighted_survivor_count {α β : Type*} (rows : List α) (tests : List β)
    (w : α → ℕ) (hit : β → α → Bool) (bound : β → ℕ) (cap k : ℕ)
    (hw : ∀ x ∈ rows, w x ≤ cap)
    (hb : ∀ p ∈ tests, mass w (hit p) rows ≤ bound p)
    (gap : (tests.map bound).sum + cap * k < mass w (fun _ => true) rows) :
    k < (rows.filter fun x => !(caught hit tests x)).length := by
  have hu := (weighted_union_bound w rows hit tests).trans
    (sum_map_bounds tests (fun p => mass w (hit p) rows) bound hb)
  have hc := mass_le_count w (fun x => !(caught hit tests x)) cap rows hw
  have hs := mass_partition w (caught hit tests) rows
  by_contra! h
  have hm := Nat.mul_le_mul_left cap h
  omega

theorem caught_false_iff {α β : Type*} (hit : β → α → Bool) (ps : List β) (x : α) :
    caught hit ps x = false ↔ ∀ p ∈ ps, hit p x = false := by
  induction ps with
  | nil => simp [caught]
  | cons p ps ih =>
    cases hp : hit p x <;> simp [caught, hp, ih]

end HouZengRough
