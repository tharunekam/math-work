import BitResolution

namespace W386Resolution.Cached
open W386Resolution

def fold (fetch : Nat → Clause) : List Nat → Clause
  | [] => top
  | i :: tail => tail.foldl (fun c j => resolve c (fetch j)) (fetch i)

theorem fold_sat {v : Nat → Prop} (fetch : Nat → Clause) (h : ∀ i, Sat v (fetch i))
    (ids : List Nat) : Sat v (fold fetch ids) := by
  cases ids with
  | nil => exact sat_top _
  | cons i tail =>
    have step (l : List Nat) (c : Clause) (hc : Sat v c) :
        Sat v (l.foldl (fun a j => resolve a (fetch j)) c) := by
      induction l generalizing c with
      | nil => exact hc
      | cons j t ih => exact ih _ (sat_resolve hc (h j))
    exact step _ _ (h i)

abbrev Cache := Nat → Option Clause

def cell (s : Input) (c : Cache) (fallback : Nat → Clause) (limit i : Nat) : Clause :=
  if i < limit then
    if i < s.count then s.base i else (c i).getD (fallback i)
  else top

theorem cell_sat {v : Nat → Prop} {s : Input} {c : Cache} {f : Nat → Clause}
    {lim : Nat} (b : ∀ i, i < s.count → Sat v (s.base i))
    (saved : ∀ i, i < lim → ∀ cl, c i = some cl → Sat v cl)
    (fallback : ∀ i, i < lim → Sat v (f i)) (i : Nat) :
    Sat v (cell s c f lim i) := by
  by_cases hl : i < lim
  · by_cases hb : i < s.count
    · simpa [cell,hl,hb] using b i hb
    · cases e : c i with
      | none => simpa [cell,hl,hb,e] using fallback i hl
      | some a => simpa [cell,hl,hb,e] using saved i hl a e
  · simpa [cell,hl] using sat_top v

def get (s : Input) (c : Cache) : Nat → Nat → Nat → Clause
  | 0 => cell s c (fun _ => top)
  | d+1 => cell s c (fun i => fold (get s c d i) (s.hints (i-s.count)))

theorem get_sat {v : Nat → Prop} {s : Input} {c : Cache}
    (base : ∀ i, i < s.count → Sat v (s.base i)) (d lim : Nat)
    (saved : ∀ i, i < lim → ∀ cl, c i = some cl → Sat v cl) (i : Nat) :
    Sat v (get s c d lim i) := by
  induction d generalizing lim i with
  | zero => exact cell_sat base saved (fun _ _ => sat_top _) i
  | succ d ih =>
    apply cell_sat base saved _ i
    intro j hj
    apply fold_sat
    exact fun t => ih j (fun k hk => saved k (Nat.lt_trans hk hj)) t

def derived (s : Input) (c : Cache) (d i : Nat) : Clause :=
  fold (get s c d i) (s.hints (i-s.count))

def valid (s : Input) (c : Cache) (d i : Nat) : Bool :=
  match c i with
  | none => true
  | some cl => decide (cl = derived s c d i)

theorem refute {s : Input} {c : Cache} {d last : Nat}
    (checked : ∀ i, i < last → valid s c d i = true)
    (ends : derived s c d last = bottom)
    (v : Nat → Prop) (base : ∀ i, i < s.count → Sat v (s.base i)) : False := by
  have saved (i : Nat) : i < last → ∀ cl, c i = some cl → Sat v cl := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro h cl e
      have eq : cl = derived s c d i := by simpa [valid,e] using checked i h
      rw [eq]
      apply fold_sat
      intro t
      exact get_sat base d i (fun j hj => ih j hj (Nat.lt_trans hj h)) t
  have z : Sat v (derived s c d last) := fold_sat _ (get_sat base d last saved) _
  exact not_sat_bottom v (ends ▸ z)
end W386Resolution.Cached
#print axioms W386Resolution.Cached.refute

