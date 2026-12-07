import WholeRight

namespace Erdos142Interval90.WholeRight

def weave : Nat → Nat → List Nat → List Nat → List Nat
  | 0, _, a, b => a++b
  | _+1, _, [], b => b
  | _+1, _, a, [] => a
  | n+1, flags, x::xs, y::ys =>
    if flags%2=1 then x::weave n (flags/2) xs (y::ys)
    else y::weave n (flags/2) (x::xs) ys

theorem weave_safe (n flags : Nat) {a b : List Nat} (ha : Bank a) (hb : Bank b) :
    Bank (weave n flags a b) := by
  induction n generalizing flags a b with
  | zero => exact append_banks ha hb
  | succ n ih =>
    cases a with
    | nil => simpa only [weave] using hb
    | cons x xs =>
      cases b with
      | nil => simpa only [weave] using ha
      | cons y ys =>
        rw [weave]
        split
        · apply cons_bank (ha x List.mem_cons_self)
          exact ih _ (fun t mem => ha t (List.mem_cons_of_mem _ mem)) hb
        · apply cons_bank (hb y List.mem_cons_self)
          exact ih _ ha (fun t mem => hb t (List.mem_cons_of_mem _ mem))

def BlocksBank : List (Array Nat) → Prop
  | [] => True
  | a::rest => Bank a.toList ∧ BlocksBank rest

theorem blocks_sound {chunks : List (Array Nat)} (h : BlocksBank chunks) :
    Bank (chunks.flatMap Array.toList) := by
  induction chunks with
  | nil => exact empty_bank
  | cons a xs ih => exact append_banks h.1 (ih h.2)

end Erdos142Interval90.WholeRight
