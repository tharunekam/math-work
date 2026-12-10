import Init

/-!
UNCOMPILED / UNVERIFIED proposal for sess-20261210-0027-b95b.
This module contains only generic lemmas. It has no canonical E107 data,
concrete chunk equality, target theorem, or acceptance claim.
A separate exact-toolchain compile and kernel check are required.
-/

universe u v
namespace E107B95bChunkProposal

variable {α : Type u} {β : Type v}

def chooseFrom (keep : Nat → Bool) : Nat → List α → List α
  | _, [] => []
  | i, x :: xs =>
      if keep i then x :: chooseFrom keep (i+1) xs
      else chooseFrom keep (i+1) xs

theorem chooseFrom_map (k : Nat → Bool) (f : α → β)
    (xs : List α) (o : Nat) :
    chooseFrom k o (xs.map f) = (chooseFrom k o xs).map f := by
  induction xs generalizing o with
  | nil => rfl
  | cons x xs ih =>
      cases h : k o <;> simp [chooseFrom, h, ih]

theorem chooseFrom_append (k : Nat → Bool) (xs ys : List α) (o : Nat) :
    chooseFrom k o (xs ++ ys) =
      chooseFrom k o xs ++ chooseFrom k (o + xs.length) ys := by
  induction xs generalizing o with
  | nil => simp [chooseFrom]
  | cons x xs ih =>
      cases h : k o <;>
        simp [chooseFrom, h, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def packed (reader : Nat → β) (p n : Nat) :=
  (List.range' p n).map reader

def selected (encode : α → β) (keep : Nat → Bool) (o : Nat) (rs : List α) :=
  (chooseFrom keep o rs).map encode

def Certificate (reader : Nat → β) (encode : α → β)
    (keep : Nat → Bool) (o p n m : Nat) (rs : List α) : Prop :=
  rs.length = n ∧ packed reader p m = selected encode keep o rs

def Test (reader : Nat → β) (encode : α → β) (keep : Nat → Bool)
    (same : List β → List β → Bool) (o p n m : Nat) (rs : List α) : Bool :=
  (rs.length == n) && same (packed reader p m) (selected encode keep o rs)

theorem certify {reader : Nat → β} {encode : α → β} {keep : Nat → Bool}
    {same : List β → List β → Bool}
    (same_sound : ∀ {xs ys : List β}, same xs ys = true → xs = ys)
    {o p n m : Nat} {rs : List α}
    (h : Test reader encode keep same o p n m rs = true) :
    Certificate reader encode keep o p n m rs := by
  change (_ && _) = true at h
  obtain ⟨hn, he⟩ := Bool.and_eq_true.mp h
  exact ⟨by simpa using hn, same_sound he⟩

theorem packed_append (reader : Nat → β) (p m n : Nat) :
    packed reader p (m+n) = packed reader p m ++ packed reader (p+m) n := by
  simpa only [packed, List.map_append] using
    congrArg (List.map reader)
      (List.range'_append_1 (s := p) (m := m) (n := n)).symm

theorem selected_append (encode : α → β) (keep : Nat → Bool)
    (o : Nat) (xs ys : List α) :
    selected encode keep o (xs ++ ys) =
      selected encode keep o xs ++ selected encode keep (o + xs.length) ys := by
  simp only [selected, chooseFrom_append, List.map_append]

theorem join {reader : Nat → β} {encode : α → β} {keep : Nat → Bool}
    {o p n m n' m' : Nat} {xs ys : List α}
    (hx : Certificate reader encode keep o p n m xs)
    (hy : Certificate reader encode keep (o+n) (p+m) n' m' ys) :
    Certificate reader encode keep o p (n+n') (m+m') (xs ++ ys) := by
  refine ⟨by simp only [List.length_append, hx.1, hy.1], ?_⟩
  rw [packed_append, selected_append, hx.1, ← hx.2, ← hy.2]

def arraySelect (mask : Nat) (rows : Array α) : Array α :=
  (chooseFrom mask.testBit 0 rows.toList).toArray

theorem arraySelect_map_toList (mask : Nat) (encode : α → β) (rs : List α) :
    (arraySelect mask (rs.map encode).toArray).toList =
      selected encode mask.testBit 0 rs := by
  simp only [arraySelect, List.toList_toArray, selected, chooseFrom_map]

#print axioms chooseFrom_map
#print axioms chooseFrom_append
#print axioms certify
#print axioms packed_append
#print axioms selected_append
#print axioms join
#print axioms arraySelect_map_toList

end E107B95bChunkProposal
