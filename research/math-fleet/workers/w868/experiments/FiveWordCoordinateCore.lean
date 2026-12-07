module
prelude
public import W868Draft.FiveWordSemantics

@[expose] public section
namespace W868.FiveWordCoordinates

universe u

open W868.FiveWord

def coeff (a : Fin 3) : Trit := if a=0 then .zero else if a=1 then .plus else .minus

def row {I : Type u} (x y : I → Fin 3) : List I → List Trit
  | [] => []
  | i::is => prepend (coeff (y i - x i)) (row x y is)

private theorem delta_opposite : ∀ (a b : Fin 3), coeff (a-b) = (coeff (b-a)).neg := by decide
private theorem delta_delta : ∀ (o a b : Fin 3),
    (coeff (a-o)).sub (coeff (b-o)) = coeff (a-b) := by decide
private theorem delta_same : ∀ a : Fin 3, coeff (a-a) = .zero := by decide
private theorem delta_separate : ∀ a b : Fin 3, a≠b → coeff (b-a) ≠ .zero := by decide

theorem prepend_from_difference (a b : Fin 3) (xs : List Trit) :
    prepend (coeff (b-a)) xs = if a=b then xs else coeff (b-a)::xs := by
  if eq : a=b then
    subst b
    rw [delta_same]
    simp [prepend]
  else
    have ne := delta_separate a b eq
    cases e : coeff (b-a) <;> simp_all [prepend]

private theorem prepend_neg (a : Trit) (xs : List Trit) :
    prepend a.neg (xs.map Trit.neg) = (prepend a xs).map Trit.neg := by
  cases a <;> rfl

theorem row_opposite {I : Type u} (x y : I → Fin 3) (is : List I) :
    row y x is = (row x y is).map Trit.neg := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change prepend (coeff (x i-y i)) _ = (prepend (coeff (y i-x i)) _).map Trit.neg
    rw [delta_opposite (x i) (y i),ih,prepend_neg]

private theorem prepend_append (a : Trit) (xs ys : List Trit) :
    prepend a (xs++ys) = prepend a xs ++ ys := by cases a <;> rfl

theorem row_append {I : Type u} (x y : I → Fin 3) (xs ys : List I) :
    row x y (xs++ys) = row x y xs ++ row x y ys := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp only [List.cons_append,row,ih,prepend_append]

theorem stabilizes (x y : Nat → Fin 3) (n : Nat) (tail : ∀ i : Nat, (n ≤ i) → (x i = y i))
    (N : Nat) (le : n≤N) : row x y (List.range N) = row x y (List.range n) := by
  have step : ∀ k : Nat, row x y (List.range (n+k)) = row x y (List.range n) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.add_succ, List.range_succ, row_append, ih]
      have inactive : coeff (y (n+k) - x (n+k)) = .zero := by
        rw [tail (n+k) (by omega),delta_same]
      simp only [row,inactive,prepend,List.append_nil]
  simpa [Nat.add_sub_of_le le] using step (N-n)

def SignedRow (x y : Nat → Fin 3) : Prop :=
  ∃ n : Nat, ∃ b : Bool, ∀ N : Nat, (n ≤ N) → row x y (List.range N) = pattern b

theorem signed_of_positive (x y : Nat → Fin 3) (n : Nat) (tail : ∀ i : Nat, (n ≤ i) → (x i = y i))
    (rep : row x y (List.range n) = pattern true) :
    SignedRow x y ∧ SignedRow y x := by
  refine ⟨⟨n,true,fun N le => (stabilizes x y n tail N le).trans rep⟩,n,false,?_⟩
  intro N le
  rw [row_opposite x y,stabilizes x y n tail N le,rep]
  rfl

def columnsFor {I : Type u} (o a b c : I → Fin 3) (is : List I) : List Column :=
  is.map fun i => ⟨coeff (a i-o i),coeff (b i-o i),coeff (c i-o i)⟩

theorem six_rows {I : Type u} (o a b c : I → Fin 3) (is : List I) :
    words (columnsFor o a b c is) =
    ⟨row o a is,row o b is,row o c is,row b a is,row c a is,row c b is⟩ := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [columnsFor,List.map_cons,words,row,push] at *
                    rw [ih]
                    simp only [delta_delta]

/-- A single finite coordinate prefix realizes all six signed differences
of a putative four-clique. The obstruction on arbitrary column lists is
supplied as a parameter so the finite certificate can be checked separately. -/
theorem no_four (noTet : ∀ (qs : List Column) (a b c ab ac bc : Bool),
    words qs ≠ signed a b c ab ac bc)
    {o a b c : Nat → Fin 3} (oa : SignedRow o a) (ob : SignedRow o b) (oc : SignedRow o c)
    (ba : SignedRow b a) (ca : SignedRow c a) (cb : SignedRow c b) : False := by
  obtain ⟨n₀,s₀,h₀⟩ := oa
  obtain ⟨n₁,s₁,h₁⟩ := ob
  obtain ⟨n₂,s₂,h₂⟩ := oc
  obtain ⟨n₃,s₃,h₃⟩ := ba
  obtain ⟨n₄,s₄,h₄⟩ := ca
  obtain ⟨n₅,s₅,h₅⟩ := cb
  let N := n₀+n₁+n₂+n₃+n₄+n₅
  apply noTet (columnsFor o a b c (List.range N)) s₀ s₁ s₂ s₃ s₄ s₅
  rw [six_rows,h₀ N (by dsimp [N];omega),h₁ N (by dsimp [N];omega),
    h₂ N (by dsimp [N];omega),h₃ N (by dsimp [N];omega),
    h₄ N (by dsimp [N];omega),h₅ N (by dsimp [N];omega)]
  rfl

end W868.FiveWordCoordinates

#print axioms W868.FiveWordCoordinates.signed_of_positive
#print axioms W868.FiveWordCoordinates.six_rows
#print axioms W868.FiveWordCoordinates.no_four
