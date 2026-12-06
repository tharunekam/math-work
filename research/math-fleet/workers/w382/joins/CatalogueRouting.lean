import ForwardCatalogue

namespace FourTermInterval.CatalogueRouting
open ForwardCatalogue

/-- A search index carries the list to which every successful lookup belongs. -/
structure Index where
  words : List Nat
  contains : Nat → Bool
  member : ∀ w, contains w = true → w ∈ words

def Index.leaf (tree : MaskSet) (xs : List Nat) (same : tree.words = xs) : Index where
  words := xs
  contains := tree.contains
  member := by
    intro w hit
    rw [←same]
    exact tree.contains_mem w hit

def Index.fork (cut : Nat) (left right : Index) : Index where
  words := left.words ++ right.words
  contains := fun w => if w < cut then left.contains w else right.contains w
  member := by
    intro w hit
    by_cases lower : w < cut
    · exact List.mem_append_left _ (left.member w (by simpa only [if_pos lower] using hit))
    · exact List.mem_append_right _ (right.member w (by simpa only [if_neg lower] using hit))

def Included (index : Index) (xs : List Nat) : Prop := ∀ w ∈ xs, w ∈ index.words

theorem of_lookup (index : Index) (xs : List Nat) (checks : xs.all index.contains = true) :
    Included index xs := fun w h => index.member w (List.all_eq_true.mp checks w h)

theorem append {index : Index} {xs ys : List Nat} (left : Included index xs)
    (right : Included index ys) : Included index (xs ++ ys) := by
  intro w h
  rcases List.mem_append.mp h with h | h
  · exact left w h
  · exact right w h

end FourTermInterval.CatalogueRouting
