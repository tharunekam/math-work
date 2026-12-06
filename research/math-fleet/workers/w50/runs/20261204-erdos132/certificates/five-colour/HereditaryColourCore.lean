module
public import Std
public section

/-! A rooted extension may be certified by a partial row. Once the old
vertices and the prefix containing the support of an induced pattern are
fixed, its occurrence persists for every choice of the remaining colours. -/
namespace Erdos132.HereditaryColour

abbrev Row (k : Nat) := Nat → Fin k
abbrev Word (k : Nat) := List (Fin k)
abbrev Graph (n k : Nat) := Fin n → Fin n → Fin k

@[expose] def Agrees {k : Nat} (r : Row k) (w : Word k) : Prop :=
  ∀ i c, w[i]? = some c → r i = c

theorem agree_nil {k} (r : Row k) : Agrees r [] := by
  intro i c h
  simp at h

theorem agree_snoc {k} {r : Row k} {w : Word k} (h : Agrees r w) :
    Agrees r (w ++ [r w.length]) := by
  intro i c hc
  by_cases hi : i < w.length
  · exact h i c (by simpa [List.getElem?_append_left hi] using hc)
  · rw [List.getElem?_append_right (Nat.le_of_not_gt hi)] at hc
    cases e : i - w.length with
    | zero =>
      have eq : i = w.length := by omega
      subst i
      simpa using hc
    | succ j => simp [e] at hc

/-- Give each leaf a property of a completed row. An internal node obtains its
proof by selecting the child corresponding to the actual next colour. -/
theorem branch {k : Nat} {w : Word k} {goal : Row k → Prop}
    (child : ∀ c : Fin k, ∀ r, Agrees r (w ++ [c]) → goal r) :
    ∀ r, Agrees r w → goal r :=
  fun r h => child (r w.length) r (agree_snoc h)

@[expose] def old {n k : Nat} (g : Graph n k) (i j : Nat)
    (hi : i < n) (hj : j < n) : Fin k :=
  if i ≤ j then g ⟨i,hi⟩ ⟨j,hj⟩ else g ⟨j,hj⟩ ⟨i,hi⟩

@[expose] def partialEdge {n k : Nat} (g : Graph n k) (w : Word k) (i j : Fin (n+1)) :
    Option (Fin k) :=
  if hi : i.val < n then
    if hj : j.val < n then some (old g i.val j.val hi hj) else w[i.val]?
  else w[j.val]?

@[expose] def fullEdge {n k : Nat} (g : Graph n k) (r : Row k) (i j : Fin (n+1)) : Fin k :=
  if hi : i.val < n then
    if hj : j.val < n then old g i.val j.val hi hj else r i.val
  else r j.val

theorem extends_edge {n k : Nat} {g : Graph n k} {r : Row k} {w : Word k}
    (agrees : Agrees r w) (i j : Fin (n+1)) (c : Fin k)
    (known : partialEdge g w i j = some c) : fullEdge g r i j = c := by
  by_cases hi : i.val < n
  · by_cases hj : j.val < n
    · simpa [partialEdge, fullEdge,hi,hj] using known
    · exact (by simpa [fullEdge,hi,hj] using
        (agrees i.val c (by simpa [partialEdge,hi,hj] using known)))
  · exact (by simpa [fullEdge,hi] using
      (agrees j.val c (by simpa [partialEdge,hi] using known)))

/-- Both permutations are supplied as data; injectivity and all edge
constraints are checked before a witness supports a search-tree leaf. -/
@[expose] def Valid {m a n k : Nat} (small : Graph m a) (large : Graph n k)
    (sites : Fin m → Fin n) (colours : Fin a → Fin k) : Prop :=
  (∀ i j, sites i = sites j → i = j) ∧
  (∀ i j, colours i = colours j → i = j) ∧
  ∀ i j, i < j → large (sites i) (sites j) = colours (small i j)

@[expose] def PartialValid {m a n k : Nat} (small : Graph m a) (g : Graph n k)
    (w : Word k) (sites : Fin m → Fin (n+1)) (colours : Fin a → Fin k) : Prop :=
  (∀ i j, sites i = sites j → i = j) ∧
  (∀ i j, colours i = colours j → i = j) ∧
  ∀ i j, i < j → partialEdge g w (sites i) (sites j) = some (colours (small i j))

instance {m a n k : Nat} (small : Graph m a) (g : Graph n k)
    (w : Word k) (sites : Fin m → Fin (n+1)) (colours : Fin a → Fin k) :
    Decidable (PartialValid small g w sites colours) := by
  unfold PartialValid
  infer_instance

theorem persistent {m a n k : Nat} {small : Graph m a} {g : Graph n k}
    {w : Word k} {sites : Fin m → Fin (n+1)} {colours : Fin a → Fin k}
    (h : PartialValid small g w sites colours) (r : Row k) (hw : Agrees r w) :
    Valid small (fullEdge g r) sites colours :=
  ⟨h.1,h.2.1,fun i j ij => extends_edge hw _ _ _ (h.2.2 i j ij)⟩

end Erdos132.HereditaryColour
#print axioms Erdos132.HereditaryColour.branch
#print axioms Erdos132.HereditaryColour.persistent
