/- SPDX-License-Identifier: Apache-2.0 -/
import W97PrivateFan
import W97SubdivisionIndex

namespace W97StageEnumeration

open W19SubdivisionChain
universe u
variable {V : Type u}

def indexed : Vertex → W97SubdivisionIndex.Vertex
  | ⟨j, none⟩ => .branch j
  | ⟨j, some i⟩ => .bridge j i

def labelled : W97SubdivisionIndex.Vertex → Vertex
  | .branch j => ⟨j, none⟩
  | .bridge j i => ⟨j, some i⟩

theorem labelled_indexed (p : Vertex) : labelled (indexed p) = p := by
  obtain ⟨j, t⟩ := p
  cases t <;> rfl

theorem indexed_labelled (v : W97SubdivisionIndex.Vertex) : indexed (labelled v) = v := by
  cases v <;> rfl

private theorem stage_indexed (p : Vertex) : W97SubdivisionIndex.stage (indexed p) = p.1 := by
  obtain ⟨j, t⟩ := p
  cases t <;> rfl

private theorem row_labelled (v : W97SubdivisionIndex.Vertex) :
    (labelled v).1 = W97SubdivisionIndex.stage v := by cases v <;> rfl

/-- Code an old branch or bridge in the exact Fin domain used by full_extensions. -/
def toIndex {n : Nat} (p : StageVertex n) : Fin (W97SubdivisionIndex.start n) :=
  ⟨W97SubdivisionIndex.code (indexed (label p)),
    (W97SubdivisionIndex.before_stage_iff _ n).2 (by rw [stage_indexed]; exact p.1.isLt)⟩

/-- Decode is executable and returns the original row and optional earlier endpoint. -/
def fromIndex {n : Nat} (k : Fin (W97SubdivisionIndex.start n)) : StageVertex n :=
  inStage (labelled (W97SubdivisionIndex.decode k.val)) n (by
    rw [row_labelled]
    apply (W97SubdivisionIndex.before_stage_iff _ n).1
    rw [W97SubdivisionIndex.code_decode]
    exact k.isLt)

private theorem label_injective {n : Nat} : Function.Injective (@label n) := by
  intro p q h
  obtain ⟨i, s⟩ := p
  obtain ⟨j, t⟩ := q
  have e : i = j := Fin.ext (congrArg (fun v : Vertex => v.1) h)
  cases e
  change (⟨i.val, s⟩ : Vertex) = ⟨i.val, t⟩ at h
  cases h
  rfl

theorem fromIndex_toIndex {n : Nat} (p : StageVertex n) : fromIndex (toIndex p) = p := by
  apply label_injective
  change labelled (W97SubdivisionIndex.decode (W97SubdivisionIndex.code (indexed (label p)))) = _
  rw [W97SubdivisionIndex.decode_code, labelled_indexed]

theorem toIndex_fromIndex {n : Nat} (k : Fin (W97SubdivisionIndex.start n)) :
    toIndex (fromIndex k) = k := by
  apply Fin.ext
  change W97SubdivisionIndex.code (indexed (labelled (W97SubdivisionIndex.decode k.val))) = _
  rw [indexed_labelled, W97SubdivisionIndex.code_decode]

theorem toIndex_injective {n : Nat} : Function.Injective (@toIndex n) := by
  intro p q h
  exact (fromIndex_toIndex p).symm.trans ((congrArg fromIndex h).trans (fromIndex_toIndex q))

theorem toIndex_oldBranch {n : Nat} (i : Fin n) :
    toIndex (W97PrivateFan.oldBranch i) = W97SubdivisionIndex.oldBranch n i := rfl

theorem fromIndex_oldBranch {n : Nat} (i : Fin n) :
    fromIndex (W97SubdivisionIndex.oldBranch n i) = W97PrivateFan.oldBranch i :=
  fromIndex_toIndex (W97PrivateFan.oldBranch i)

theorem toIndex_oldBridge {n : Nat} (j : Fin n) (i : Fin j.val) :
    (toIndex (⟨j, some i⟩ : StageVertex n)).val =
      W97SubdivisionIndex.start j.val + (i.val + 1) := rfl

theorem toIndex_includeOld {n : Nat} (p : StageVertex n) :
    toIndex (includeOld p) = (toIndex p).castLE (Nat.le_of_lt (W97SubdivisionIndex.start_lt_succ n)) :=
  rfl

theorem fromIndex_cast {n : Nat} (k : Fin (W97SubdivisionIndex.start n)) :
    fromIndex (k.castLE (Nat.le_of_lt (W97SubdivisionIndex.start_lt_succ n))) =
      includeOld (fromIndex k) := by
  apply toIndex_injective
  rw [toIndex_fromIndex, toIndex_includeOld, toIndex_fromIndex]

/-- Old configuration on Fin (start n), in the order branch j followed by its bridges. -/
def enumerate {n : Nat} (f : StageVertex n → V) (k : Fin (W97SubdivisionIndex.start n)) : V :=
  f (fromIndex k)

theorem enumerate_toIndex {n : Nat} (f : StageVertex n → V) (p : StageVertex n) :
    enumerate f (toIndex p) = f p := congrArg f (fromIndex_toIndex p)

theorem enumerate_oldBranch {n : Nat} (f : StageVertex n → V) (i : Fin n) :
    enumerate f (W97SubdivisionIndex.oldBranch n i) = f (W97PrivateFan.oldBranch i) :=
  congrArg f (fromIndex_oldBranch i)

theorem enumerate_append_old {n : Nat} (f : StageVertex n → V) (row : Option (Fin n) → V)
    (k : Fin (W97SubdivisionIndex.start n)) :
    enumerate (appendRow f row) (k.castLE (Nat.le_of_lt (W97SubdivisionIndex.start_lt_succ n))) =
      enumerate f k := by
  unfold enumerate
  rw [fromIndex_cast, append_old]

/-- Apply the finite witness with the canonical old list and center selector.
Coverage and alignment are discharged by the inverse laws above. -/
theorem of_enumerated_witness
    (Adj : V → V → Prop) (symm : ∀ a b, Adj a b → Adj b a)
    (loopless : ∀ a, ¬ Adj a a)
    (triangleFree : ∀ a b c, Adj a b → Adj b c → Adj c a → False)
    (R T D : V → Prop) (inside : ∀ x, T x → R x)
    {n : Nat} (f : StageVertex n → V) (good : Good Adj (fun _ => R) f)
    (excludeOld : ∀ k, D (enumerate f k))
    (y : V) (witness : T y ∧ ¬ D y ∧ (∀ k, ¬ Adj (enumerate f k) y) ∧
      ∃ mid : Fin n → V, Function.Injective mid ∧
        ∀ i, R (mid i) ∧ ¬ D (mid i) ∧
          Adj (enumerate f (W97SubdivisionIndex.oldBranch n i)) (mid i) ∧
          Adj (mid i) y ∧ ∀ k, k ≠ W97SubdivisionIndex.oldBranch n i →
            ¬ Adj (enumerate f k) (mid i)) :
    ∃ mid : Fin n → V, Good Adj (fun _ => R) (appendRow f (W97PrivateFan.fanRow y mid)) := by
  apply W97PrivateFan.of_full_extension_witness Adj symm loopless triangleFree R T D inside f good
    (enumerate f) (W97SubdivisionIndex.oldBranch n)
    (fun p => ⟨toIndex p, enumerate_toIndex f p⟩) (enumerate_oldBranch f) _ y witness
  intro p
  rw [← enumerate_toIndex f p]
  exact excludeOld _

#print axioms fromIndex_toIndex
#print axioms toIndex_fromIndex
#print axioms enumerate_oldBranch
#print axioms enumerate_append_old
#print axioms of_enumerated_witness

end W97StageEnumeration
