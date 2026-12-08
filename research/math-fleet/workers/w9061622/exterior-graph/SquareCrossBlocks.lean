module

public import SquareBlockRestriction

@[expose] public section

namespace Erdos552.ExteriorGraph

set_option synthInstance.maxSize 8192
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

private def atFour {A : Type} (a b c d : A) (j : Fin 4) : A :=
  if j=0 then a else if j=1 then b else if j=2 then c else d

private theorem eta_four {A : Type} (f : Fin 4 → A) (j : Fin 4) :
    atFour (f 0) (f 1) (f 2) (f 3) j=f j := by
  have idx : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases idx j with rfl|rfl|rfl|rfl <;> rfl

/-- Possible rows have support empty, a singleton, or a pair of opposite vertices. -/
private def rowBit (r : Fin 7) (b : Fin 4) : Bool :=
  if r.val<5 then decide (r.val=b.val+1) else decide (b.val%2=r.val-5)

private theorem row_codes : ∀ a b c d : Bool,
    (∀ x y, atFour a b c d x=true → atFour a b c d y=true → x.val%2=y.val%2) →
      ∃ r : Fin 7, ∀ x, atFour a b c d x=rowBit r x := by decide

private def selected (r : Fin 7) : Fin 4 := ⟨(r.val-1)%4,Nat.mod_lt _ (by decide)⟩

/-- A permutation preserving the four-cycle adjacency, expressed without a
choice of clockwise orientation. -/
def Dihedral (f : Fin 4 → Fin 4) : Prop :=
  HostCubic.Injective f ∧ (∀ b, ∃ a, f a=b) ∧
  ∀ a b, (a.val%2 ≠ b.val%2 ↔ (f a).val%2 ≠ (f b).val%2)

private def blockTable (r : Fin 4 → Fin 7) (a b : Fin 4) : Bool := rowBit (r a) b

private def intertwinesTable (r : Fin 4 → Fin 7) : Prop := ∀ a b,
  (blockTable r a (firstAcross b)).toNat + (blockTable r a (secondAcross b)).toNat =
  (blockTable r (firstAcross a) b).toNat + (blockTable r (secondAcross a) b).toNat

private def squareFreeTable (r : Fin 4 → Fin 7) : Prop := ∀ a b c d,
  a≠b → c≠d → blockTable r a c=true → blockTable r b c=true →
  blockTable r a d=true → blockTable r b d=false

private def classified (r : Fin 4 → Fin 7) : Prop :=
  (∀ a b, blockTable r a b=false) ∨
  ((∀ a b, selected (r a)=selected (r b) → a=b) ∧
   (∀ b, ∃ a, selected (r a)=b) ∧
   (∀ a b, (a.val%2≠b.val%2 ↔ (selected (r a)).val%2≠(selected (r b)).val%2)) ∧
   (∀ a b, blockTable r a b=true ↔ selected (r a)=b))

private theorem classify_tables : ∀ r₀ r₁ r₂ r₃ : Fin 7,
    let r := atFour r₀ r₁ r₂ r₃
    intertwinesTable r → squareFreeTable r → classified r := by
  unfold intertwinesTable squareFreeTable classified
  dsimp only
  decide

/-- Between any two marked leave squares, original edges are absent or form
the graph of a dihedral permutation of their cycle labels. -/
theorem square_block_dihedral {p s q : Nat} (F : Family p s q) (i j : Fin p) :
    (∀ a b, squareBlock F i j a b=false) ∨
    ∃ f : Fin 4 → Fin 4, Dihedral f ∧ ∀ a b, squareBlock F i j a b=true ↔ f a=b := by
  classical
  let X := squareBlock F i j
  have encode (a : Fin 4) : ∃ r : Fin 7, ∀ b, X a b=rowBit r b := by
    obtain ⟨r,h⟩ := row_codes (X a 0) (X a 1) (X a 2) (X a 3) (by
      intro b c hb hc
      rw [eta_four (X a)] at hb hc
      exact square_row_parity F i j a b c hb hc)
    exact ⟨r, fun b => (eta_four (X a) b).symm.trans (h b)⟩
  let r (a : Fin 4) := Classical.choose (encode a)
  have entry (a b : Fin 4) : X a b=blockTable r a b := Classical.choose_spec (encode a) b
  have table : atFour (r 0) (r 1) (r 2) (r 3)=r := funext (eta_four r)
  have all := classify_tables (r 0) (r 1) (r 2) (r 3)
  dsimp only at all
  rw [table] at all
  have comm : intertwinesTable r := by
    intro a b
    simp only [←entry]
    exact square_intertwines F i j a b
  have free : squareFreeTable r := by
    intro a b c d ab cd e₁ e₂ e₃
    rw [←entry] at e₁ e₂ e₃ ⊢
    apply Bool.eq_false_iff.mpr
    intro e₄
    have ne : (Sum.inl (F.label i a) : Vertex p s)≠.inl (F.label i b) :=
      fun h => ab (F.injective i (Sum.inl.inj h))
    exact cd (F.injective j (Sum.inl.inj (F.squareFree _ _ _ _ ne e₁ e₂ e₃ e₄)))
  rcases all comm free with empty|⟨inj,sur,par,bits⟩
  · exact .inl (fun a b => (entry a b).trans (empty a b))
  · exact .inr ⟨_,⟨fun {_ _} => inj _ _,sur,par⟩,fun a b => (congrArg (fun x => x=true) (entry a b)).to_iff.trans (bits a b)⟩

#print axioms square_block_dihedral

end Erdos552.ExteriorGraph
