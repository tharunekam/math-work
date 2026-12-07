import Init

namespace W247.DirectionDesign

structure Table where
  blocks : Array (Array (Fin 66))
  masks : Array Nat
  owners : Array (Fin 143)

def row (D : Table) (b : Fin 143) : Array (Fin 66) := D.blocks[b.val]!
def incidence (D : Table) (p : Fin 66) : Nat := D.masks[p.val]!

def owner (D : Table) (p q : Fin 66) : Fin 143 :=
  let a := min p.val q.val
  let b := max p.val q.val
  D.owners[b * (b-1) / 2 + a]!

def containsPair (D : Table) (p q : Fin 66) (b : Fin 143) : Bool :=
  (row D b).contains p && (row D b).contains q

def MaskMembership (D : Table) : Prop :=
  ∀ (p : Fin 66) (b : Fin 143),
    (incidence D p).testBit b.val = (row D b).contains p

def OwnerMasks (D : Table) : Prop :=
  ∀ (p q : Fin 66), p = q ∨
    (incidence D p &&& incidence D q) = 2 ^ (owner D p q).val

def BlockSizes (D : Table) : Prop :=
  D.blocks.size = 143 ∧ ∀ b : Fin 143, (row D b).size = 6 ∧ (row D b).toList.Nodup

def Steiner (D : Table) : Prop :=
  BlockSizes D ∧ ∀ (p q : Fin 66), p ≠ q →
    ∃ b : Fin 143, containsPair D p q b = true ∧
      ∀ c : Fin 143, containsPair D p q c = true → c = b

theorem steiner_of_masks (D : Table) (hsize : BlockSizes D)
    (hm : MaskMembership D) (ho : OwnerMasks D) : Steiner D := by
  refine ⟨hsize, ?_⟩
  intro p q hne
  have hmask := (ho p q).resolve_left hne
  have common (b : Fin 143) :
      containsPair D p q b = decide ((owner D p q).val = b.val) := by
    calc
      containsPair D p q b =
          ((incidence D p).testBit b.val && (incidence D q).testBit b.val) := by
            unfold containsPair
            rw [hm p b, hm q b]
      _ = (incidence D p &&& incidence D q).testBit b.val :=
        (Nat.testBit_and _ _ _).symm
      _ = _ := by rw [hmask, Nat.testBit_two_pow]
  refine ⟨owner D p q, ?_, ?_⟩
  · rw [common]
    exact decide_eq_true rfl
  · intro c hc
    exact Fin.ext (of_decide_eq_true ((common c).symm.trans hc)).symm

#print axioms steiner_of_masks
end W247.DirectionDesign
