import DirectionCertificate

namespace W247.DirectionDesign

def maskOwner (D : Table) (p q : Fin 66) : Fin 143 :=
  ⟨(incidence D p &&& incidence D q).log2 % 143, Nat.mod_lt _ (by decide)⟩

def SingleBits (D : Table) : Prop :=
  ∀ (p q : Fin 66), p = q ∨
    (incidence D p &&& incidence D q) = 2 ^ (maskOwner D p q).val

theorem steiner_of_single_bits (D : Table) (hs : BlockSizes D)
    (hm : MaskMembership D) (ho : SingleBits D) : Steiner D := by
  refine ⟨hs, ?_⟩
  intro p q hne
  have hmask := (ho p q).resolve_left hne
  have common (b : Fin 143) :
      containsPair D p q b = decide ((maskOwner D p q).val = b.val) := by
    calc
      containsPair D p q b =
          ((incidence D p).testBit b.val && (incidence D q).testBit b.val) := by
            unfold containsPair
            rw [hm p b, hm q b]
      _ = (incidence D p &&& incidence D q).testBit b.val :=
        (Nat.testBit_and _ _ _).symm
      _ = _ := by rw [hmask, Nat.testBit_two_pow]
  refine ⟨maskOwner D p q, ?_, ?_⟩
  · rw [common]
    exact decide_eq_true rfl
  · intro c hc
    exact Fin.ext (of_decide_eq_true ((common c).symm.trans hc)).symm

#print axioms steiner_of_single_bits
end W247.DirectionDesign
