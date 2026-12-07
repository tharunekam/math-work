import SingleBitCertificate
namespace W247.DirectionDesign

def checks {n : Nat} (f : Fin n → Bool) : Bool := (List.finRange n).all f

theorem checks_sound {n : Nat} {f : Fin n → Bool} (h : checks f = true) (i : Fin n) : f i = true :=
  (List.all_eq_true.mp h) i (List.mem_finRange i)

def memberB (D : Table) (p : Fin 66) (b : Fin 143) : Bool :=
  (incidence D p).testBit b.val == (row D b).contains p

def singleB (D : Table) (p q : Fin 66) : Bool :=
  decide (p = q ∨ (incidence D p &&& incidence D q) = 2 ^ (maskOwner D p q).val)

def sizesB (D : Table) (b : Fin 143) : Bool :=
  decide ((row D b).size = 6 ∧ (row D b).toList.Nodup)

theorem steiner_of_checked_rows (D : Table) (hcount : D.blocks.size = 143)
    (hs : checks (sizesB D) = true)
    (hm : ∀ p, checks (memberB D p) = true)
    (ho : ∀ p, checks (singleB D p) = true) : Steiner D := by
  apply steiner_of_single_bits D
  · exact ⟨hcount, fun b => of_decide_eq_true (checks_sound hs b)⟩
  · intro p b
    exact eq_of_beq (checks_sound (hm p) b)
  · intro p q
    exact of_decide_eq_true (checks_sound (ho p) q)

#print axioms steiner_of_checked_rows
end W247.DirectionDesign
