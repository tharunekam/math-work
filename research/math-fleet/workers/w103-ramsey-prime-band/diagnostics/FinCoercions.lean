namespace RamseyDiagnostic

theorem inclusion {n N : Nat} (small : n ≤ N) :
    ∀ a b : Fin n,
      (⟨a.val,Nat.lt_of_lt_of_le a.isLt small⟩ : Fin N) =
      (⟨b.val,Nat.lt_of_lt_of_le b.isLt small⟩ : Fin N) → a = b :=
  fun _ _ eq => Fin.ext (congrArg (fun z : Fin N => z.val) eq)

theorem leaves {m N : Nat} {U : Type} (P : U → Prop) (large : m ≤ N)
    (e : Fin N → {u // P u}) (inj : ∀ {x y}, e x = e y → x = y) :
    let ix : Fin m → Fin N := fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt large⟩
    let leaf (i : Fin m) := (e (ix i)).val
    ∀ {i j : Fin m}, leaf i = leaf j → i = j := by
  intro ix leaf i j eq
  exact Fin.ext (congrArg (fun z : Fin N => z.val) (inj (Subtype.ext eq)))

#print axioms inclusion
#print axioms leaves
end RamseyDiagnostic
