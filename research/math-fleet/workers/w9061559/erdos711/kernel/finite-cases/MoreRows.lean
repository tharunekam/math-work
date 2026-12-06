import Hall96

namespace WindowCertificate

/-- Restrict representatives to the first a rows. This gives monotonicity of
every uniform necessary bound as the number of divisors increases. -/
theorem hasTuple_first_rows {a b m L : Nat} (ab : a ≤ b) :
    HasTuple b m L → HasTuple a m L := by
  rintro ⟨f, inj, good⟩
  let index (i : Fin a) : Fin b := ⟨i.val, Nat.lt_of_lt_of_le i.isLt ab⟩
  refine ⟨fun i => f (index i), ?_, fun i => good (index i)⟩
  intro i j eq
  exact Fin.ext (congrArg (fun x : Fin b => x.val) (inj eq))

theorem bound_285_for_more_rows {n L : Nat} (rows : 96 ≤ n)
    (h : HasTuple n 3877657243215608104459610275731 L) : 285 ≤ L :=
  Case96.minimum_length_bound L (hasTuple_first_rows rows h)

theorem bound_285_at_100 {L : Nat}
    (h : HasTuple 100 3877657243215608104459610275731 L) : 285 ≤ L :=
  bound_285_for_more_rows (by decide) h

#print axioms hasTuple_first_rows
#print axioms bound_285_for_more_rows
#print axioms bound_285_at_100

end WindowCertificate
