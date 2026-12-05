namespace W99.Prior460845

/-- The odd exponent is supplied by the canonical next-11 branch. -/
theorem close {m : ℕ} {P : Finset ℕ} {Y : List ℕ} (C : SevenHigh.Ctx P m)
    (hodd : Odd m) (s : SevenHigh.St P cutX Y 62) : False := by
  obtain ⟨h3,hbad,hmust,hkill,h5,h7,h11⟩ :=
    certificate (P := fun p => p ∈ P) s.1 s.2.2.2 List.prod
      (fun _ _ hm => List.dvd_prod hm)
  exact OMA.H3H2_H1_H3.excluded C.hP h3 hbad hmust hkill C.E hodd C.hm h5 h7 h11

#print axioms close
end W99.Prior460845
