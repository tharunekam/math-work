import PrimeCertificateScalarSound

namespace PartitionTailCertificate

open PartitionPrimeCertificate

def Known (fs : List (Nat × Nat)) : Prop := ∀ f ∈ fs, ByDivisors f.1

theorem empty : Known [] := by simp [Known]

theorem cons {p e : Nat} {fs : List (Nat × Nat)}
    (h : ByDivisors p) (hs : Known fs) : Known ((p,e) :: fs) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hm
  · exact h
  · exact hs f hm

def checkScalar (n a : Nat) (fs : List (Nat × Nat)) : Bool :=
  1 < n && factorProduct fs == n-1 && modPow n a (n-1) == 1 &&
    fs.all fun f => modPow n a ((n-1)/f.1) != 1

theorem scalar (n a : Nat) (fs : List (Nat × Nat))
    (hs : Known fs) (ok : checkScalar n a fs = true) : ByDivisors n := by
  simp only [checkScalar, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, bne_iff_ne] at ok
  obtain ⟨⟨⟨big, prod⟩, ret⟩, proper⟩ := ok
  apply scalarLucas n a big ((modPow_correct _ _ _).symm.trans ret)
  intro q hq hd
  obtain ⟨f, hf, eq⟩ := factorMember naturalFactorRules hq fs hs (prod.symm ▸ hd)
  have h := proper f hf
  rwa [modPow_correct, eq] at h

end PartitionTailCertificate
