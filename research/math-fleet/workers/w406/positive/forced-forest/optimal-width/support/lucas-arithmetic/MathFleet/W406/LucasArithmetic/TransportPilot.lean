module
public import MathFleet.W406.LucasArithmetic.Batch000
public import MathFleet.W406.LucasArithmetic.PrimalityAPI
@[expose] public section

/- Each primality implication uses an independently kernel-checked Lucas row.
The certificate recurrence and base-256 arithmetic retain the W114 credit. -/
namespace MathFleet.W406.PrimeTransportPilot
open MathFleet.W406.PrimeCertificates MathFleet.W406.LucasScalars
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000

private theorem p2 : Nat.Prime 2 := Nat.prime_two

private theorem p3 : Nat.Prime 3 :=
  certify_of_checks 3 2 [2]
    ⟨p2, True.intro⟩
    (List.all_eq_true.mp good0 _ (List.mem_cons.mpr (Or.inl rfl)))

private theorem p5 : Nat.Prime 5 :=
  certify_of_checks 5 2 [2,2]
    ⟨p2, ⟨p2, True.intro⟩⟩
    (List.all_eq_true.mp good0 _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))

private theorem p7 : Nat.Prime 7 :=
  certify_of_checks 7 3 [2,3]
    ⟨p2, ⟨p3, True.intro⟩⟩
    (List.all_eq_true.mp good0 _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))

private theorem p11 : Nat.Prime 11 :=
  certify_of_checks 11 2 [2,5]
    ⟨p2, ⟨p5, True.intro⟩⟩
    (List.all_eq_true.mp good0 _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))

private theorem p13 : Nat.Prime 13 :=
  certify_of_checks 13 2 [2,2,3]
    ⟨p2, ⟨p2, ⟨p3, True.intro⟩⟩⟩
    (List.all_eq_true.mp good0 _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))

private theorem p17 : Nat.Prime 17 :=
  certify_of_checks 17 3 [2,2,2,2]
    ⟨p2, ⟨p2, ⟨p2, ⟨p2, True.intro⟩⟩⟩⟩
    (List.all_eq_true.mp good0 _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))

private theorem p19 : Nat.Prime 19 :=
  certify_of_checks 19 2 [2,3,3]
    ⟨p2, ⟨p3, ⟨p3, True.intro⟩⟩⟩
    (List.all_eq_true.mp good0 _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))

private theorem p23 : Nat.Prime 23 :=
  certify_of_checks 23 5 [2,11]
    ⟨p2, ⟨p11, True.intro⟩⟩
    (List.all_eq_true.mp good0 _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))

private theorem p29 : Nat.Prime 29 :=
  certify_of_checks 29 2 [2,2,7]
    ⟨p2, ⟨p2, ⟨p7, True.intro⟩⟩⟩
    (List.all_eq_true.mp good0 _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))

private theorem p31 : Nat.Prime 31 :=
  certify_of_checks 31 3 [2,3,5]
    ⟨p2, ⟨p3, ⟨p5, True.intro⟩⟩⟩
    (List.all_eq_true.mp good0 _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))

private theorem p37 : Nat.Prime 37 :=
  certify_of_checks 37 2 [2,2,3,3]
    ⟨p2, ⟨p2, ⟨p3, ⟨p3, True.intro⟩⟩⟩⟩
    (List.all_eq_true.mp good0 _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))

private theorem p41 : Nat.Prime 41 :=
  certify_of_checks 41 6 [2,2,2,5]
    ⟨p2, ⟨p2, ⟨p2, ⟨p5, True.intro⟩⟩⟩⟩
    (List.all_eq_true.mp good0 _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))

private theorem p43 : Nat.Prime 43 :=
  certify_of_checks 43 3 [2,3,7]
    ⟨p2, ⟨p3, ⟨p7, True.intro⟩⟩⟩
    (List.all_eq_true.mp good0 _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))

private theorem p47 : Nat.Prime 47 :=
  certify_of_checks 47 5 [2,23]
    ⟨p2, ⟨p23, True.intro⟩⟩
    (List.all_eq_true.mp good0 _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))

private theorem p53 : Nat.Prime 53 :=
  certify_of_checks 53 2 [2,2,13]
    ⟨p2, ⟨p2, ⟨p13, True.intro⟩⟩⟩
    (List.all_eq_true.mp good0 _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))

private theorem p59 : Nat.Prime 59 :=
  certify_of_checks 59 2 [2,29]
    ⟨p2, ⟨p29, True.intro⟩⟩
    (List.all_eq_true.mp good0 _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))

theorem checked_prime : Nat.Prime 59 := p59

#print axioms checked_prime
end MathFleet.W406.PrimeTransportPilot
