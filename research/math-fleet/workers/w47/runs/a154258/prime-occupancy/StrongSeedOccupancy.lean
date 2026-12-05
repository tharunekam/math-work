import ExactSeedOccupancy
import StrongSeeds

namespace A154258.Occupancy

theorem even_97_window_occupied :
    Occupied StrongSeeds.Even97.modulus StrongSeeds.Even97.residue 4 9
      (1597/1000) (1598/1000) := by
  obtain ⟨hq,ha,hcop,hclass⟩ := StrongSeeds.Even97.reduced_seed
  apply occupied_of_fixed_seed (s:=4) (t:=9) hq
    (show Nat.Coprime StrongSeeds.Even97.residual StrongSeeds.Even97.modulus from hcop) ha
    (by decide) (by decide) (Or.inl ⟨1,by decide⟩)
  · rw [show Nat.fib 4+Nat.fib 9^2=1159 by decide]
    exact hclass
  · norm_num
  · norm_num

theorem odd_99_window_occupied :
    Occupied StrongSeeds.Odd99.modulus StrongSeeds.Odd99.residue 5 8
      (1148/1000) (1149/1000) := by
  obtain ⟨hq,ha,hcop,hclass⟩ := StrongSeeds.Odd99.reduced_seed
  apply occupied_of_fixed_seed (s:=5) (t:=8) hq
    (show Nat.Coprime StrongSeeds.Odd99.residual StrongSeeds.Odd99.modulus from hcop) ha
    (by decide) (by decide) (Or.inl ⟨2,by decide⟩)
  · rw [show Nat.fib 5+Nat.fib 8^2=446 by decide]
    exact hclass
  · norm_num
  · norm_num

theorem odd_999_window_occupied :
    Occupied StrongSeeds.Odd999.modulus StrongSeeds.Odd999.residue 8 8
      (261410823/100000000) (261541659/100000000) := by
  obtain ⟨hq,ha,hcop,hclass⟩ := StrongSeeds.Odd999.reduced_seed
  apply occupied_of_fixed_seed (s:=8) (t:=8) hq
    (show Nat.Coprime StrongSeeds.Odd999.residual StrongSeeds.Odd999.modulus from hcop) ha
    (by decide) (by decide) (Or.inl ⟨10,by decide⟩)
  · rw [show Nat.fib 8+Nat.fib 8^2=462 by decide]
    exact hclass
  · norm_num
  · norm_num

end A154258.Occupancy

#print axioms A154258.Occupancy.even_97_window_occupied
#print axioms A154258.Occupancy.odd_99_window_occupied
#print axioms A154258.Occupancy.odd_999_window_occupied
