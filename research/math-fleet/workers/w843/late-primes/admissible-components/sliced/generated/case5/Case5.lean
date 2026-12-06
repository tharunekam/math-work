import Case5Part000

namespace Fleet687.Component.Case5
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem bounded2 : Bounded primes 5 225 domain2 := by
  exact bounded_residues (p := 13) (by decide +kernel) (Fin.cases bounded3 (Fin.cases bounded4 (Fin.cases bounded5 (Fin.cases bounded6 (Fin.cases bounded7 (Fin.cases bounded8 (Fin.cases bounded9 (Fin.cases bounded10 (Fin.cases bounded11 (Fin.cases bounded12 (Fin.cases bounded13 (Fin.cases bounded14 (Fin.cases bounded15 (fun impossible => Fin.elim0 impossible))))))))))))))

private theorem bounded0 : Bounded primes 5 225 domain0 := by
  apply bounded_cut (cut := 832)
  · have checked : domain0.all (fun n => decide (n ≤ 832 ∨ 832+5 < n)) = true := by
      decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checked n hn)
  · exact bounded1
  · exact bounded2

theorem upper_in_normalized_period : Bounded primes 5 225 support :=
  bounded0

private def tail : List Nat := [1,3,6,7,10,12,13,15,16,21,22,27,31,36,40,43,48,51,55,58,61,66,70,72,75,78,82,87,91,93,97,100,103,105,108,112,117,120,121,126,127,132,133,136,138,142,145,148,150,153,156,160,163,168,171,175,177,178,183,187,190,192,196,201,205,208,210,211,213,216,220,222,225]
private def omitted : List Nat := [0,0,0,2,0,4,0,4,0,2,0,8,0,11,0,2,0,11,0,14,0,2,0,19,0,4,0,2,0,28,0,11,0,2,0,4,0,32,0,2,0,24,0,2,0,2,0,5,0,4,0,2,0,23,0,4,0,2,0,4,0,2,0,2,0,4,0,17,0,2,0,2,0,8,0,2,0,4,0,4,0,2,0,18,0,4,0,2,0,17,0,4,0,2,0,4,0,4,0,2,0,5,0,8,0,2,0,4,0,5,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,2,0,4,0,2,0,2,0,2,0,4,0,2,0,8,0,4,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0,4,0,2,0,2,0,5,0,4,0,2,0,2,0,2,0,2,0,2,0,4,0,2,0]

theorem attainable : ∃ xs : List Nat, Walk 5 0 xs ∧ 225 ∈ 0 :: xs ∧ AvoidsOdd (0 :: xs) := by
  refine ⟨tail, walk_of_check (by decide +kernel), by decide +kernel, ?_⟩
  exact avoidsOdd_of_check (d := 225) (omitted := omitted) (by decide +kernel)

theorem upper {x : Nat} {xs : List Nat} (w : Walk 5 x xs) (adm : Admissible primes (x::xs)) :
    ∀ n ∈ x::xs, n-x ≤ 225 := by
  obtain ⟨r3, missing3⟩ := adm 3 (by decide +kernel)
  obtain ⟨r5, missing5⟩ := adm 5 (by decide +kernel)
  obtain ⟨r7, missing7⟩ := adm 7 (by decide +kernel)
  obtain ⟨r11, missing11⟩ := adm 11 (by decide +kernel)
  let translation : Nat := 832 + 385*(3-r3.val) + 231*(5-r5.val) + 330*(7-r7.val) + 210*(11-r11.val)
  have shift3 : (323+translation)%3 = (3-r3.val)%3 := by
    have eq : 323+translation = (3-r3.val)+3*(385 + 128*(3-r3.val) + 77*(5-r5.val) + 110*(7-r7.val) + 70*(11-r11.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift5 : (323+translation)%5 = (5-r5.val)%5 := by
    have eq : 323+translation = (5-r5.val)+5*(231 + 77*(3-r3.val) + 46*(5-r5.val) + 66*(7-r7.val) + 42*(11-r11.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift7 : (323+translation)%7 = (7-r7.val)%7 := by
    have eq : 323+translation = (7-r7.val)+7*(165 + 55*(3-r3.val) + 33*(5-r5.val) + 47*(7-r7.val) + 30*(11-r11.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift11 : (323+translation)%11 = (11-r11.val)%11 := by
    have eq : 323+translation = (11-r11.val)+11*(105 + 35*(3-r3.val) + 21*(5-r5.val) + 30*(7-r7.val) + 19*(11-r11.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  apply bounded_rotated upper_in_normalized_period w adm translation (origin := 323) (period := 1155)
  · intro n hn
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ (by decide)), rfl⟩, ?_⟩
    apply List.all_eq_true.mpr
    intro p hp
    simp [wheel] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift3 r3.isLt (missing3 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift5 r5.isLt (missing5 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift7 r7.isLt (missing7 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift11 r11.isLt (missing11 n hn))
  · have checkBarrier : support.all (fun n => decide (n+5 < 323+1155)) = true := by decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checkBarrier n hn)

#print axioms upper

#print axioms upper_in_normalized_period
#print axioms attainable

end Fleet687.Component.Case5
