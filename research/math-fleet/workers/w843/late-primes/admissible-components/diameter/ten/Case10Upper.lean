import Case10Normalized

namespace Fleet687.Component.Case10
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem upper {x : Nat} {xs : List Nat} (w : Walk 10 x xs) (adm : Admissible primes (x::xs)) :
    ∀ n ∈ x::xs, n-x ≤ 4423 := by
  obtain ⟨r3, missing3⟩ := adm 3 (by decide +kernel)
  obtain ⟨r5, missing5⟩ := adm 5 (by decide +kernel)
  obtain ⟨r7, missing7⟩ := adm 7 (by decide +kernel)
  obtain ⟨r11, missing11⟩ := adm 11 (by decide +kernel)
  obtain ⟨r13, missing13⟩ := adm 13 (by decide +kernel)
  let translation : Nat := 12227 + 5005*(3-r3.val) + 6006*(5-r5.val) + 10725*(7-r7.val) + 1365*(11-r11.val) + 6930*(13-r13.val)
  have shift3 : (2788+translation)%3 = (3-r3.val)%3 := by
    have eq : 2788+translation = (3-r3.val)+3*(5005 + 1668*(3-r3.val) + 2002*(5-r5.val) + 3575*(7-r7.val) + 455*(11-r11.val) + 2310*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift5 : (2788+translation)%5 = (5-r5.val)%5 := by
    have eq : 2788+translation = (5-r5.val)+5*(3003 + 1001*(3-r3.val) + 1201*(5-r5.val) + 2145*(7-r7.val) + 273*(11-r11.val) + 1386*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift7 : (2788+translation)%7 = (7-r7.val)%7 := by
    have eq : 2788+translation = (7-r7.val)+7*(2145 + 715*(3-r3.val) + 858*(5-r5.val) + 1532*(7-r7.val) + 195*(11-r11.val) + 990*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift11 : (2788+translation)%11 = (11-r11.val)%11 := by
    have eq : 2788+translation = (11-r11.val)+11*(1365 + 455*(3-r3.val) + 546*(5-r5.val) + 975*(7-r7.val) + 124*(11-r11.val) + 630*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  have shift13 : (2788+translation)%13 = (13-r13.val)%13 := by
    have eq : 2788+translation = (13-r13.val)+13*(1155 + 385*(3-r3.val) + 462*(5-r5.val) + 825*(7-r7.val) + 105*(11-r11.val) + 533*(13-r13.val)) := by
      dsimp only [translation]
      omega
    rw [eq, Nat.add_mod] <;> simp
  apply bounded_rotated upper_in_normalized_period w adm translation (origin := 2788) (period := 15015)
  · intro n hn
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ (by decide)), rfl⟩, ?_⟩
    apply List.all_eq_true.mpr
    intro p hp
    simp [wheel] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift3 r3.isLt (missing3 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift5 r5.isLt (missing5 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift7 r7.isLt (missing7 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift11 r11.isLt (missing11 n hn))
    · exact bne_iff_ne.mpr (wheel_residue (by decide) shift13 r13.isLt (missing13 n hn))
  · have checkBarrier : support.all (fun n => decide (n+10 < 2788+15015)) = true := by decide +kernel
    exact fun n hn => of_decide_eq_true (List.all_eq_true.mp checkBarrier n hn)

#print axioms upper
end Fleet687.Component.Case10
