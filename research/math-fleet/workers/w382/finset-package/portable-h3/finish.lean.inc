theorem classify23 {s : Nat → Bool} (free : Free s 45) (total : count s 0 45 = 23) : Classified s := by
  have split := count_halves s
  have even : count (part s 0) 0 23 ≤ 14 :=
    Portable23.even_cap (restricted free 0 23 (fun j h => by omega))
  have odd : count (part s 1) 0 22 ≤ 13 :=
    Portable23.odd_cap (restricted free 1 22 (fun j h => by omega))
  by_cases high : 12 ≤ count (part s 0) 0 23
  · rcases (show count (part s 0) 0 23 = 12 ∨ count (part s 0) 0 23 = 13 ∨
        count (part s 0) 0 23 = 14 by omega) with h | h | h
    · exact family_classifies free 0 12 11 (by decide) _ even12Complete (checkedPackets even12Packets) h
        (by change 11 ≤ count (part s 1) 0 22; omega)
    · exact family_classifies free 0 13 10 (by decide) _ even13Complete (checkedPackets even13Packets) h
        (by change 10 ≤ count (part s 1) 0 22; omega)
    · exact family_classifies free 0 14 9 (by decide) _ even14Complete (checkedPackets even14Packets) h
        (by change 9 ≤ count (part s 1) 0 22; omega)
  · rcases (show count (part s 1) 0 22 = 12 ∨ count (part s 1) 0 22 = 13 by omega) with h | h
    · exact family_classifies free 1 12 11 (by decide) _ odd12Complete (checkedPackets odd12Packets) h
        (by change 11 ≤ count (part s 0) 0 23; omega)
    · exact family_classifies free 1 13 10 (by decide) _ odd13Complete (checkedPackets odd13Packets) h
        (by change 10 ≤ count (part s 0) 0 23; omega)

theorem opposite23 {s : Nat → Bool} (free : Free s 90) (size : count s 0 45 = 23) : count s 45 45 ≤ 17 := by
  have half : Free s 45 := by
    intro a d pos within
    exact free a d pos (by omega)
  obtain ⟨w, known, tested⟩ := classify23 half size
  exact Portable23.continuation_of_covered tested s free known

end FourTermInterval.PortableLeft
