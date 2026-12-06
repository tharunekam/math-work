import SharpIntervalRaw
import AdjacentThreshold

/-! Recover the exact window widths, including a directly checked coloring at every previous width. -/
namespace Green17FirstZero.SharpInterval

theorem lower (n k : Nat) (fit : n≤139) (level : k≤13) (closed : (source n k).Unsat)
    (g : Nat → Bool) (red : FreeAt n g 2 true) (blue : FreeAt n g 16 false) :
    k≤population g n := by
  by_contra no
  have ctx : ∀c∈([[pos .top],[neg .bot],[neg (.count n k)]] : List Clause),meets g c := by
    intro c hc
    have bot : read g (address .bot)=false := rfl
    have top : read g (address .top)=true := rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl <;> simp [meets,pos,neg,read_count g fit level,bot,top,no]
  have all : ∀c∈formula n k,meets g c := by
    intro c hc
    simp only [formula,List.mem_append,or_assoc] at hc
    rcases hc with hr|hb|ht|he
    · exact geometricAt_meets fit (by simpa using red) hr
    · exact geometricAt_meets fit (by simpa using blue) hb
    · obtain ⟨i,im,h⟩:=List.mem_flatMap.mp ht
      obtain ⟨k,km,mem⟩:=List.mem_flatMap.mp h
      have ib:=List.mem_range.mp im
      have kb:=List.mem_range.mp km
      exact transition_meets g (by omega) (by omega) (by omega) (by omega) mem
    · exact ctx c he
  have valid : (source n k).eval (read g)=true := by
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro c hc
    change c∈(((formula n k).map encode).filter keep).toArray at hc
    have h : c∈((formula n k).map encode).filter keep := by simpa using hc
    obtain ⟨row,mem,rfl⟩:=List.mem_map.mp (List.mem_filter.mp h).1
    simpa [Std.Sat.CNF.Clause.eval,encode,meets,List.any_map,Function.comp_def] using all row mem
  exact Bool.noConfusion ((closed _).symm.trans valid)

def Forces (k n : Nat) := ∀g : Nat → Bool, FreeAt n g 2 true → FreeAt n g 16 false → k≤population g n

theorem exact_threshold (n k : Nat) (fit : n≤139) (level : k≤13) (closed : (source n k).Unsat)
    (thin : Nat → Bool) (red : FreeAt (n-1) thin 2 true) (blue : FreeAt (n-1) thin 16 false)
    (sparse : population thin (n-1)<k) (w : Nat) : Forces k w ↔ n≤w := by
  constructor
  · intro all
    by_contra smaller
    have room : w≤n-1 := by omega
    have lo:=all thin (restrict_free room red) (restrict_free room blue)
    have hi:=monotone_population thin room
    omega
  · intro larger g noRed noBlue
    exact Nat.le_trans (lower n k fit level closed g (restrict_free larger noRed) (restrict_free larger noBlue))
      (monotone_population g larger)

def thin84 (i : Nat) : Bool := ([15,32,37,51,66] : List Nat).contains i
set_option maxHeartbeats 0 in
theorem achieved84 : FreeAt 83 thin84 2 true ∧ FreeAt 83 thin84 16 false ∧ population thin84 83=5 :=
  ⟨scan_free (by decide) (by decide +kernel),scan_free (by decide) (by decide +kernel),by decide⟩
theorem threshold84 (closed : (source 84 6).Unsat) (w : Nat) : Forces 6 w ↔ 84≤w :=
  exact_threshold 84 6 (by decide) (by decide) closed thin84 achieved84.1 achieved84.2.1 (by change population thin84 83<6;rw [achieved84.2.2] <;> decide) w

def thin93 (i : Nat) : Bool := ([16,24,33,47,58,75] : List Nat).contains i
set_option maxHeartbeats 0 in
theorem achieved93 : FreeAt 92 thin93 2 true ∧ FreeAt 92 thin93 16 false ∧ population thin93 92=6 :=
  ⟨scan_free (by decide) (by decide +kernel),scan_free (by decide) (by decide +kernel),by decide⟩
theorem threshold93 (closed : (source 93 7).Unsat) (w : Nat) : Forces 7 w ↔ 93≤w :=
  exact_threshold 93 7 (by decide) (by decide) closed thin93 achieved93.1 achieved93.2.1 (by change population thin93 92<7;rw [achieved93.2.2] <;> decide) w

def thin115 (i : Nat) : Bool := ([14,31,36,53,60,77,82,99] : List Nat).contains i
set_option maxHeartbeats 0 in
theorem achieved115 : FreeAt 114 thin115 2 true ∧ FreeAt 114 thin115 16 false ∧ population thin115 114=8 :=
  ⟨scan_free (by decide) (by decide +kernel),scan_free (by decide) (by decide +kernel),by decide⟩
theorem threshold115 (closed : (source 115 9).Unsat) (w : Nat) : Forces 9 w ↔ 115≤w :=
  exact_threshold 115 9 (by decide) (by decide) closed thin115 achieved115.1 achieved115.2.1 (by change population thin115 114<9;rw [achieved115.2.2] <;> decide) w

def thin124 (i : Nat) : Bool := ([16,33,38,55,56,67,84,89,106] : List Nat).contains i
set_option maxHeartbeats 0 in
theorem achieved124 : FreeAt 123 thin124 2 true ∧ FreeAt 123 thin124 16 false ∧ population thin124 123=9 :=
  ⟨scan_free (by decide) (by decide +kernel),scan_free (by decide) (by decide +kernel),by decide⟩
theorem threshold124 (closed : (source 124 10).Unsat) (w : Nat) : Forces 10 w ↔ 124≤w :=
  exact_threshold 124 10 (by decide) (by decide) closed thin124 achieved124.1 achieved124.2.1 (by change population thin124 123<10;rw [achieved124.2.2] <;> decide) w

#print axioms threshold84
#print axioms threshold93
#print axioms threshold115
#print axioms threshold124
end Green17FirstZero.SharpInterval
