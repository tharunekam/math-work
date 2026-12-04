import W19PatternAutomaton

/-! A run is a nonempty block of points all from one owner. Its maximum is
the target cap precisely when no point exceeds the cap and one attains it. -/
namespace W19PatternAutomaton

def codeAt (r : Nat) (hit : Bool) := 1 + 2*r + if hit then 1 else 0
def ownerAt (lo hi r : Nat) := if r % 2 = 0 then lo else hi

private theorem code_nonzero (r : Nat) (hit : Bool) : codeAt r hit ≠ 0 := by
  cases hit <;> simp [codeAt]
private theorem code_div (r : Nat) (hit : Bool) : (codeAt r hit-1)/2 = r := by
  cases hit <;> simp [codeAt]
  omega
private theorem code_mod (r : Nat) (hit : Bool) :
    (codeAt r hit-1)%2 = if hit then 1 else 0 := by
  cases hit <;> simp [codeAt]

attribute [local simp] code_nonzero code_div code_mod

theorem point_same_run (p : Array Nat) {lo hi r h cap : Nat} (hne : lo ≠ hi)
    (hcap : p[r]? = some cap) (hh : h ≤ cap) (hit : Bool) :
    pairStep p lo hi (codeAt r hit) (ownerAt lo hi r) h =
      some (codeAt r (hit || h == cap)) := by
  have hn : ¬h > cap := Nat.not_lt.mpr hh
  by_cases he : r % 2 = 0
  · cases hit <;> by_cases ec : h = cap <;>
      simp [pairStep,ownerAt,he,hcap,hn,ec] <;> simp [codeAt,ec]
  · have h1 : r % 2 = 1 := by omega
    cases hit <;> by_cases ec : h = cap <;>
      simp [pairStep,ownerAt,hne.symm,h1,hcap,hn,ec] <;> simp [codeAt,ec]

theorem point_first_run (p : Array Nat) {lo hi h cap : Nat}
    (hcap : p[0]? = some cap) (hh : h ≤ cap) :
    pairStep p lo hi 0 lo h = some (codeAt 0 (h == cap)) := by
  simp [pairStep,codeAt,hcap,Nat.not_lt.mpr hh]

theorem point_next_run (p : Array Nat) {lo hi r h cap : Nat} (hne : lo ≠ hi)
    (hcap : p[r+1]? = some cap) (hh : h ≤ cap) :
    pairStep p lo hi (codeAt r true) (ownerAt lo hi (r+1)) h =
      some (codeAt (r+1) (h == cap)) := by
  have hn : ¬h > cap := Nat.not_lt.mpr hh
  by_cases he : r%2 = 0
  · have ho : (r+1)%2 = 1 := by omega
    by_cases ec : h = cap <;>
      simp [pairStep,ownerAt,ho,he,hne.symm,hcap,hn,ec] <;> simp [codeAt,ec]
  · have ho : (r+1)%2 = 0 := by omega
    have h1 : r%2 = 1 := by omega
    by_cases ec : h = cap <;>
      simp [pairStep,ownerAt,ho,h1,hcap,hn,ec] <;> simp [codeAt,ec]

end W19PatternAutomaton
