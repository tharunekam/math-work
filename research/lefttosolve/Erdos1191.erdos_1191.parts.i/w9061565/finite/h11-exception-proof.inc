
/-- On a difference arising from a pair with an exceptional endpoint this
numerical function recovers its smaller endpoint. -/
def lower (z : Nat) : Nat :=
  let code := tag z
  let e := (exceptional[code / 2]?).getD 0
  if code % 2 = 0 then e else e - z

def OK (a b : Nat) : Prop := a = b ∨ lower (max a b - min a b) = min a b
instance (a b : Nat) : Decidable (OK a b) := inferInstanceAs (Decidable (_ ∨ _))

def checkBlock (e k : Nat) : Bool :=
  (List.range 128).all fun j => decide (2049 ≤ 128*k+j ∨ OK e (mark (128*k+j)))

def row (i : Nat) : Bool := (List.range 17).all (checkBlock exceptional[i]!)

private theorem row0 : row 0 = true := by decide
private theorem row1 : row 1 = true := by decide
private theorem row2 : row 2 = true := by decide
private theorem row3 : row 3 = true := by decide
private theorem row4 : row 4 = true := by decide
private theorem row5 : row 5 = true := by decide
private theorem row6 : row 6 = true := by decide
private theorem row7 : row 7 = true := by decide
private theorem row8 : row 8 = true := by decide
private theorem row9 : row 9 = true := by decide
private theorem row10 : row 10 = true := by decide
private theorem row11 : row 11 = true := by decide
private theorem row12 : row 12 = true := by decide
private theorem row13 : row 13 = true := by decide
private theorem row14 : row 14 = true := by decide
private theorem row15 : row 15 = true := by decide
private theorem row16 : row 16 = true := by decide
private theorem row17 : row 17 = true := by decide
private theorem row18 : row 18 = true := by decide
private theorem row19 : row 19 = true := by decide
private theorem row20 : row 20 = true := by decide
private theorem row21 : row 21 = true := by decide
private theorem row22 : row 22 = true := by decide
private theorem row23 : row 23 = true := by decide
private theorem row24 : row 24 = true := by decide
private theorem row25 : row 25 = true := by decide
private theorem row26 : row 26 = true := by decide
private theorem row27 : row 27 = true := by decide
private theorem row28 : row 28 = true := by decide
private theorem row29 : row 29 = true := by decide
private theorem row30 : row 30 = true := by decide
private theorem row31 : row 31 = true := by decide
private theorem row32 : row 32 = true := by decide
private theorem row33 : row 33 = true := by decide
private theorem row34 : row 34 = true := by decide
private theorem row35 : row 35 = true := by decide
private theorem row36 : row 36 = true := by decide
private theorem row37 : row 37 = true := by decide
private theorem row38 : row 38 = true := by decide
private theorem row39 : row 39 = true := by decide
private theorem row40 : row 40 = true := by decide
private theorem row41 : row 41 = true := by decide
private theorem row42 : row 42 = true := by decide
private theorem row43 : row 43 = true := by decide
private theorem row44 : row 44 = true := by decide
private theorem row45 : row 45 = true := by decide
private theorem row46 : row 46 = true := by decide
private theorem row47 : row 47 = true := by decide
private theorem row48 : row 48 = true := by decide
private theorem row49 : row 49 = true := by decide
private theorem row50 : row 50 = true := by decide
private theorem row51 : row 51 = true := by decide
private theorem row52 : row 52 = true := by decide
private theorem row53 : row 53 = true := by decide
private theorem row54 : row 54 = true := by decide
private theorem row55 : row 55 = true := by decide
private theorem row56 : row 56 = true := by decide
private theorem row57 : row 57 = true := by decide
private theorem row58 : row 58 = true := by decide
private theorem row59 : row 59 = true := by decide
private theorem row60 : row 60 = true := by decide

private theorem checked_row (i : Nat) (hi : i < 61) : row i = true := by
  interval_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60

theorem lower_recovers (i k : Nat) (hi : i < 61) (hk : k < 2049) :
    OK exceptional[i]! (mark k) := by
  have hr := checked_row i hi
  have hq : k / 128 < 17 := by omega
  have hh := List.all_eq_true.mp hr _ (List.mem_range.mpr hq)
  have hmod : k % 128 < 128 := Nat.mod_lt _ (by decide)
  have ha := List.all_eq_true.mp hh _ (List.mem_range.mpr hmod)
  have he : 128*(k/128)+k%128 = k := by omega
  change decide (2049 ≤ 128*(k/128)+k%128 ∨ OK exceptional[i]! (mark (128*(k/128)+k%128))) = true at ha
  rw [he] at ha
  exact (of_decide_eq_true ha).resolve_left (by omega)

/-- Different positive exceptional-pair differences determine different
ordered pairs of coordinates in the embedded 2,049-mark ruler. -/
theorem exceptional_pair_unique (i j k l : Nat) (hi : i < 61) (hj : j < 61)
    (hk : k < 2049) (hl : l < 2049)
    (hik : exceptional[i]! ≠ mark k) (hjl : exceptional[j]! ≠ mark l)
    (he : max exceptional[i]! (mark k) - min exceptional[i]! (mark k) =
          max exceptional[j]! (mark l) - min exceptional[j]! (mark l)) :
    min exceptional[i]! (mark k) = min exceptional[j]! (mark l) ∧
    max exceptional[i]! (mark k) = max exceptional[j]! (mark l) := by
  have h1 := (lower_recovers i k hi hk).resolve_left hik
  have h2 := (lower_recovers j l hj hl).resolve_left hjl
  rw [he] at h1
  have hmin := h1.symm.trans h2
  have hle1 : min exceptional[i]! (mark k) ≤ max exceptional[i]! (mark k) :=
    (min_le_left _ _).trans (le_max_left _ _)
  have hle2 : min exceptional[j]! (mark l) ≤ max exceptional[j]! (mark l) :=
    (min_le_left _ _).trans (le_max_left _ _)
  exact ⟨hmin, by omega⟩

end H11ExceptionalDifferences
