import Init.Omega

namespace CyclicMarkedPacking

def translated (shape shift : Nat) : List Nat :=
  let base : List Nat := match shape with
    | 0 => [0,2,5,9]
    | 1 => [0,1,12,18]
    | _ => [0,8,16,24]
  base.map (fun x => (x+shift)%32)

/-- The three predecessors and the fourth point are the four distinct members
of one of the 72 quadrangles in the cyclic linear packing. -/
def isBlock (a b c d : Nat) : Prop :=
  ∃ (shape : Fin 3) (shift : Fin 32),
    [a,b,c,d].eraseDups.length = 4 ∧
      [a,b,c,d].all (translated shape.val shift.val).contains = true

theorem six_generate (inSpan : Nat → Prop)
    (close : ∀ {a b c d}, isBlock a b c d → inSpan a → inSpan b → inSpan c → inSpan d)
    (h0 : inSpan 0) (h1 : inSpan 1) (h2 : inSpan 2) (h5 : inSpan 5) (h6 : inSpan 6) (h17 : inSpan 17) :
    inSpan 0 ∧ inSpan 1 ∧ inSpan 2 ∧ inSpan 3 ∧ inSpan 4 ∧ inSpan 5 ∧ inSpan 6 ∧ inSpan 7 ∧ inSpan 8 ∧ inSpan 9 ∧ inSpan 10 ∧ inSpan 11 ∧ inSpan 12 ∧ inSpan 13 ∧ inSpan 14 ∧ inSpan 15 ∧ inSpan 16 ∧ inSpan 17 ∧ inSpan 18 ∧ inSpan 19 ∧ inSpan 20 ∧ inSpan 21 ∧ inSpan 22 ∧ inSpan 23 ∧ inSpan 24 ∧ inSpan 25 ∧ inSpan 26 ∧ inSpan 27 ∧ inSpan 28 ∧ inSpan 29 ∧ inSpan 30 ∧ inSpan 31 := by
  have h9 : inSpan 9 := close (a := 0) (b := 2) (c := 5) ⟨0,0,by decide +kernel⟩ h0 h2 h5
  have h25 : inSpan 25 := close (a := 1) (b := 9) (c := 17) ⟨2,1,by decide +kernel⟩ h1 h9 h17
  have h23 : inSpan 23 := close (a := 5) (b := 6) (c := 17) ⟨1,5,by decide +kernel⟩ h5 h6 h17
  have h28 : inSpan 28 := close (a := 0) (b := 23) (c := 25) ⟨0,23,by decide +kernel⟩ h0 h23 h25
  have h16 : inSpan 16 := close (a := 2) (b := 17) (c := 28) ⟨1,16,by decide +kernel⟩ h2 h17 h28
  have h30 : inSpan 30 := close (a := 1) (b := 5) (c := 28) ⟨0,28,by decide +kernel⟩ h1 h5 h28
  have h27 : inSpan 27 := close (a := 2) (b := 25) (c := 30) ⟨0,25,by decide +kernel⟩ h2 h25 h30
  have h15 : inSpan 15 := close (a := 1) (b := 16) (c := 27) ⟨1,15,by decide +kernel⟩ h1 h16 h27
  have h29 : inSpan 29 := close (a := 9) (b := 15) (c := 30) ⟨1,29,by decide +kernel⟩ h9 h15 h30
  have h4 : inSpan 4 := close (a := 0) (b := 27) (c := 29) ⟨0,27,by decide +kernel⟩ h0 h27 h29
  have h31 : inSpan 31 := close (a := 2) (b := 6) (c := 29) ⟨0,29,by decide +kernel⟩ h2 h6 h29
  have h13 : inSpan 13 := close (a := 4) (b := 6) (c := 9) ⟨0,4,by decide +kernel⟩ h4 h6 h9
  have h22 : inSpan 22 := close (a := 4) (b := 5) (c := 16) ⟨1,4,by decide +kernel⟩ h4 h5 h16
  have h8 : inSpan 8 := close (a := 1) (b := 4) (c := 31) ⟨0,31,by decide +kernel⟩ h1 h4 h31
  have h11 : inSpan 11 := close (a := 0) (b := 17) (c := 31) ⟨1,31,by decide +kernel⟩ h0 h17 h31
  have h7 : inSpan 7 := close (a := 15) (b := 23) (c := 31) ⟨2,7,by decide +kernel⟩ h15 h23 h31
  have h14 : inSpan 14 := close (a := 13) (b := 25) (c := 31) ⟨1,13,by decide +kernel⟩ h13 h25 h31
  have h24 : inSpan 24 := close (a := 22) (b := 27) (c := 31) ⟨0,22,by decide +kernel⟩ h22 h27 h31
  have h10 : inSpan 10 := close (a := 16) (b := 30) (c := 31) ⟨1,30,by decide +kernel⟩ h16 h30 h31
  have h19 : inSpan 19 := close (a := 1) (b := 2) (c := 13) ⟨1,1,by decide +kernel⟩ h1 h2 h13
  have h20 : inSpan 20 := close (a := 11) (b := 13) (c := 16) ⟨0,11,by decide +kernel⟩ h11 h13 h16
  have h18 : inSpan 18 := close (a := 13) (b := 15) (c := 22) ⟨0,13,by decide +kernel⟩ h13 h15 h22
  have h21 : inSpan 21 := close (a := 5) (b := 13) (c := 29) ⟨2,5,by decide +kernel⟩ h5 h13 h29
  have h12 : inSpan 12 := close (a := 13) (b := 24) (c := 30) ⟨1,12,by decide +kernel⟩ h13 h24 h30
  have h26 : inSpan 26 := close (a := 17) (b := 19) (c := 22) ⟨0,17,by decide +kernel⟩ h17 h19 h22
  have h3 : inSpan 3 := close (a := 5) (b := 8) (c := 12) ⟨0,3,by decide +kernel⟩ h5 h8 h12
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31⟩

/-- Every rank-six section of PG(6,3) contains at most 364 axes, whereas
72 different ambient selected planes use 648 distinct ordinary axes. -/
theorem hyperplane_capacity (ordinary : Nat) (inside : 9*72 ≤ ordinary)
    (capacity : ordinary ≤ 364) : False := by omega

end CyclicMarkedPacking
