import PureGridSlices
namespace A154258.PureGrid
theorem cases10 {P : Nat → Prop}
    (c0 : P 0)
    (c1 : P 1)
    (c2 : P 2)
    (c3 : P 3)
    (c4 : P 4)
    (c5 : P 5)
    (c6 : P 6)
    (c7 : P 7)
    (c8 : P 8)
    (c9 : P 9)
    (i : Fin 10) : P i.val := by
  obtain ⟨k,hk⟩ := i
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
#print axioms cases10

theorem cases30 {P : Nat → Prop}
    (c0 : P 0)
    (c1 : P 1)
    (c2 : P 2)
    (c3 : P 3)
    (c4 : P 4)
    (c5 : P 5)
    (c6 : P 6)
    (c7 : P 7)
    (c8 : P 8)
    (c9 : P 9)
    (c10 : P 10)
    (c11 : P 11)
    (c12 : P 12)
    (c13 : P 13)
    (c14 : P 14)
    (c15 : P 15)
    (c16 : P 16)
    (c17 : P 17)
    (c18 : P 18)
    (c19 : P 19)
    (c20 : P 20)
    (c21 : P 21)
    (c22 : P 22)
    (c23 : P 23)
    (c24 : P 24)
    (c25 : P 25)
    (c26 : P 26)
    (c27 : P 27)
    (c28 : P 28)
    (c29 : P 29)
    (i : Fin 30) : P i.val := by
  obtain ⟨k,hk⟩ := i
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 ∨ k=24 ∨ k=25 ∨ k=26 ∨ k=27 ∨ k=28 ∨ k=29 := by omega
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
#print axioms cases30

end A154258.PureGrid
