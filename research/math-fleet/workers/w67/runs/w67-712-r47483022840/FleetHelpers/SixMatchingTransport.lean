import FleetHelpers.SixMatchingLabels

namespace FleetHelpers.SixMatchingLabels

private theorem values : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide +kernel

private theorem opposite {g : Fin 6 → Fin 6} (h : valid g) {i j : Fin 6} (eq : g i=j) : g j=i := by
  rw [← eq]
  exact (h i).2

private theorem injective {g : Fin 6 → Fin 6} (h : valid g) {i j : Fin 6} (eq : g i=g j) : i=j :=
  ((h i).2.symm.trans (congrArg g eq)).trans (h j).2

private theorem different {g : Fin 6 → Fin 6} (h : valid g) {a b c : Fin 6}
    (ne : a≠b) (eq : g b=c) : g a≠c := fun bad => ne (injective h (bad.trans eq.symm))

private theorem expand (g : Fin 6 → Fin 6) : g = table (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) := by
  funext i
  rcases values i with e | e | e | e | e | e <;> subst i <;> rfl

private theorem check0 : Aligns (table 1 0 3 2 5 4) 181896 := by decide +kernel
private theorem check1 : Aligns (table 1 0 4 5 2 3) 178312 := by decide +kernel
private theorem check2 : Aligns (table 1 0 5 4 3 2) 120968 := by decide +kernel
private theorem check3 : Aligns (table 2 3 0 1 5 4) 181840 := by decide +kernel
private theorem check4 : Aligns (table 2 4 0 5 1 3) 178256 := by decide +kernel
private theorem check5 : Aligns (table 2 5 0 4 3 1) 120912 := by decide +kernel
private theorem check6 : Aligns (table 3 2 1 0 5 4) 180944 := by decide +kernel
private theorem check7 : Aligns (table 3 4 5 0 1 2) 176912 := by decide +kernel
private theorem check8 : Aligns (table 3 5 4 0 2 1) 119568 := by decide +kernel
private theorem check9 : Aligns (table 4 2 1 5 0 3) 170192 := by decide +kernel
private theorem check10 : Aligns (table 4 3 5 1 0 2) 169744 := by decide +kernel
private theorem check11 : Aligns (table 4 5 3 2 0 1) 105232 := by decide +kernel
private theorem check12 : Aligns (table 5 2 1 4 3 0) 55504 := by decide +kernel
private theorem check13 : Aligns (table 5 3 4 1 2 0) 55056 := by decide +kernel
private theorem check14 : Aligns (table 5 4 3 2 1 0) 47888 := by decide +kernel

/-- Every fixed-point-free involution on six labels admits a permutation
onto the fixed matching 01, 23 and 45. The 15 local certificates are
actual permutations and include the full pair relation. -/
theorem exists_alignment (g : Fin 6 → Fin 6) (h : valid g) : ∃ w : Nat, Aligns g w := by
  have go := expand g
  rcases values (g 0) with a | a | a | a | a | a
  · exact False.elim ((h 0).1 a)
  · have a_rev := opposite h a
    rcases values (g 2) with b | b | b | b | b | b
    · exact False.elim (different h (by decide : (2:Fin 6) ≠ 1) a_rev b)
    · exact False.elim (different h (by decide : (2:Fin 6) ≠ 0) a b)
    · exact False.elim ((h 2).1 b)
    · have b_rev := opposite h b
      have c : g 4=5 := by
        rcases values (g 4) with v | v | v | v | v | v
        · exact False.elim (different h (by decide : (4:Fin 6) ≠ 1) a_rev v)
        · exact False.elim (different h (by decide : (4:Fin 6) ≠ 0) a v)
        · exact False.elim (different h (by decide : (4:Fin 6) ≠ 3) b_rev v)
        · exact False.elim (different h (by decide : (4:Fin 6) ≠ 2) b v)
        · exact False.elim ((h 4).1 v)
        · exact v
      have c_rev := opposite h c
      rw [a,a_rev,b,b_rev,c,c_rev] at go
      exact ⟨181896, go.symm ▸ check0⟩
    · have b_rev := opposite h b
      have c : g 3=5 := by
        rcases values (g 3) with v | v | v | v | v | v
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 1) a_rev v)
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 0) a v)
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 4) b_rev v)
        · exact False.elim ((h 3).1 v)
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 2) b v)
        · exact v
      have c_rev := opposite h c
      rw [a,a_rev,b,c,b_rev,c_rev] at go
      exact ⟨178312, go.symm ▸ check1⟩
    · have b_rev := opposite h b
      have c : g 3=4 := by
        rcases values (g 3) with v | v | v | v | v | v
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 1) a_rev v)
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 0) a v)
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 5) b_rev v)
        · exact False.elim ((h 3).1 v)
        · exact v
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 2) b v)
      have c_rev := opposite h c
      rw [a,a_rev,b,c,c_rev,b_rev] at go
      exact ⟨120968, go.symm ▸ check2⟩
  · have a_rev := opposite h a
    rcases values (g 1) with b | b | b | b | b | b
    · exact False.elim (different h (by decide : (1:Fin 6) ≠ 2) a_rev b)
    · exact False.elim ((h 1).1 b)
    · exact False.elim (different h (by decide : (1:Fin 6) ≠ 0) a b)
    · have b_rev := opposite h b
      have c : g 4=5 := by
        rcases values (g 4) with v | v | v | v | v | v
        · exact False.elim (different h (by decide : (4:Fin 6) ≠ 2) a_rev v)
        · exact False.elim (different h (by decide : (4:Fin 6) ≠ 3) b_rev v)
        · exact False.elim (different h (by decide : (4:Fin 6) ≠ 0) a v)
        · exact False.elim (different h (by decide : (4:Fin 6) ≠ 1) b v)
        · exact False.elim ((h 4).1 v)
        · exact v
      have c_rev := opposite h c
      rw [a,b,a_rev,b_rev,c,c_rev] at go
      exact ⟨181840, go.symm ▸ check3⟩
    · have b_rev := opposite h b
      have c : g 3=5 := by
        rcases values (g 3) with v | v | v | v | v | v
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 2) a_rev v)
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 4) b_rev v)
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 0) a v)
        · exact False.elim ((h 3).1 v)
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 1) b v)
        · exact v
      have c_rev := opposite h c
      rw [a,b,a_rev,c,b_rev,c_rev] at go
      exact ⟨178256, go.symm ▸ check4⟩
    · have b_rev := opposite h b
      have c : g 3=4 := by
        rcases values (g 3) with v | v | v | v | v | v
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 2) a_rev v)
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 5) b_rev v)
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 0) a v)
        · exact False.elim ((h 3).1 v)
        · exact v
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 1) b v)
      have c_rev := opposite h c
      rw [a,b,a_rev,c,c_rev,b_rev] at go
      exact ⟨120912, go.symm ▸ check5⟩
  · have a_rev := opposite h a
    rcases values (g 1) with b | b | b | b | b | b
    · exact False.elim (different h (by decide : (1:Fin 6) ≠ 3) a_rev b)
    · exact False.elim ((h 1).1 b)
    · have b_rev := opposite h b
      have c : g 4=5 := by
        rcases values (g 4) with v | v | v | v | v | v
        · exact False.elim (different h (by decide : (4:Fin 6) ≠ 3) a_rev v)
        · exact False.elim (different h (by decide : (4:Fin 6) ≠ 2) b_rev v)
        · exact False.elim (different h (by decide : (4:Fin 6) ≠ 1) b v)
        · exact False.elim (different h (by decide : (4:Fin 6) ≠ 0) a v)
        · exact False.elim ((h 4).1 v)
        · exact v
      have c_rev := opposite h c
      rw [a,b,b_rev,a_rev,c,c_rev] at go
      exact ⟨180944, go.symm ▸ check6⟩
    · exact False.elim (different h (by decide : (1:Fin 6) ≠ 0) a b)
    · have b_rev := opposite h b
      have c : g 2=5 := by
        rcases values (g 2) with v | v | v | v | v | v
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 3) a_rev v)
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 4) b_rev v)
        · exact False.elim ((h 2).1 v)
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 0) a v)
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 1) b v)
        · exact v
      have c_rev := opposite h c
      rw [a,b,c,a_rev,b_rev,c_rev] at go
      exact ⟨176912, go.symm ▸ check7⟩
    · have b_rev := opposite h b
      have c : g 2=4 := by
        rcases values (g 2) with v | v | v | v | v | v
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 3) a_rev v)
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 5) b_rev v)
        · exact False.elim ((h 2).1 v)
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 0) a v)
        · exact v
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 1) b v)
      have c_rev := opposite h c
      rw [a,b,c,a_rev,c_rev,b_rev] at go
      exact ⟨119568, go.symm ▸ check8⟩
  · have a_rev := opposite h a
    rcases values (g 1) with b | b | b | b | b | b
    · exact False.elim (different h (by decide : (1:Fin 6) ≠ 4) a_rev b)
    · exact False.elim ((h 1).1 b)
    · have b_rev := opposite h b
      have c : g 3=5 := by
        rcases values (g 3) with v | v | v | v | v | v
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 4) a_rev v)
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 2) b_rev v)
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 1) b v)
        · exact False.elim ((h 3).1 v)
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 0) a v)
        · exact v
      have c_rev := opposite h c
      rw [a,b,b_rev,c,a_rev,c_rev] at go
      exact ⟨170192, go.symm ▸ check9⟩
    · have b_rev := opposite h b
      have c : g 2=5 := by
        rcases values (g 2) with v | v | v | v | v | v
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 4) a_rev v)
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 3) b_rev v)
        · exact False.elim ((h 2).1 v)
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 1) b v)
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 0) a v)
        · exact v
      have c_rev := opposite h c
      rw [a,b,c,b_rev,a_rev,c_rev] at go
      exact ⟨169744, go.symm ▸ check10⟩
    · exact False.elim (different h (by decide : (1:Fin 6) ≠ 0) a b)
    · have b_rev := opposite h b
      have c : g 2=3 := by
        rcases values (g 2) with v | v | v | v | v | v
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 4) a_rev v)
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 5) b_rev v)
        · exact False.elim ((h 2).1 v)
        · exact v
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 0) a v)
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 1) b v)
      have c_rev := opposite h c
      rw [a,b,c,c_rev,a_rev,b_rev] at go
      exact ⟨105232, go.symm ▸ check11⟩
  · have a_rev := opposite h a
    rcases values (g 1) with b | b | b | b | b | b
    · exact False.elim (different h (by decide : (1:Fin 6) ≠ 5) a_rev b)
    · exact False.elim ((h 1).1 b)
    · have b_rev := opposite h b
      have c : g 3=4 := by
        rcases values (g 3) with v | v | v | v | v | v
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 5) a_rev v)
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 2) b_rev v)
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 1) b v)
        · exact False.elim ((h 3).1 v)
        · exact v
        · exact False.elim (different h (by decide : (3:Fin 6) ≠ 0) a v)
      have c_rev := opposite h c
      rw [a,b,b_rev,c,c_rev,a_rev] at go
      exact ⟨55504, go.symm ▸ check12⟩
    · have b_rev := opposite h b
      have c : g 2=4 := by
        rcases values (g 2) with v | v | v | v | v | v
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 5) a_rev v)
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 3) b_rev v)
        · exact False.elim ((h 2).1 v)
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 1) b v)
        · exact v
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 0) a v)
      have c_rev := opposite h c
      rw [a,b,c,b_rev,c_rev,a_rev] at go
      exact ⟨55056, go.symm ▸ check13⟩
    · have b_rev := opposite h b
      have c : g 2=3 := by
        rcases values (g 2) with v | v | v | v | v | v
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 5) a_rev v)
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 4) b_rev v)
        · exact False.elim ((h 2).1 v)
        · exact v
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 1) b v)
        · exact False.elim (different h (by decide : (2:Fin 6) ≠ 0) a v)
      have c_rev := opposite h c
      rw [a,b,c,c_rev,b_rev,a_rev] at go
      exact ⟨47888, go.symm ▸ check14⟩
    · exact False.elim (different h (by decide : (1:Fin 6) ≠ 0) a b)

#print axioms exists_alignment
end FleetHelpers.SixMatchingLabels
