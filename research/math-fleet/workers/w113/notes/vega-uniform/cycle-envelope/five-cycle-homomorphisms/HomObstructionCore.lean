import Init.Data.Fin.Lemmas

namespace VegaHomObstructions
set_option maxRecDepth 8192

def adjacent (i j : Fin 5) : Prop := (i.val+1)%5=j.val ∨ (j.val+1)%5=i.val
instance : DecidableRel adjacent := fun i j => by unfold adjacent; infer_instance

def rotate (k i : Fin 5) : Fin 5 := ⟨(i.val+5-k.val)%5,Nat.mod_lt _ (by decide)⟩
private theorem rotate_self : ∀ k : Fin 5, rotate k k=0 := by decide +kernel
private theorem rotate_edge : ∀ (k i j : Fin 5), adjacent i j → adjacent (rotate k i) (rotate k j) := by decide +kernel
private theorem five_values : ∀ k : Fin 5, k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by decide +kernel

private theorem norm0 (c1 c2 c3 c4 c5 c6 c7 : Fin 5)
    (e06 : adjacent 0 c6)
    (e07 : adjacent 0 c7)
    (e15 : adjacent c1 c5)
    (e17 : adjacent c1 c7)
    (e24 : adjacent c2 c4)
    (e26 : adjacent c2 c6)
    (e34 : adjacent c3 c4)
    (e35 : adjacent c3 c5)
    (e47 : adjacent c4 c7)
    (e56 : adjacent c5 c6)
    : False := by
  rcases five_values c6 with rfl | rfl | rfl | rfl | rfl
  · exact (by decide : ¬ adjacent 0 0) e06
  · rcases five_values c5 with rfl | rfl | rfl | rfl | rfl
    · rcases five_values c7 with rfl | rfl | rfl | rfl | rfl
      · exact (by decide : ¬ adjacent 0 0) e07
      · rcases five_values c1 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 0) e15
        · exact (by decide : ¬ adjacent 1 1) e17
        · exact (by decide : ¬ adjacent 2 0) e15
        · exact (by decide : ¬ adjacent 3 0) e15
        · exact (by decide : ¬ adjacent 4 1) e17
      · exact (by decide : ¬ adjacent 0 2) e07
      · exact (by decide : ¬ adjacent 0 3) e07
      · rcases five_values c1 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 0) e15
        · exact (by decide : ¬ adjacent 1 4) e17
        · exact (by decide : ¬ adjacent 2 0) e15
        · exact (by decide : ¬ adjacent 3 0) e15
        · exact (by decide : ¬ adjacent 4 4) e17
    · exact (by decide : ¬ adjacent 1 1) e56
    · rcases five_values c7 with rfl | rfl | rfl | rfl | rfl
      · exact (by decide : ¬ adjacent 0 0) e07
      · rcases five_values c1 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 2) e15
        · exact (by decide : ¬ adjacent 1 1) e17
        · exact (by decide : ¬ adjacent 2 2) e15
        · exact (by decide : ¬ adjacent 3 1) e17
        · exact (by decide : ¬ adjacent 4 2) e15
      · exact (by decide : ¬ adjacent 0 2) e07
      · exact (by decide : ¬ adjacent 0 3) e07
      · rcases five_values c1 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 2) e15
        · exact (by decide : ¬ adjacent 1 4) e17
        · exact (by decide : ¬ adjacent 2 2) e15
        · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
          · rcases five_values c2 with rfl | rfl | rfl | rfl | rfl
            · exact (by decide : ¬ adjacent 0 0) e24
            · exact (by decide : ¬ adjacent 1 1) e26
            · exact (by decide : ¬ adjacent 2 0) e24
            · exact (by decide : ¬ adjacent 3 0) e24
            · exact (by decide : ¬ adjacent 4 1) e26
          · exact (by decide : ¬ adjacent 1 4) e47
          · exact (by decide : ¬ adjacent 2 4) e47
          · rcases five_values c3 with rfl | rfl | rfl | rfl | rfl
            · exact (by decide : ¬ adjacent 0 3) e34
            · exact (by decide : ¬ adjacent 1 3) e34
            · exact (by decide : ¬ adjacent 2 2) e35
            · exact (by decide : ¬ adjacent 3 3) e34
            · exact (by decide : ¬ adjacent 4 2) e35
          · exact (by decide : ¬ adjacent 4 4) e47
        · exact (by decide : ¬ adjacent 4 2) e15
    · exact (by decide : ¬ adjacent 3 1) e56
    · exact (by decide : ¬ adjacent 4 1) e56
  · exact (by decide : ¬ adjacent 0 2) e06
  · exact (by decide : ¬ adjacent 0 3) e06
  · rcases five_values c5 with rfl | rfl | rfl | rfl | rfl
    · rcases five_values c7 with rfl | rfl | rfl | rfl | rfl
      · exact (by decide : ¬ adjacent 0 0) e07
      · rcases five_values c1 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 0) e15
        · exact (by decide : ¬ adjacent 1 1) e17
        · exact (by decide : ¬ adjacent 2 0) e15
        · exact (by decide : ¬ adjacent 3 0) e15
        · exact (by decide : ¬ adjacent 4 1) e17
      · exact (by decide : ¬ adjacent 0 2) e07
      · exact (by decide : ¬ adjacent 0 3) e07
      · rcases five_values c1 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 0) e15
        · exact (by decide : ¬ adjacent 1 4) e17
        · exact (by decide : ¬ adjacent 2 0) e15
        · exact (by decide : ¬ adjacent 3 0) e15
        · exact (by decide : ¬ adjacent 4 4) e17
    · exact (by decide : ¬ adjacent 1 4) e56
    · exact (by decide : ¬ adjacent 2 4) e56
    · rcases five_values c7 with rfl | rfl | rfl | rfl | rfl
      · exact (by decide : ¬ adjacent 0 0) e07
      · rcases five_values c1 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 3) e15
        · exact (by decide : ¬ adjacent 1 3) e15
        · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
          · rcases five_values c2 with rfl | rfl | rfl | rfl | rfl
            · exact (by decide : ¬ adjacent 0 0) e24
            · exact (by decide : ¬ adjacent 1 4) e26
            · exact (by decide : ¬ adjacent 2 0) e24
            · exact (by decide : ¬ adjacent 3 0) e24
            · exact (by decide : ¬ adjacent 4 4) e26
          · exact (by decide : ¬ adjacent 1 1) e47
          · rcases five_values c3 with rfl | rfl | rfl | rfl | rfl
            · exact (by decide : ¬ adjacent 0 2) e34
            · exact (by decide : ¬ adjacent 1 3) e35
            · exact (by decide : ¬ adjacent 2 2) e34
            · exact (by decide : ¬ adjacent 3 3) e35
            · exact (by decide : ¬ adjacent 4 2) e34
          · exact (by decide : ¬ adjacent 3 1) e47
          · exact (by decide : ¬ adjacent 4 1) e47
        · exact (by decide : ¬ adjacent 3 3) e15
        · exact (by decide : ¬ adjacent 4 1) e17
      · exact (by decide : ¬ adjacent 0 2) e07
      · exact (by decide : ¬ adjacent 0 3) e07
      · rcases five_values c1 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 3) e15
        · exact (by decide : ¬ adjacent 1 3) e15
        · exact (by decide : ¬ adjacent 2 4) e17
        · exact (by decide : ¬ adjacent 3 3) e15
        · exact (by decide : ¬ adjacent 4 4) e17
    · exact (by decide : ¬ adjacent 4 4) e56

theorem impossible0 (f : Fin 8 → Fin 5)
    (e06 : adjacent (f 0) (f 6))
    (e07 : adjacent (f 0) (f 7))
    (e15 : adjacent (f 1) (f 5))
    (e17 : adjacent (f 1) (f 7))
    (e24 : adjacent (f 2) (f 4))
    (e26 : adjacent (f 2) (f 6))
    (e34 : adjacent (f 3) (f 4))
    (e35 : adjacent (f 3) (f 5))
    (e47 : adjacent (f 4) (f 7))
    (e56 : adjacent (f 5) (f 6))
    : False := by
  apply norm0 (rotate (f 0) (f 1)) (rotate (f 0) (f 2)) (rotate (f 0) (f 3)) (rotate (f 0) (f 4)) (rotate (f 0) (f 5)) (rotate (f 0) (f 6)) (rotate (f 0) (f 7))
  · simpa only [rotate_self] using rotate_edge (f 0) (f 0) (f 6) e06
  · simpa only [rotate_self] using rotate_edge (f 0) (f 0) (f 7) e07
  · simpa only [rotate_self] using rotate_edge (f 0) (f 1) (f 5) e15
  · simpa only [rotate_self] using rotate_edge (f 0) (f 1) (f 7) e17
  · simpa only [rotate_self] using rotate_edge (f 0) (f 2) (f 4) e24
  · simpa only [rotate_self] using rotate_edge (f 0) (f 2) (f 6) e26
  · simpa only [rotate_self] using rotate_edge (f 0) (f 3) (f 4) e34
  · simpa only [rotate_self] using rotate_edge (f 0) (f 3) (f 5) e35
  · simpa only [rotate_self] using rotate_edge (f 0) (f 4) (f 7) e47
  · simpa only [rotate_self] using rotate_edge (f 0) (f 5) (f 6) e56

private theorem norm1 (c1 c2 c3 c4 c5 c6 c7 : Fin 5)
    (e06 : adjacent 0 c6)
    (e07 : adjacent 0 c7)
    (e14 : adjacent c1 c4)
    (e15 : adjacent c1 c5)
    (e23 : adjacent c2 c3)
    (e25 : adjacent c2 c5)
    (e27 : adjacent c2 c7)
    (e34 : adjacent c3 c4)
    (e36 : adjacent c3 c6)
    (e47 : adjacent c4 c7)
    (e56 : adjacent c5 c6)
    : False := by
  rcases five_values c6 with rfl | rfl | rfl | rfl | rfl
  · exact (by decide : ¬ adjacent 0 0) e06
  · rcases five_values c3 with rfl | rfl | rfl | rfl | rfl
    · rcases five_values c2 with rfl | rfl | rfl | rfl | rfl
      · exact (by decide : ¬ adjacent 0 0) e23
      · rcases five_values c7 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 0) e07
        · exact (by decide : ¬ adjacent 1 1) e27
        · exact (by decide : ¬ adjacent 0 2) e07
        · exact (by decide : ¬ adjacent 0 3) e07
        · exact (by decide : ¬ adjacent 1 4) e27
      · exact (by decide : ¬ adjacent 2 0) e23
      · exact (by decide : ¬ adjacent 3 0) e23
      · rcases five_values c7 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 0) e07
        · exact (by decide : ¬ adjacent 4 1) e27
        · exact (by decide : ¬ adjacent 0 2) e07
        · exact (by decide : ¬ adjacent 0 3) e07
        · exact (by decide : ¬ adjacent 4 4) e27
    · exact (by decide : ¬ adjacent 1 1) e36
    · rcases five_values c2 with rfl | rfl | rfl | rfl | rfl
      · exact (by decide : ¬ adjacent 0 2) e23
      · rcases five_values c7 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 0) e07
        · exact (by decide : ¬ adjacent 1 1) e27
        · exact (by decide : ¬ adjacent 0 2) e07
        · exact (by decide : ¬ adjacent 0 3) e07
        · exact (by decide : ¬ adjacent 1 4) e27
      · exact (by decide : ¬ adjacent 2 2) e23
      · rcases five_values c5 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 3 0) e25
        · exact (by decide : ¬ adjacent 3 1) e25
        · rcases five_values c7 with rfl | rfl | rfl | rfl | rfl
          · exact (by decide : ¬ adjacent 0 0) e07
          · exact (by decide : ¬ adjacent 3 1) e27
          · exact (by decide : ¬ adjacent 0 2) e07
          · exact (by decide : ¬ adjacent 0 3) e07
          · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
            · exact (by decide : ¬ adjacent 2 0) e34
            · exact (by decide : ¬ adjacent 1 4) e47
            · exact (by decide : ¬ adjacent 2 2) e34
            · rcases five_values c1 with rfl | rfl | rfl | rfl | rfl
              · exact (by decide : ¬ adjacent 0 3) e14
              · exact (by decide : ¬ adjacent 1 3) e14
              · exact (by decide : ¬ adjacent 2 2) e15
              · exact (by decide : ¬ adjacent 3 3) e14
              · exact (by decide : ¬ adjacent 4 2) e15
            · exact (by decide : ¬ adjacent 2 4) e34
        · exact (by decide : ¬ adjacent 3 3) e25
        · exact (by decide : ¬ adjacent 4 1) e56
      · exact (by decide : ¬ adjacent 4 2) e23
    · exact (by decide : ¬ adjacent 3 1) e36
    · exact (by decide : ¬ adjacent 4 1) e36
  · exact (by decide : ¬ adjacent 0 2) e06
  · exact (by decide : ¬ adjacent 0 3) e06
  · rcases five_values c3 with rfl | rfl | rfl | rfl | rfl
    · rcases five_values c2 with rfl | rfl | rfl | rfl | rfl
      · exact (by decide : ¬ adjacent 0 0) e23
      · rcases five_values c7 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 0) e07
        · exact (by decide : ¬ adjacent 1 1) e27
        · exact (by decide : ¬ adjacent 0 2) e07
        · exact (by decide : ¬ adjacent 0 3) e07
        · exact (by decide : ¬ adjacent 1 4) e27
      · exact (by decide : ¬ adjacent 2 0) e23
      · exact (by decide : ¬ adjacent 3 0) e23
      · rcases five_values c7 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 0) e07
        · exact (by decide : ¬ adjacent 4 1) e27
        · exact (by decide : ¬ adjacent 0 2) e07
        · exact (by decide : ¬ adjacent 0 3) e07
        · exact (by decide : ¬ adjacent 4 4) e27
    · exact (by decide : ¬ adjacent 1 4) e36
    · exact (by decide : ¬ adjacent 2 4) e36
    · rcases five_values c2 with rfl | rfl | rfl | rfl | rfl
      · exact (by decide : ¬ adjacent 0 3) e23
      · exact (by decide : ¬ adjacent 1 3) e23
      · rcases five_values c5 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 2 0) e25
        · exact (by decide : ¬ adjacent 1 4) e56
        · exact (by decide : ¬ adjacent 2 2) e25
        · rcases five_values c7 with rfl | rfl | rfl | rfl | rfl
          · exact (by decide : ¬ adjacent 0 0) e07
          · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
            · exact (by decide : ¬ adjacent 3 0) e34
            · exact (by decide : ¬ adjacent 3 1) e34
            · rcases five_values c1 with rfl | rfl | rfl | rfl | rfl
              · exact (by decide : ¬ adjacent 0 2) e14
              · exact (by decide : ¬ adjacent 1 3) e15
              · exact (by decide : ¬ adjacent 2 2) e14
              · exact (by decide : ¬ adjacent 3 3) e15
              · exact (by decide : ¬ adjacent 4 2) e14
            · exact (by decide : ¬ adjacent 3 3) e34
            · exact (by decide : ¬ adjacent 4 1) e47
          · exact (by decide : ¬ adjacent 0 2) e07
          · exact (by decide : ¬ adjacent 0 3) e07
          · exact (by decide : ¬ adjacent 2 4) e27
        · exact (by decide : ¬ adjacent 2 4) e25
      · exact (by decide : ¬ adjacent 3 3) e23
      · rcases five_values c7 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 0) e07
        · exact (by decide : ¬ adjacent 4 1) e27
        · exact (by decide : ¬ adjacent 0 2) e07
        · exact (by decide : ¬ adjacent 0 3) e07
        · exact (by decide : ¬ adjacent 4 4) e27
    · exact (by decide : ¬ adjacent 4 4) e36

theorem impossible1 (f : Fin 8 → Fin 5)
    (e06 : adjacent (f 0) (f 6))
    (e07 : adjacent (f 0) (f 7))
    (e14 : adjacent (f 1) (f 4))
    (e15 : adjacent (f 1) (f 5))
    (e23 : adjacent (f 2) (f 3))
    (e25 : adjacent (f 2) (f 5))
    (e27 : adjacent (f 2) (f 7))
    (e34 : adjacent (f 3) (f 4))
    (e36 : adjacent (f 3) (f 6))
    (e47 : adjacent (f 4) (f 7))
    (e56 : adjacent (f 5) (f 6))
    : False := by
  apply norm1 (rotate (f 0) (f 1)) (rotate (f 0) (f 2)) (rotate (f 0) (f 3)) (rotate (f 0) (f 4)) (rotate (f 0) (f 5)) (rotate (f 0) (f 6)) (rotate (f 0) (f 7))
  · simpa only [rotate_self] using rotate_edge (f 0) (f 0) (f 6) e06
  · simpa only [rotate_self] using rotate_edge (f 0) (f 0) (f 7) e07
  · simpa only [rotate_self] using rotate_edge (f 0) (f 1) (f 4) e14
  · simpa only [rotate_self] using rotate_edge (f 0) (f 1) (f 5) e15
  · simpa only [rotate_self] using rotate_edge (f 0) (f 2) (f 3) e23
  · simpa only [rotate_self] using rotate_edge (f 0) (f 2) (f 5) e25
  · simpa only [rotate_self] using rotate_edge (f 0) (f 2) (f 7) e27
  · simpa only [rotate_self] using rotate_edge (f 0) (f 3) (f 4) e34
  · simpa only [rotate_self] using rotate_edge (f 0) (f 3) (f 6) e36
  · simpa only [rotate_self] using rotate_edge (f 0) (f 4) (f 7) e47
  · simpa only [rotate_self] using rotate_edge (f 0) (f 5) (f 6) e56

private theorem norm2 (c1 c2 c3 c4 c5 c6 c7 : Fin 5)
    (e05 : adjacent 0 c5)
    (e06 : adjacent 0 c6)
    (e07 : adjacent 0 c7)
    (e14 : adjacent c1 c4)
    (e16 : adjacent c1 c6)
    (e17 : adjacent c1 c7)
    (e23 : adjacent c2 c3)
    (e25 : adjacent c2 c5)
    (e27 : adjacent c2 c7)
    (e34 : adjacent c3 c4)
    (e36 : adjacent c3 c6)
    (e45 : adjacent c4 c5)
    : False := by
  rcases five_values c5 with rfl | rfl | rfl | rfl | rfl
  · exact (by decide : ¬ adjacent 0 0) e05
  · rcases five_values c2 with rfl | rfl | rfl | rfl | rfl
    · rcases five_values c7 with rfl | rfl | rfl | rfl | rfl
      · exact (by decide : ¬ adjacent 0 0) e07
      · rcases five_values c1 with rfl | rfl | rfl | rfl | rfl
        · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
          · exact (by decide : ¬ adjacent 0 0) e14
          · exact (by decide : ¬ adjacent 1 1) e45
          · exact (by decide : ¬ adjacent 0 2) e14
          · exact (by decide : ¬ adjacent 0 3) e14
          · exact (by decide : ¬ adjacent 4 1) e45
        · exact (by decide : ¬ adjacent 1 1) e17
        · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
          · exact (by decide : ¬ adjacent 2 0) e14
          · exact (by decide : ¬ adjacent 1 1) e45
          · exact (by decide : ¬ adjacent 2 2) e14
          · exact (by decide : ¬ adjacent 3 1) e45
          · exact (by decide : ¬ adjacent 2 4) e14
        · exact (by decide : ¬ adjacent 3 1) e17
        · exact (by decide : ¬ adjacent 4 1) e17
      · exact (by decide : ¬ adjacent 0 2) e07
      · exact (by decide : ¬ adjacent 0 3) e07
      · rcases five_values c1 with rfl | rfl | rfl | rfl | rfl
        · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
          · exact (by decide : ¬ adjacent 0 0) e14
          · exact (by decide : ¬ adjacent 1 1) e45
          · exact (by decide : ¬ adjacent 0 2) e14
          · exact (by decide : ¬ adjacent 0 3) e14
          · exact (by decide : ¬ adjacent 4 1) e45
        · exact (by decide : ¬ adjacent 1 4) e17
        · exact (by decide : ¬ adjacent 2 4) e17
        · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
          · exact (by decide : ¬ adjacent 3 0) e14
          · exact (by decide : ¬ adjacent 3 1) e14
          · rcases five_values c3 with rfl | rfl | rfl | rfl | rfl
            · exact (by decide : ¬ adjacent 0 0) e23
            · rcases five_values c6 with rfl | rfl | rfl | rfl | rfl
              · exact (by decide : ¬ adjacent 0 0) e06
              · exact (by decide : ¬ adjacent 3 1) e16
              · exact (by decide : ¬ adjacent 0 2) e06
              · exact (by decide : ¬ adjacent 0 3) e06
              · exact (by decide : ¬ adjacent 1 4) e36
            · exact (by decide : ¬ adjacent 0 2) e23
            · exact (by decide : ¬ adjacent 0 3) e23
            · exact (by decide : ¬ adjacent 4 2) e34
          · exact (by decide : ¬ adjacent 3 3) e14
          · exact (by decide : ¬ adjacent 4 1) e45
        · exact (by decide : ¬ adjacent 4 4) e17
    · exact (by decide : ¬ adjacent 1 1) e25
    · rcases five_values c7 with rfl | rfl | rfl | rfl | rfl
      · exact (by decide : ¬ adjacent 0 0) e07
      · rcases five_values c1 with rfl | rfl | rfl | rfl | rfl
        · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
          · exact (by decide : ¬ adjacent 0 0) e14
          · exact (by decide : ¬ adjacent 1 1) e45
          · exact (by decide : ¬ adjacent 0 2) e14
          · exact (by decide : ¬ adjacent 0 3) e14
          · exact (by decide : ¬ adjacent 4 1) e45
        · exact (by decide : ¬ adjacent 1 1) e17
        · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
          · exact (by decide : ¬ adjacent 2 0) e14
          · exact (by decide : ¬ adjacent 1 1) e45
          · exact (by decide : ¬ adjacent 2 2) e14
          · exact (by decide : ¬ adjacent 3 1) e45
          · exact (by decide : ¬ adjacent 2 4) e14
        · exact (by decide : ¬ adjacent 3 1) e17
        · exact (by decide : ¬ adjacent 4 1) e17
      · exact (by decide : ¬ adjacent 0 2) e07
      · exact (by decide : ¬ adjacent 0 3) e07
      · exact (by decide : ¬ adjacent 2 4) e27
    · exact (by decide : ¬ adjacent 3 1) e25
    · exact (by decide : ¬ adjacent 4 1) e25
  · exact (by decide : ¬ adjacent 0 2) e05
  · exact (by decide : ¬ adjacent 0 3) e05
  · rcases five_values c2 with rfl | rfl | rfl | rfl | rfl
    · rcases five_values c7 with rfl | rfl | rfl | rfl | rfl
      · exact (by decide : ¬ adjacent 0 0) e07
      · rcases five_values c1 with rfl | rfl | rfl | rfl | rfl
        · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
          · exact (by decide : ¬ adjacent 0 0) e14
          · exact (by decide : ¬ adjacent 1 4) e45
          · exact (by decide : ¬ adjacent 0 2) e14
          · exact (by decide : ¬ adjacent 0 3) e14
          · exact (by decide : ¬ adjacent 4 4) e45
        · exact (by decide : ¬ adjacent 1 1) e17
        · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
          · exact (by decide : ¬ adjacent 2 0) e14
          · exact (by decide : ¬ adjacent 1 4) e45
          · exact (by decide : ¬ adjacent 2 2) e14
          · rcases five_values c3 with rfl | rfl | rfl | rfl | rfl
            · exact (by decide : ¬ adjacent 0 0) e23
            · exact (by decide : ¬ adjacent 1 3) e34
            · exact (by decide : ¬ adjacent 0 2) e23
            · exact (by decide : ¬ adjacent 0 3) e23
            · rcases five_values c6 with rfl | rfl | rfl | rfl | rfl
              · exact (by decide : ¬ adjacent 0 0) e06
              · exact (by decide : ¬ adjacent 4 1) e36
              · exact (by decide : ¬ adjacent 0 2) e06
              · exact (by decide : ¬ adjacent 0 3) e06
              · exact (by decide : ¬ adjacent 2 4) e16
          · exact (by decide : ¬ adjacent 2 4) e14
        · exact (by decide : ¬ adjacent 3 1) e17
        · exact (by decide : ¬ adjacent 4 1) e17
      · exact (by decide : ¬ adjacent 0 2) e07
      · exact (by decide : ¬ adjacent 0 3) e07
      · rcases five_values c1 with rfl | rfl | rfl | rfl | rfl
        · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
          · exact (by decide : ¬ adjacent 0 0) e14
          · exact (by decide : ¬ adjacent 1 4) e45
          · exact (by decide : ¬ adjacent 0 2) e14
          · exact (by decide : ¬ adjacent 0 3) e14
          · exact (by decide : ¬ adjacent 4 4) e45
        · exact (by decide : ¬ adjacent 1 4) e17
        · exact (by decide : ¬ adjacent 2 4) e17
        · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
          · exact (by decide : ¬ adjacent 3 0) e14
          · exact (by decide : ¬ adjacent 3 1) e14
          · exact (by decide : ¬ adjacent 2 4) e45
          · exact (by decide : ¬ adjacent 3 3) e14
          · exact (by decide : ¬ adjacent 4 4) e45
        · exact (by decide : ¬ adjacent 4 4) e17
    · exact (by decide : ¬ adjacent 1 4) e25
    · exact (by decide : ¬ adjacent 2 4) e25
    · rcases five_values c7 with rfl | rfl | rfl | rfl | rfl
      · exact (by decide : ¬ adjacent 0 0) e07
      · exact (by decide : ¬ adjacent 3 1) e27
      · exact (by decide : ¬ adjacent 0 2) e07
      · exact (by decide : ¬ adjacent 0 3) e07
      · rcases five_values c1 with rfl | rfl | rfl | rfl | rfl
        · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
          · exact (by decide : ¬ adjacent 0 0) e14
          · exact (by decide : ¬ adjacent 1 4) e45
          · exact (by decide : ¬ adjacent 0 2) e14
          · exact (by decide : ¬ adjacent 0 3) e14
          · exact (by decide : ¬ adjacent 4 4) e45
        · exact (by decide : ¬ adjacent 1 4) e17
        · exact (by decide : ¬ adjacent 2 4) e17
        · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
          · exact (by decide : ¬ adjacent 3 0) e14
          · exact (by decide : ¬ adjacent 3 1) e14
          · exact (by decide : ¬ adjacent 2 4) e45
          · exact (by decide : ¬ adjacent 3 3) e14
          · exact (by decide : ¬ adjacent 4 4) e45
        · exact (by decide : ¬ adjacent 4 4) e17
    · exact (by decide : ¬ adjacent 4 4) e25

theorem impossible2 (f : Fin 8 → Fin 5)
    (e05 : adjacent (f 0) (f 5))
    (e06 : adjacent (f 0) (f 6))
    (e07 : adjacent (f 0) (f 7))
    (e14 : adjacent (f 1) (f 4))
    (e16 : adjacent (f 1) (f 6))
    (e17 : adjacent (f 1) (f 7))
    (e23 : adjacent (f 2) (f 3))
    (e25 : adjacent (f 2) (f 5))
    (e27 : adjacent (f 2) (f 7))
    (e34 : adjacent (f 3) (f 4))
    (e36 : adjacent (f 3) (f 6))
    (e45 : adjacent (f 4) (f 5))
    : False := by
  apply norm2 (rotate (f 0) (f 1)) (rotate (f 0) (f 2)) (rotate (f 0) (f 3)) (rotate (f 0) (f 4)) (rotate (f 0) (f 5)) (rotate (f 0) (f 6)) (rotate (f 0) (f 7))
  · simpa only [rotate_self] using rotate_edge (f 0) (f 0) (f 5) e05
  · simpa only [rotate_self] using rotate_edge (f 0) (f 0) (f 6) e06
  · simpa only [rotate_self] using rotate_edge (f 0) (f 0) (f 7) e07
  · simpa only [rotate_self] using rotate_edge (f 0) (f 1) (f 4) e14
  · simpa only [rotate_self] using rotate_edge (f 0) (f 1) (f 6) e16
  · simpa only [rotate_self] using rotate_edge (f 0) (f 1) (f 7) e17
  · simpa only [rotate_self] using rotate_edge (f 0) (f 2) (f 3) e23
  · simpa only [rotate_self] using rotate_edge (f 0) (f 2) (f 5) e25
  · simpa only [rotate_self] using rotate_edge (f 0) (f 2) (f 7) e27
  · simpa only [rotate_self] using rotate_edge (f 0) (f 3) (f 4) e34
  · simpa only [rotate_self] using rotate_edge (f 0) (f 3) (f 6) e36
  · simpa only [rotate_self] using rotate_edge (f 0) (f 4) (f 5) e45

private theorem norm3 (c1 c2 c3 c4 c5 c6 c7 : Fin 5)
    (e03 : adjacent 0 c3)
    (e07 : adjacent 0 c7)
    (e12 : adjacent c1 c2)
    (e16 : adjacent c1 c6)
    (e25 : adjacent c2 c5)
    (e34 : adjacent c3 c4)
    (e45 : adjacent c4 c5)
    (e46 : adjacent c4 c6)
    (e57 : adjacent c5 c7)
    (e67 : adjacent c6 c7)
    : False := by
  rcases five_values c7 with rfl | rfl | rfl | rfl | rfl
  · exact (by decide : ¬ adjacent 0 0) e07
  · rcases five_values c5 with rfl | rfl | rfl | rfl | rfl
    · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
      · exact (by decide : ¬ adjacent 0 0) e45
      · rcases five_values c3 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 0) e03
        · exact (by decide : ¬ adjacent 1 1) e34
        · exact (by decide : ¬ adjacent 0 2) e03
        · exact (by decide : ¬ adjacent 0 3) e03
        · exact (by decide : ¬ adjacent 4 1) e34
      · exact (by decide : ¬ adjacent 2 0) e45
      · exact (by decide : ¬ adjacent 3 0) e45
      · rcases five_values c3 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 0) e03
        · exact (by decide : ¬ adjacent 1 4) e34
        · exact (by decide : ¬ adjacent 0 2) e03
        · exact (by decide : ¬ adjacent 0 3) e03
        · exact (by decide : ¬ adjacent 4 4) e34
    · exact (by decide : ¬ adjacent 1 1) e57
    · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
      · exact (by decide : ¬ adjacent 0 2) e45
      · rcases five_values c3 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 0) e03
        · exact (by decide : ¬ adjacent 1 1) e34
        · exact (by decide : ¬ adjacent 0 2) e03
        · exact (by decide : ¬ adjacent 0 3) e03
        · exact (by decide : ¬ adjacent 4 1) e34
      · exact (by decide : ¬ adjacent 2 2) e45
      · rcases five_values c6 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 3 0) e46
        · exact (by decide : ¬ adjacent 3 1) e46
        · rcases five_values c3 with rfl | rfl | rfl | rfl | rfl
          · exact (by decide : ¬ adjacent 0 0) e03
          · exact (by decide : ¬ adjacent 1 3) e34
          · exact (by decide : ¬ adjacent 0 2) e03
          · exact (by decide : ¬ adjacent 0 3) e03
          · rcases five_values c1 with rfl | rfl | rfl | rfl | rfl
            · exact (by decide : ¬ adjacent 0 2) e16
            · rcases five_values c2 with rfl | rfl | rfl | rfl | rfl
              · exact (by decide : ¬ adjacent 0 2) e25
              · exact (by decide : ¬ adjacent 1 1) e12
              · exact (by decide : ¬ adjacent 2 2) e25
              · exact (by decide : ¬ adjacent 1 3) e12
              · exact (by decide : ¬ adjacent 1 4) e12
            · exact (by decide : ¬ adjacent 2 2) e16
            · rcases five_values c2 with rfl | rfl | rfl | rfl | rfl
              · exact (by decide : ¬ adjacent 3 0) e12
              · exact (by decide : ¬ adjacent 3 1) e12
              · exact (by decide : ¬ adjacent 2 2) e25
              · exact (by decide : ¬ adjacent 3 3) e12
              · exact (by decide : ¬ adjacent 4 2) e25
            · exact (by decide : ¬ adjacent 4 2) e16
        · exact (by decide : ¬ adjacent 3 3) e46
        · exact (by decide : ¬ adjacent 4 1) e67
      · exact (by decide : ¬ adjacent 4 2) e45
    · exact (by decide : ¬ adjacent 3 1) e57
    · exact (by decide : ¬ adjacent 4 1) e57
  · exact (by decide : ¬ adjacent 0 2) e07
  · exact (by decide : ¬ adjacent 0 3) e07
  · rcases five_values c5 with rfl | rfl | rfl | rfl | rfl
    · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
      · exact (by decide : ¬ adjacent 0 0) e45
      · rcases five_values c3 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 0) e03
        · exact (by decide : ¬ adjacent 1 1) e34
        · exact (by decide : ¬ adjacent 0 2) e03
        · exact (by decide : ¬ adjacent 0 3) e03
        · exact (by decide : ¬ adjacent 4 1) e34
      · exact (by decide : ¬ adjacent 2 0) e45
      · exact (by decide : ¬ adjacent 3 0) e45
      · rcases five_values c3 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 0) e03
        · exact (by decide : ¬ adjacent 1 4) e34
        · exact (by decide : ¬ adjacent 0 2) e03
        · exact (by decide : ¬ adjacent 0 3) e03
        · exact (by decide : ¬ adjacent 4 4) e34
    · exact (by decide : ¬ adjacent 1 4) e57
    · exact (by decide : ¬ adjacent 2 4) e57
    · rcases five_values c4 with rfl | rfl | rfl | rfl | rfl
      · exact (by decide : ¬ adjacent 0 3) e45
      · exact (by decide : ¬ adjacent 1 3) e45
      · rcases five_values c6 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 2 0) e46
        · exact (by decide : ¬ adjacent 1 4) e67
        · exact (by decide : ¬ adjacent 2 2) e46
        · rcases five_values c3 with rfl | rfl | rfl | rfl | rfl
          · exact (by decide : ¬ adjacent 0 0) e03
          · rcases five_values c1 with rfl | rfl | rfl | rfl | rfl
            · exact (by decide : ¬ adjacent 0 3) e16
            · exact (by decide : ¬ adjacent 1 3) e16
            · rcases five_values c2 with rfl | rfl | rfl | rfl | rfl
              · exact (by decide : ¬ adjacent 2 0) e12
              · exact (by decide : ¬ adjacent 1 3) e25
              · exact (by decide : ¬ adjacent 2 2) e12
              · exact (by decide : ¬ adjacent 3 3) e25
              · exact (by decide : ¬ adjacent 2 4) e12
            · exact (by decide : ¬ adjacent 3 3) e16
            · rcases five_values c2 with rfl | rfl | rfl | rfl | rfl
              · exact (by decide : ¬ adjacent 0 3) e25
              · exact (by decide : ¬ adjacent 4 1) e12
              · exact (by decide : ¬ adjacent 4 2) e12
              · exact (by decide : ¬ adjacent 3 3) e25
              · exact (by decide : ¬ adjacent 4 4) e12
          · exact (by decide : ¬ adjacent 0 2) e03
          · exact (by decide : ¬ adjacent 0 3) e03
          · exact (by decide : ¬ adjacent 4 2) e34
        · exact (by decide : ¬ adjacent 2 4) e46
      · exact (by decide : ¬ adjacent 3 3) e45
      · rcases five_values c3 with rfl | rfl | rfl | rfl | rfl
        · exact (by decide : ¬ adjacent 0 0) e03
        · exact (by decide : ¬ adjacent 1 4) e34
        · exact (by decide : ¬ adjacent 0 2) e03
        · exact (by decide : ¬ adjacent 0 3) e03
        · exact (by decide : ¬ adjacent 4 4) e34
    · exact (by decide : ¬ adjacent 4 4) e57

theorem impossible3 (f : Fin 8 → Fin 5)
    (e03 : adjacent (f 0) (f 3))
    (e07 : adjacent (f 0) (f 7))
    (e12 : adjacent (f 1) (f 2))
    (e16 : adjacent (f 1) (f 6))
    (e25 : adjacent (f 2) (f 5))
    (e34 : adjacent (f 3) (f 4))
    (e45 : adjacent (f 4) (f 5))
    (e46 : adjacent (f 4) (f 6))
    (e57 : adjacent (f 5) (f 7))
    (e67 : adjacent (f 6) (f 7))
    : False := by
  apply norm3 (rotate (f 0) (f 1)) (rotate (f 0) (f 2)) (rotate (f 0) (f 3)) (rotate (f 0) (f 4)) (rotate (f 0) (f 5)) (rotate (f 0) (f 6)) (rotate (f 0) (f 7))
  · simpa only [rotate_self] using rotate_edge (f 0) (f 0) (f 3) e03
  · simpa only [rotate_self] using rotate_edge (f 0) (f 0) (f 7) e07
  · simpa only [rotate_self] using rotate_edge (f 0) (f 1) (f 2) e12
  · simpa only [rotate_self] using rotate_edge (f 0) (f 1) (f 6) e16
  · simpa only [rotate_self] using rotate_edge (f 0) (f 2) (f 5) e25
  · simpa only [rotate_self] using rotate_edge (f 0) (f 3) (f 4) e34
  · simpa only [rotate_self] using rotate_edge (f 0) (f 4) (f 5) e45
  · simpa only [rotate_self] using rotate_edge (f 0) (f 4) (f 6) e46
  · simpa only [rotate_self] using rotate_edge (f 0) (f 5) (f 7) e57
  · simpa only [rotate_self] using rotate_edge (f 0) (f 6) (f 7) e67

end VegaHomObstructions
#print axioms VegaHomObstructions.impossible0
#print axioms VegaHomObstructions.impossible1
#print axioms VegaHomObstructions.impossible2
#print axioms VegaHomObstructions.impossible3
