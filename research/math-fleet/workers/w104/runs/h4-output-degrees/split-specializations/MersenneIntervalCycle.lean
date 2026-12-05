module
public import Init
public import Init.Omega

@[expose] public section

namespace A401119.MersenneIntervalCycle

/-- The length of the backwards arc from a to b, using representatives in [0,m). -/
def backwardDistance (m a b : Nat) : Nat := if b ≤ a then a-b else m-(b-a)

/-- Mark the points 0,L,2L,...,kL on a circle of length kL+b with 0<b≤L.
The directed graph that allows backwards steps of lengths 1 through L
induces exactly one directed cycle on the marked points. -/
theorem backward_edge {L k b i j : Nat} (hL : 0<L) (hk : 0<k) (hb : 0<b)
    (hbL : b≤L) (hi : i≤k) (hj : j≤k) :
    (0<backwardDistance (k*L+b) (i*L) (j*L) ∧
       backwardDistance (k*L+b) (i*L) (j*L)≤L) ↔
      i=j+1 ∨ (i=0 ∧ j=k) := by
  by_cases hji : j≤i
  · have hmul := Nat.mul_le_mul_right L hji
    simp only [backwardDistance, if_pos hmul]
    constructor
    · rintro ⟨hp,hd⟩
      left
      apply Classical.byContradiction
      intro hn
      have hij : j<i := by
        apply Classical.byContradiction
        intro h
        have : i=j := by omega
        subst i
        omega
      have hle : j+2≤i := by omega
      have hm := Nat.mul_le_mul_right L hle
      rw [Nat.add_mul, Nat.two_mul] at hm
      omega
    · rintro (e | ⟨a,f⟩)
      · rw [e, Nat.add_mul, Nat.one_mul]; omega
      · omega
  · have hij : i<j := by omega
    have hm : i*L < j*L := Nat.mul_lt_mul_of_pos_right hij hL
    have hjm := Nat.mul_le_mul_right L hj
    simp only [backwardDistance, if_neg (Nat.not_le_of_gt hm)]
    constructor
    · rintro ⟨_,hd⟩
      right
      have hi0 : i=0 := by
        apply Classical.byContradiction
        intro hn
        have hm' := Nat.mul_le_mul_right L (show 1≤i by omega)
        rw [Nat.one_mul] at hm'
        omega
      refine ⟨hi0, ?_⟩
      subst i
      apply Classical.byContradiction
      intro hn
      have hm' := Nat.mul_le_mul_right L (show j+1≤k by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm'
      simp at hd
      omega
    · rintro (ha | ⟨ha,hj'⟩)
      · omega
      · subst i; subst j; simp; omega

/-- There is at least one unmarked index if the allowed step interval contains 1 and 2. -/
theorem skips_one {L k b : Nat} (hL : 2≤L) (hk : 0<k) (hb : 0<b) :
    1<k*L+b ∧ ∀ i : Nat, i*L ≠ 1 := by
  have h := Nat.mul_le_mul_right L (show 1≤k by omega)
  rw [Nat.one_mul] at h
  constructor
  · omega
  · intro i
    by_cases hi : i=0
    · simp [hi]
    · have h' := Nat.mul_le_mul_right L (show 1≤i by omega)
      rw [Nat.one_mul] at h'
      omega

theorem circle_decomposition {m L : Nat} (hL : 0<L) (hm : L<m) :
    ∃ k b : Nat, 0<k ∧ 0<b ∧ b≤L ∧ m=k*L+b := by
  let k := (m-1)/L
  let b := (m-1)%L+1
  have hd := Nat.mod_add_div (m-1) L
  have hlt := Nat.mod_lt (m-1) hL
  refine ⟨k,b, Nat.div_pos_iff.mpr ⟨hL, by omega⟩, by dsimp [b]; omega,
      by dsimp [b]; omega, ?_⟩
  dsimp [k,b]
  rw [Nat.mul_comm]
  omega

theorem distance_eq_mod {m a b : Nat} (ha : a<m) (hb : b<m) :
    backwardDistance m a b = (m+a-b)%m := by
  by_cases h : b≤a
  · have he : m+a-b=(a-b)+m := by omega
    simp [backwardDistance,h,he,Nat.mod_eq_of_lt (show a-b<m by omega)]
  · have he : m+a-b=m-(b-a) := by omega
    simp [backwardDistance,h,he,Nat.mod_eq_of_lt (show m-(b-a)<m by omega)]

#print axioms circle_decomposition
#print axioms distance_eq_mod
#print axioms backward_edge
#print axioms skips_one
end A401119.MersenneIntervalCycle
