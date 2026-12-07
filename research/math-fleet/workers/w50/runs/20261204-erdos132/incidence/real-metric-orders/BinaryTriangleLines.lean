import Mathlib

namespace Erdos132.BinaryTriangleLines

abbrev Row := ℤ × ℤ

/-- The two coefficients left after subtracting the common constant and
dividing by the nonzero difference of the two squared spoke lengths. -/
def line (s : Fin 3) (i : Fin 8) : Row :=
  match s.val, i.val with
  | 0, 0 => (0,0)
  | 0, 1 => (-1,1)
  | 0, 2 => (-1,1)
  | 0, 3 => (-2,1)
  | 0, 4 => (-1,1)
  | 0, 5 => (-2,1)
  | 0, 6 => (-2,1)
  | 0, 7 => (-3,0)
  | 1, 0 => (0,0)
  | 1, 1 => (3,3)
  | 1, 2 => (-3,1)
  | 1, 3 => (0,1)
  | 1, 4 => (-3,1)
  | 1, 5 => (0,1)
  | 1, 6 => (-6,3)
  | 1, 7 => (-3,0)
  | 2, 0 => (0,0)
  | 2, 1 => (-5,1)
  | 2, 2 => (-3,3)
  | 2, 3 => (-8,3)
  | 2, 4 => (-3,3)
  | 2, 5 => (-8,3)
  | 2, 6 => (-6,1)
  | 2, 7 => (-11,0)
  | _, _ => (0,0)

def four (s : Fin 3) (i j k l : Fin 8) : Fin 4 → Row :=
  ![line s i,line s j,line s k,line s l]

def parallelConflict (L : Fin 4 → Row) : Prop :=
  ∃ i j, (L i).2=(L j).2 ∧ (L i).1≠(L j).1

def signConflict (L : Fin 4 → Row) : Prop :=
  ∃ i j, (L i).2<(L j).2 ∧ (L i).1≤(L j).1

def areaConflict (L : Fin 4 → Row) : Prop :=
  ∃ i j k, ((L i).1-(L j).1)*((L k).2-(L i).2) ≠
    ((L i).1-(L k).1)*((L j).2-(L i).2)

def forces (L : Fin 4 → Row) (u : ℤ) : Prop :=
  ∃ i j, (L i).2≠(L j).2 ∧ (L i).1+u*(L i).2=0 ∧ (L j).1+u*(L j).2=0

instance (L : Fin 4 → Row) : Decidable (parallelConflict L) := by unfold parallelConflict; infer_instance
instance (L : Fin 4 → Row) : Decidable (signConflict L) := by unfold signConflict; infer_instance
instance (L : Fin 4 → Row) : Decidable (areaConflict L) := by unfold areaConflict; infer_instance
instance (L : Fin 4 → Row) (u : ℤ) : Decidable (forces L u) := by unfold forces; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificate : ∀ (s : Fin 3) (i j k l : Fin 8), i<j → j<k → k<l →
    let L := four s i j k l
    parallelConflict L ∨ signConflict L ∨ areaConflict L ∨
      (s=0 ∧ (forces L 1 ∨ forces L 2)) := by decide +kernel

theorem feasible (L : Fin 4 → Row) {y h : ℝ} (pos : 0<h)
    (rows : ∀ i, y = ((L i).1:ℝ) + h*((L i).2:ℝ)) :
    ¬parallelConflict L ∧ ¬signConflict L ∧ ¬areaConflict L := by
  have sub (i j : Fin 4) : (((L i).1-(L j).1:ℤ):ℝ) = h*(((L j).2-(L i).2:ℤ):ℝ) := by
    push_cast
    linarith [rows i, rows j]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i,j,eq,ne⟩
    have h := sub i j
    rw [eq, sub_self] at h
    have z : (((L i).1-(L j).1:ℤ):ℝ)=0 := by simpa using h
    have z' : (L i).1-(L j).1=0 := by exact_mod_cast z
    exact ne (sub_eq_zero.mp z')
  · rintro ⟨i,j,up,down⟩
    have a : (0:ℝ)<(((L j).2-(L i).2:ℤ):ℝ) := by exact_mod_cast (sub_pos.mpr up)
    have b : (((L i).1-(L j).1:ℤ):ℝ) ≤ 0 := by exact_mod_cast (sub_nonpos.mpr down)
    have v := mul_pos pos a
    rw [← sub i j] at v
    exact (not_lt_of_ge b) v
  · rintro ⟨i,j,k,neq⟩
    apply neq
    have id : (((L i).1-(L j).1:ℤ):ℝ)*(((L k).2-(L i).2:ℤ):ℝ) =
        (((L i).1-(L k).1:ℤ):ℝ)*(((L j).2-(L i).2:ℤ):ℝ) := by
      rw [sub i j, sub i k]
      ring
    exact_mod_cast id

theorem forced (L : Fin 4 → Row) {h y : ℝ} {u : ℤ}
    (rows : ∀ i, y = ((L i).1:ℝ) + h*((L i).2:ℝ)) (w : forces L u) :
    h=(u:ℝ) ∧ y=0 := by
  obtain ⟨i,j,slopes,ai,aj⟩ := w
  have di : ((L i).1:ℝ)+(u:ℝ)*((L i).2:ℝ)=0 := by exact_mod_cast ai
  have dj : ((L j).1:ℝ)+(u:ℝ)*((L j).2:ℝ)=0 := by exact_mod_cast aj
  have slope : ((L i).2:ℝ)-((L j).2:ℝ)≠0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast slopes
  have product : (h-(u:ℝ))*(((L i).2:ℝ)-((L j).2:ℝ))=0 := by
    linear_combination (rows j) - (rows i) - di + dj
  have fixed := sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right slope)
  refine ⟨fixed, ?_⟩
  rw [rows i,fixed,di]

theorem intersection {s : Fin 3} {i j k l : Fin 8} (first : i<j) (middle : j<k) (last : k<l)
    {h y : ℝ} (pos : 0<h)
    (rows : ∀ a, y = (((four s i j k l a).1:ℤ):ℝ) + h*(((four s i j k l a).2:ℤ):ℝ)) :
    s=0 ∧ (h=1 ∨ h=2) ∧ y=0 := by
  have ok := feasible _ pos rows
  rcases certificate s i j k l first middle last with p|n|a|⟨shape,fs⟩
  · exact (ok.1 p).elim
  · exact (ok.2.1 n).elim
  · exact (ok.2.2 a).elim
  · rcases fs with w|w
    · obtain ⟨hs,z⟩ := forced _ rows w
      exact ⟨shape,Or.inl (by simpa using hs),z⟩
    · obtain ⟨hs,z⟩ := forced _ rows w
      exact ⟨shape,Or.inr (by simpa using hs),z⟩

#print axioms certificate
#print axioms intersection

end Erdos132.BinaryTriangleLines
