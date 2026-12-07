import DigitProgram

namespace Erdos28.DigitProgram
open Erdos28.Rectangle

/-- Append a most significant zero block, reserving state zero at its boundary. -/
def pad : Program → Program
  | .last f => .step (fun i j => if j = 0 then f i else []) (.last (fun _ => [0]))
  | .step f p => .step f (pad p)

theorem pad_layers (p : Program) : layers (pad p) = layers p + 1 := by
  induction p with
  | last => rfl
  | step f p ih => simp [pad, layers, ih]

theorem pad_valid {b : Nat} (positive : 0 < b) (p : Program) (h : valid b p) :
    valid b (pad p) := by
  induction p with
  | last f =>
    constructor
    · intro i j
      by_cases hz : j = 0
      · simpa [hz] using h i
      · simp [hz,Good]
    · intro i
      simp [Good,positive]
  | step f p ih => exact ⟨h.1, ih h.2⟩

theorem pad_runs {b W : Nat} (w : 0 < W) (p : Program) (i x : Nat) :
    runs b W (pad p) i x ↔ runs b W p i x := by
  induction p generalizing i x with
  | last f =>
    constructor
    · rintro ⟨j,hj,d,hd,y,hy,he⟩
      have hz : j = 0 := by
        by_cases h : j = 0
        · exact h
        · simp [h] at hd
      simp [hz] at hd
      have h : y = 0 := List.mem_singleton.mp hy
      have hx : x = d := by simpa [h] using he
      simpa [runs, hx] using hd
    · intro hx
      exact ⟨0,w,x,by simpa [runs] using hx,0,by simp [runs],by simp⟩
  | step f p ih =>
    constructor
    · rintro ⟨j,hj,d,hd,y,hy,he⟩
      exact ⟨j,hj,d,hd,y,(ih j y).mp hy,he⟩
    · rintro ⟨j,hj,d,hd,y,hy,he⟩
      exact ⟨j,hj,d,hd,y,(ih j y).mpr hy,he⟩

theorem padMany {b W : Nat} (hb : 0 < b) (hw : 0 < W) (p : Program)
    (good : valid b p) (a : Nat) : ∃ q : Program,
    layers q = layers p+a ∧ valid b q ∧ ∀ i x, runs b W q i x ↔ runs b W p i x := by
  induction a with
  | zero => exact ⟨p,by simp,good,by simp⟩
  | succ a ih =>
    obtain ⟨q,hl,hg,hr⟩ := ih
    exact ⟨pad q,by rw [pad_layers,hl]; omega, pad_valid hb q hg,
      fun i x => (pad_runs hw q i x).trans (hr i x)⟩

#print axioms padMany
end Erdos28.DigitProgram
