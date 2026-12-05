import APCore

/-! Transport an exclusion in the 256-point interval to both orientations in 278 points. -/

namespace GreenAPWindow

def RedFree (N : Nat) (f : Nat → Bool) : Prop :=
  ∀ a d, 0 < d → a+2*d < N → f a = true → f (a+d) = true → f (a+2*d) = true → False

def BlueFree (N : Nat) (f : Nat → Bool) : Prop :=
  ∀ a d, 0 < d → a+16*d < N → ∃ j : Fin 17, f (a+j.val*d) = true

def forward (f : Nat → Bool) (b i : Nat) : Bool :=
  if i < 256 then f (b+i) else false

def backward (f : Nat → Bool) (b i : Nat) : Bool :=
  if i < 256 then f (b+(255-i)) else false

private theorem inside {i : Nat} {v : Bool} (h : (if i < 256 then v else false) = true) :
    i < 256 := by
  by_cases e : i < 256
  · exact e
  · simp [e] at h

theorem forward_red {f : Nat → Bool} {b : Nat} (hb : b ≤ 22) (hr : RedFree 278 f) :
    GreenAP256.NoTriple (forward f b) := by
  intro a d hd h0 h1 h2
  have hlim : a+2*d < 256 := inside h2
  have ha : a < 256 := by omega
  have hmid : a+d < 256 := by omega
  apply hr (b+a) d hd (by omega)
  · simpa only [forward, if_pos ha] using h0
  · simpa only [forward, if_pos hmid, Nat.add_assoc] using h1
  · simpa only [forward, if_pos hlim, Nat.add_assoc] using h2

theorem backward_red {f : Nat → Bool} {b : Nat} (hb : b ≤ 22) (hr : RedFree 278 f) :
    GreenAP256.NoTriple (backward f b) := by
  intro a d hd h0 h1 h2
  have hlim : a+2*d < 256 := inside h2
  have ha : a < 256 := by omega
  have hmid : a+d < 256 := by omega
  apply hr (b+(255-(a+2*d))) d hd (by omega)
  · simpa only [backward, if_pos hlim] using h2
  · rw [show b+(255-(a+2*d))+d = b+(255-(a+d)) by omega]
    simpa only [backward, if_pos hmid] using h1
  · rw [show b+(255-(a+2*d))+2*d = b+(255-a) by omega]
    simpa only [backward, if_pos ha] using h0

theorem forward_blue {f : Nat → Bool} {b : Nat} (hb : b ≤ 22) (hp : BlueFree 278 f) :
    GreenAP256.HasEdges (forward f b) := by
  constructor
  intro a d hd hlim
  obtain ⟨j, hj⟩ := hp (b+a) d hd (by omega)
  have j16 : j.val ≤ 16 := by omega
  have jm : j.val*d ≤ 16*d := Nat.mul_le_mul_right d j16
  have hwin : a+j.val*d < 256 := by omega
  refine ⟨a+j.val*d, List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩, ?_⟩
  simpa only [forward, if_pos hwin, Nat.add_assoc] using hj

theorem backward_blue {f : Nat → Bool} {b : Nat} (hb : b ≤ 22) (hp : BlueFree 278 f) :
    GreenAP256.HasEdges (backward f b) := by
  constructor
  intro a d hd hlim
  obtain ⟨j, hj⟩ := hp (b+(255-(a+16*d))) d hd (by omega)
  have j16 : j.val ≤ 16 := by omega
  have t16 : 16-j.val ≤ 16 := by omega
  have th : 16-j.val < 17 := by omega
  have tm : (16-j.val)*d ≤ 16*d := Nat.mul_le_mul_right d t16
  have sum : (16-j.val)*d + j.val*d = 16*d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel j16]
  have hwin : a+(16-j.val)*d < 256 := by omega
  refine ⟨a+(16-j.val)*d, List.mem_map.mpr ⟨16-j.val, List.mem_range.mpr th, rfl⟩, ?_⟩
  simp only [backward, if_pos hwin]
  rw [show b+(255-(a+(16-j.val)*d)) = b+(255-(a+16*d))+j.val*d by omega]
  exact hj

def templateCells : List Nat := [241,228,209,145,170,183,184,149]

def TemplateExcluded : Prop :=
  ∀ g : Nat → Bool, GreenAP256.NoTriple g → GreenAP256.HasEdges g →
    ¬ ∀ x ∈ templateCells, g x = true

private theorem seed_lt {x : Nat} (hx : x ∈ templateCells) : x < 256 := by
  simp [templateCells] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem forward_exclusion (k : TemplateExcluded) {f : Nat → Bool} {b : Nat}
    (hb : b ≤ 22) (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ y ∈ templateCells.map (fun x => b+x), f y = true := by
  intro h
  apply k (forward f b) (forward_red hb hr) (forward_blue hb hp)
  intro x hx
  have hh := h (b+x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  simpa only [forward, if_pos (seed_lt hx)] using hh

theorem backward_exclusion (k : TemplateExcluded) {f : Nat → Bool} {b : Nat}
    (hb : b ≤ 22) (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ y ∈ templateCells.map (fun x => b+(255-x)), f y = true := by
  intro h
  apply k (backward f b) (backward_red hb hr) (backward_blue hb hp)
  intro x hx
  have hh := h (b+(255-x)) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  simpa only [backward, if_pos (seed_lt hx)] using hh

end GreenAPWindow
#print axioms GreenAPWindow.forward_exclusion
#print axioms GreenAPWindow.backward_exclusion
