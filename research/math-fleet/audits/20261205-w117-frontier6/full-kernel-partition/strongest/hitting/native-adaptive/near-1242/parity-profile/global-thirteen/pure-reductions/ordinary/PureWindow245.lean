import PureCore245
import OriginalBridge

/-! Transport an exclusion in the 245-point interval to both orientations in 278 points. -/

namespace GreenAPWindow245

def RedFree (N : Nat) (f : Nat → Bool) : Prop :=
  ∀ a d, 0 < d → a+2*d < N → f a = true → f (a+d) = true → f (a+2*d) = true → False

def BlueFree (N : Nat) (f : Nat → Bool) : Prop :=
  ∀ a d, 0 < d → a+16*d < N → ∃ j : Fin 17, f (a+j.val*d) = true

def forward (f : Nat → Bool) (b i : Nat) : Bool :=
  if i < 245 then f (b+i) else false

def backward (f : Nat → Bool) (b i : Nat) : Bool :=
  if i < 245 then f (b+(244-i)) else false

private theorem inside {i : Nat} {v : Bool} (h : (if i < 245 then v else false) = true) :
    i < 245 := by
  by_cases e : i < 245
  · exact e
  · simp [e] at h

theorem forward_red {f : Nat → Bool} {b : Nat} (hb : b ≤ 33) (hr : RedFree 278 f) :
    GreenAP245.NoTriple (forward f b) := by
  intro a d hd h0 h1 h2
  have hlim : a+2*d < 245 := inside h2
  have ha : a < 245 := by omega
  have hmid : a+d < 245 := by omega
  apply hr (b+a) d hd (by omega)
  · simpa only [forward, if_pos ha] using h0
  · simpa only [forward, if_pos hmid, Nat.add_assoc] using h1
  · simpa only [forward, if_pos hlim, Nat.add_assoc] using h2

theorem backward_red {f : Nat → Bool} {b : Nat} (hb : b ≤ 33) (hr : RedFree 278 f) :
    GreenAP245.NoTriple (backward f b) := by
  intro a d hd h0 h1 h2
  have hlim : a+2*d < 245 := inside h2
  have ha : a < 245 := by omega
  have hmid : a+d < 245 := by omega
  apply hr (b+(244-(a+2*d))) d hd (by omega)
  · simpa only [backward, if_pos hlim] using h2
  · rw [show b+(244-(a+2*d))+d = b+(244-(a+d)) by omega]
    simpa only [backward, if_pos hmid] using h1
  · rw [show b+(244-(a+2*d))+2*d = b+(244-a) by omega]
    simpa only [backward, if_pos ha] using h0

theorem forward_blue {f : Nat → Bool} {b : Nat} (hb : b ≤ 33) (hp : BlueFree 278 f) :
    GreenAP245.HasEdges (forward f b) := by
  constructor
  intro a d hd hlim
  obtain ⟨j, hj⟩ := hp (b+a) d hd (by omega)
  have j16 : j.val ≤ 16 := by omega
  have jm : j.val*d ≤ 16*d := Nat.mul_le_mul_right d j16
  have hwin : a+j.val*d < 245 := by omega
  refine ⟨a+j.val*d, List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩, ?_⟩
  simpa only [forward, if_pos hwin, Nat.add_assoc] using hj

theorem backward_blue {f : Nat → Bool} {b : Nat} (hb : b ≤ 33) (hp : BlueFree 278 f) :
    GreenAP245.HasEdges (backward f b) := by
  constructor
  intro a d hd hlim
  obtain ⟨j, hj⟩ := hp (b+(244-(a+16*d))) d hd (by omega)
  have j16 : j.val ≤ 16 := by omega
  have t16 : 16-j.val ≤ 16 := by omega
  have th : 16-j.val < 17 := by omega
  have tm : (16-j.val)*d ≤ 16*d := Nat.mul_le_mul_right d t16
  have sum : (16-j.val)*d + j.val*d = 16*d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel j16]
  have hwin : a+(16-j.val)*d < 245 := by omega
  refine ⟨a+(16-j.val)*d, List.mem_map.mpr ⟨16-j.val, List.mem_range.mpr th, rfl⟩, ?_⟩
  simp only [backward, if_pos hwin]
  rw [show b+(244-(a+(16-j.val)*d)) = b+(244-(a+16*d))+j.val*d by omega]
  exact hj




def PatternExcluded (cells : List Nat) : Prop :=
  ∀ g : Nat → Bool, GreenAP245.NoTriple g → GreenAP245.HasEdges g →
    ¬ ∀ x ∈ cells, g x = true

theorem forward_pattern {cells : List Nat} (inside : ∀ x ∈ cells, x < 245)
    (excluded : PatternExcluded cells) {f : Nat → Bool} {b : Nat} (hb : b ≤ 33)
    (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ y ∈ cells.map (fun x => b+x), f y = true := by
  intro h
  apply excluded (forward f b) (forward_red hb hr) (forward_blue hb hp)
  intro x hx
  have red := h (b+x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  simpa only [forward, if_pos (inside x hx)] using red

theorem backward_pattern {cells : List Nat} (inside : ∀ x ∈ cells, x < 245)
    (excluded : PatternExcluded cells) {f : Nat → Bool} {b : Nat} (hb : b ≤ 33)
    (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ y ∈ cells.map (fun x => b+(244-x)), f y = true := by
  intro h
  apply excluded (backward f b) (backward_red hb hr) (backward_blue hb hp)
  intro x hx
  have red := h (b+(244-x)) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  simpa only [backward, if_pos (inside x hx)] using red




theorem model_APs (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true) :
    RedFree 278 f ∧ BlueFree 278 f := by
  constructor
  · intro a d hd lim ha hb hc
    apply GreenHitting.noTriple_of_cnf hf a d hd
    · simpa only [GreenHitting.extend, if_pos (show a < 278 by omega)] using ha
    · simpa only [GreenHitting.extend, if_pos (show a+d < 278 by omega)] using hb
    · simpa only [GreenHitting.extend, if_pos lim] using hc
  · intro a d hd lim
    obtain ⟨x, hx, hred⟩ := (GreenHitting.edges_of_cnf hf).long a d hd lim
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have h17 : j < 17 := List.mem_range.mp hj
    have hm : j*d ≤ 16*d := Nat.mul_le_mul_right d (show j ≤ 16 by omega)
    refine ⟨⟨j,h17⟩, ?_⟩
    simpa only [GreenHitting.extend, if_pos (show a+j*d < 278 by omega)] using hred


end GreenAPWindow245
#print axioms GreenAPWindow245.model_APs
