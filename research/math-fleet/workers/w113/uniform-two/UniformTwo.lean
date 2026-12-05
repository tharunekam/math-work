prelude
import Init.Data.List.Lemmas
import Init.Data.Bool
import Init.Data.Nat.Bitwise.Basic
import Init.Omega

namespace VegaUniformTwo
set_option maxRecDepth 25000
set_option maxHeartbeats 0

def adjacencyMasks : List Nat := [300, 312, 593, 579, 1158, 3139, 4268, 2384, 4739, 3340, 4656, 4768, 3392]
def undirectedEdges : List (Nat × Nat) := [(0,2), (0,3), (0,5), (0,8), (1,3), (1,4), (1,5), (1,8), (2,4), (2,6), (2,9), (3,6), (3,9), (4,7), (4,10), (5,6), (5,10), (5,11), (6,7), (6,12), (7,8), (7,11), (8,9), (8,12), (9,10), (9,11), (10,12), (11,12)]
noncomputable def upperEdges := (List.range 13).flatMap fun i =>
  ((List.range 13).filter fun j => decide (i < j) && ((adjacencyMasks[i]?).getD 0).testBit j).map fun j => (i,j)
theorem exact_edge_set : upperEdges = undirectedEdges := rfl
theorem edge_count : undirectedEdges.length = 28 := rfl

def coord (xs : List Nat) (i : Nat) := (xs[i]?).getD 0
def graphCost (xs : List Nat) : Nat := undirectedEdges.foldr
  (fun e total => coord xs e.1 * coord xs e.2 + total) 0

def edgeCost : List Nat → Nat
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12] => v0*v2 + (v0*v3 + (v0*v5 + (v0*v8 + (v1*v3 + (v1*v4 + (v1*v5 + (v1*v8 + (v2*v4 + (v2*v6 + (v2*v9 + (v3*v6 + (v3*v9 + (v4*v7 + (v4*v10 + (v5*v6 + (v5*v10 + (v5*v11 + (v6*v7 + (v6*v12 + (v7*v8 + (v7*v11 + (v8*v9 + (v8*v12 + (v9*v10 + (v9*v11 + (v10*v12 + (v11*v12 + (0))))))))))))))))))))))))))))
  | _ => 0

theorem exact_evaluation (xs : List Nat) (h : xs.length=13) : edgeCost xs=graphCost xs := by
  rcases xs with _ | ⟨v0, xs⟩
  · simp at h
  rcases xs with _ | ⟨v1, xs⟩
  · simp at h
  rcases xs with _ | ⟨v2, xs⟩
  · simp at h
  rcases xs with _ | ⟨v3, xs⟩
  · simp at h
  rcases xs with _ | ⟨v4, xs⟩
  · simp at h
  rcases xs with _ | ⟨v5, xs⟩
  · simp at h
  rcases xs with _ | ⟨v6, xs⟩
  · simp at h
  rcases xs with _ | ⟨v7, xs⟩
  · simp at h
  rcases xs with _ | ⟨v8, xs⟩
  · simp at h
  rcases xs with _ | ⟨v9, xs⟩
  · simp at h
  rcases xs with _ | ⟨v10, xs⟩
  · simp at h
  rcases xs with _ | ⟨v11, xs⟩
  · simp at h
  rcases xs with _ | ⟨v12, xs⟩
  · simp at h
  cases xs with
  | nil => rfl
  | cons a xs => simp at h <;> omega

def count (z : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x=z then count z xs + 1 else count z xs

def safe (xs : List Nat) := decide (12 ≤ edgeCost xs)

def visit (good : List Nat → Bool) : Nat → Nat → Nat → List Nat → Bool
  | 0, f, h, pre => if f=0 ∧ h=0 then good pre.reverse else true
  | n+1, f, h, pre =>
    visit good n f h (0::pre) &&
    (match h with | 0 => true | b+1 => visit good n f b (1::pre)) &&
    (match f with | 0 => true | a+1 => visit good n a h (2::pre))

private theorem zeroStep {g n a b p} (h : visit g (n+1) a b p = true) : visit g n a b (0::p)=true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
private theorem oneStep {g n a b p} (h : visit g (n+1) a (b+1) p = true) : visit g n a b (1::p)=true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
private theorem twoStep {g n a b p} (h : visit g (n+1) (a+1) b p = true) : visit g n a b (2::p)=true :=
  (Bool.and_eq_true_iff.mp h).2

theorem visit_sound (g : List Nat → Bool) (xs pre : List Nat)
    (allowed : ∀ z ∈ xs, z=0 ∨ z=1 ∨ z=2)
    (h : visit g xs.length (count 2 xs) (count 1 xs) pre = true) :
    g (pre.reverse ++ xs) = true := by
  induction xs generalizing pre with
  | nil => simpa [visit, count] using h
  | cons z xs ih =>
    have tail : ∀ q ∈ xs, q=0 ∨ q=1 ∨ q=2 := fun q hq => allowed q (List.mem_cons_of_mem _ hq)
    rcases allowed z (by simp) with hz|hz|hz
    · subst z
      have step : visit g xs.length (count 2 xs) (count 1 xs) (0::pre) = true :=
        zeroStep (by simpa [count] using h)
      simpa [List.reverse_cons, List.append_assoc] using ih (0::pre) tail step
    · subst z
      have step : visit g xs.length (count 2 xs) (count 1 xs) (1::pre) = true :=
        oneStep (by simpa [count] using h)
      simpa [List.reverse_cons, List.append_assoc] using ih (1::pre) tail step
    · subst z
      have step : visit g xs.length (count 2 xs) (count 1 xs) (2::pre) = true :=
        twoStep (by simpa [count] using h)
      simpa [List.reverse_cons, List.append_assoc] using ih (2::pre) tail step

def endpointCount : Nat → Nat → Nat → Nat
  | 0, f, h => if f=0 ∧ h=0 then 1 else 0
  | n+1, f, h => endpointCount n f h +
    (match h with | 0 => 0 | b+1 => endpointCount n f b) +
    (match f with | 0 => 0 | a+1 => endpointCount n a h)

theorem enumeration_size : endpointCount 13 6 1 = 12012 := rfl

private theorem branch0000 : visit safe 9 6 1 [0, 0, 0, 0] = true := rfl
private theorem branch0001 : visit safe 9 6 0 [1, 0, 0, 0] = true := rfl
private theorem branch0002 : visit safe 9 5 1 [2, 0, 0, 0] = true := rfl
private theorem branch0010 : visit safe 9 6 0 [0, 1, 0, 0] = true := rfl
private theorem branch0012 : visit safe 9 5 0 [2, 1, 0, 0] = true := rfl
private theorem branch0020 : visit safe 9 5 1 [0, 2, 0, 0] = true := rfl
private theorem branch0021 : visit safe 9 5 0 [1, 2, 0, 0] = true := rfl
private theorem branch0022 : visit safe 9 4 1 [2, 2, 0, 0] = true := rfl
private theorem branch0100 : visit safe 9 6 0 [0, 0, 1, 0] = true := rfl
private theorem branch0102 : visit safe 9 5 0 [2, 0, 1, 0] = true := rfl
private theorem branch0120 : visit safe 9 5 0 [0, 2, 1, 0] = true := rfl
private theorem branch0122 : visit safe 9 4 0 [2, 2, 1, 0] = true := rfl
private theorem branch0200 : visit safe 9 5 1 [0, 0, 2, 0] = true := rfl
private theorem branch0201 : visit safe 9 5 0 [1, 0, 2, 0] = true := rfl
private theorem branch0202 : visit safe 9 4 1 [2, 0, 2, 0] = true := rfl
private theorem branch0210 : visit safe 9 5 0 [0, 1, 2, 0] = true := rfl
private theorem branch0212 : visit safe 9 4 0 [2, 1, 2, 0] = true := rfl
private theorem branch0220 : visit safe 9 4 1 [0, 2, 2, 0] = true := rfl
private theorem branch0221 : visit safe 9 4 0 [1, 2, 2, 0] = true := rfl
private theorem branch0222 : visit safe 9 3 1 [2, 2, 2, 0] = true := rfl
private theorem branch1000 : visit safe 9 6 0 [0, 0, 0, 1] = true := rfl
private theorem branch1002 : visit safe 9 5 0 [2, 0, 0, 1] = true := rfl
private theorem branch1020 : visit safe 9 5 0 [0, 2, 0, 1] = true := rfl
private theorem branch1022 : visit safe 9 4 0 [2, 2, 0, 1] = true := rfl
private theorem branch1200 : visit safe 9 5 0 [0, 0, 2, 1] = true := rfl
private theorem branch1202 : visit safe 9 4 0 [2, 0, 2, 1] = true := rfl
private theorem branch1220 : visit safe 9 4 0 [0, 2, 2, 1] = true := rfl
private theorem branch1222 : visit safe 9 3 0 [2, 2, 2, 1] = true := rfl
private theorem branch2000 : visit safe 9 5 1 [0, 0, 0, 2] = true := rfl
private theorem branch2001 : visit safe 9 5 0 [1, 0, 0, 2] = true := rfl
private theorem branch2002 : visit safe 9 4 1 [2, 0, 0, 2] = true := rfl
private theorem branch2010 : visit safe 9 5 0 [0, 1, 0, 2] = true := rfl
private theorem branch2012 : visit safe 9 4 0 [2, 1, 0, 2] = true := rfl
private theorem branch2020 : visit safe 9 4 1 [0, 2, 0, 2] = true := rfl
private theorem branch2021 : visit safe 9 4 0 [1, 2, 0, 2] = true := rfl
private theorem branch2022 : visit safe 9 3 1 [2, 2, 0, 2] = true := rfl
private theorem branch2100 : visit safe 9 5 0 [0, 0, 1, 2] = true := rfl
private theorem branch2102 : visit safe 9 4 0 [2, 0, 1, 2] = true := rfl
private theorem branch2120 : visit safe 9 4 0 [0, 2, 1, 2] = true := rfl
private theorem branch2122 : visit safe 9 3 0 [2, 2, 1, 2] = true := rfl
private theorem branch2200 : visit safe 9 4 1 [0, 0, 2, 2] = true := rfl
private theorem branch2201 : visit safe 9 4 0 [1, 0, 2, 2] = true := rfl
private theorem branch2202 : visit safe 9 3 1 [2, 0, 2, 2] = true := rfl
private theorem branch2210 : visit safe 9 4 0 [0, 1, 2, 2] = true := rfl
private theorem branch2212 : visit safe 9 3 0 [2, 1, 2, 2] = true := rfl
private theorem branch2220 : visit safe 9 3 1 [0, 2, 2, 2] = true := rfl
private theorem branch2221 : visit safe 9 3 0 [1, 2, 2, 2] = true := rfl
private theorem branch2222 : visit safe 9 2 1 [2, 2, 2, 2] = true := rfl

theorem all_endpoints_checked : visit safe 13 6 1 [] = true :=
  (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch0000, branch0001⟩, branch0002⟩), (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch0010, rfl⟩, branch0012⟩)⟩, (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch0020, branch0021⟩, branch0022⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch0100, rfl⟩, branch0102⟩), rfl⟩, (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch0120, rfl⟩, branch0122⟩)⟩)⟩, (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch0200, branch0201⟩, branch0202⟩), (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch0210, rfl⟩, branch0212⟩)⟩, (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch0220, branch0221⟩, branch0222⟩)⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch1000, rfl⟩, branch1002⟩), rfl⟩, (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch1020, rfl⟩, branch1022⟩)⟩), rfl⟩, (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch1200, rfl⟩, branch1202⟩), rfl⟩, (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch1220, rfl⟩, branch1222⟩)⟩)⟩)⟩, (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch2000, branch2001⟩, branch2002⟩), (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch2010, rfl⟩, branch2012⟩)⟩, (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch2020, branch2021⟩, branch2022⟩)⟩), (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch2100, rfl⟩, branch2102⟩), rfl⟩, (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch2120, rfl⟩, branch2122⟩)⟩)⟩, (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch2200, branch2201⟩, branch2202⟩), (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch2210, rfl⟩, branch2212⟩)⟩, (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨branch2220, branch2221⟩, branch2222⟩)⟩)⟩)⟩)

theorem minimum_lower (x : List Nat) (length13 : x.length = 13)
    (alphabet : ∀ i ∈ x, i=0 ∨ i=1 ∨ i=2) (six : count 2 x=6) (single : count 1 x=1) :
    12 ≤ graphCost x := by
  rw [← exact_evaluation x length13]
  have h := visit_sound safe x [] alphabet (by simpa [length13,six,single] using all_endpoints_checked)
  exact of_decide_eq_true (by simpa only [List.reverse_nil, List.nil_append, safe] using h)

def extremizer : List Nat := [2, 2, 2, 0, 0, 0, 2, 1, 0, 0, 2, 2, 0]
theorem sharp : extremizer.length=13 ∧ (count 2 extremizer=6) ∧ (count 1 extremizer=1) ∧ graphCost extremizer=12 := by decide
theorem extremizer_alphabet : ∀ i ∈ extremizer, i=0 ∨ i=1 ∨ i=2 := by
  have h : extremizer.all (fun i => decide (i=0 ∨ i=1 ∨ i=2)) = true := rfl
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp h i hi)
theorem exact_normalization : 12 * 169 = 3 * 26^2 := rfl

def Endpoint (x : List Nat) : Prop := x.length=13 ∧ (∀ i ∈ x, i=0 ∨ i=1 ∨ i=2) ∧ count 2 x=6 ∧ count 1 x=1
theorem normalized_lower {x : List Nat} (h : Endpoint x) : 3*26^2 ≤ 169*graphCost x := by
  obtain ⟨hl,ha,h6,h1⟩ := h
  exact Nat.mul_le_mul_left 169 (minimum_lower x hl ha h6 h1)
theorem attained_minimum : (∀ x, Endpoint x → 12 ≤ graphCost x) ∧
    (∃ x, Endpoint x ∧ graphCost x=12) := by
  refine ⟨fun x h => minimum_lower x h.1 h.2.1 h.2.2.1 h.2.2.2, ?_⟩
  exact ⟨extremizer, ⟨sharp.1, extremizer_alphabet, sharp.2.1, sharp.2.2.1⟩, sharp.2.2.2⟩

#print axioms exact_edge_set
#print axioms exact_evaluation
#print axioms enumeration_size
#print axioms minimum_lower
#print axioms all_endpoints_checked
#print axioms sharp
#print axioms normalized_lower
#print axioms attained_minimum
end VegaUniformTwo
