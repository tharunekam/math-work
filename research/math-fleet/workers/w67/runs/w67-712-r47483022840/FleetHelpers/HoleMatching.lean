prelude
import Init.Omega
import Init.Data.List.Basic

namespace FleetHelpers.HoleMatching

/-- Every row of nonnegative integer deficits summing to one has a unique unit. -/
theorem unit_or_zero (x r : Nat) (row : x + r = 1) : x = 0 ∨ x = 1 := by omega

/-- The fifteen-point signed cap forces a hole to contain one deficient pair. -/
theorem hole_has_pair (m : Int) (cap : 255 - m - (-1) ≤ 255) : 1 ≤ m := by omega

/-- Two hole triples on a matched edge force their two other vertices to be mates. -/
theorem third_vertices (mate : Nat → Nat) (a b : Nat) (v w : Int)
    (hv : v ≤ 1) (hw : w ≤ 1)
    (four : 2 ≤ (if mate a = b then (2 : Int) else 1) + (-1) + (-1) + v + w) :
    mate a = b := by
  by_cases equal : mate a = b
  · exact equal
  · simp only [equal, if_false] at four
    omega

def distinct : List Nat → Prop
  | [] => True
  | a :: xs => (∀ b, List.Mem b xs → a ≠ b) ∧ distinct xs

def compatible (mate : Nat → Nat) (xs : List Nat) : Prop :=
  ∀ a, List.Mem a xs → ∀ b, List.Mem b xs → a ≠ b →
    ∃ v w : Int, v ≤ 1 ∧ w ≤ 1 ∧
      2 ≤ (if mate a = b then (2 : Int) else 1) + (-1) + (-1) + v + w

/-- Through each matched pair at most two distinct third vertices form holes. -/
theorem at_most_two (mate : Nat → Nat) (xs : List Nat)
    (hd : distinct xs) (hc : compatible mate xs) : xs.length ≤ 2 := by
  cases xs with
  | nil => decide
  | cons a xs =>
    cases xs with
    | nil => change 1 ≤ 2; decide
    | cons b xs =>
      cases xs with
      | nil => change 2 ≤ 2; decide
      | cons c xs =>
        have mab : List.Mem b (a :: b :: c :: xs) := List.Mem.tail _ (List.Mem.head _)
        have mac : List.Mem c (a :: b :: c :: xs) := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        have hbc : List.Mem c (b :: c :: xs) := List.Mem.tail _ (List.Mem.head _)
        have ab := hd.1 b (List.Mem.head _)
        have ac := hd.1 c hbc
        have bc := hd.2.1 c (List.Mem.head _)
        obtain ⟨v,w,hv,hw,h⟩ := hc a (List.Mem.head _) b mab ab
        obtain ⟨v',w',hv',hw',h'⟩ := hc a (List.Mem.head _) c mac ac
        exact False.elim (bc ((third_vertices mate a b v w hv hw h).symm.trans
          (third_vertices mate a c v' w' hv' hw' h')))

def holeCount : List (List Nat) → Nat
  | [] => 0
  | xs :: more => xs.length + holeCount more

theorem group_sum (mate : Nat → Nat) (groups : List (List Nat))
    (ok : ∀ xs, List.Mem xs groups → distinct xs ∧ compatible mate xs) :
    holeCount groups ≤ 2 * groups.length := by
  induction groups with
  | nil => decide
  | cons xs more ih =>
    have h := ok xs (List.Mem.head _)
    have here := at_most_two mate xs h.1 h.2
    have rest := ih (fun ys hy => ok ys (List.Mem.tail _ hy))
    change xs.length + holeCount more ≤ 2 * (more.length + 1)
    omega

theorem excludes_twenty_eight (mate : Nat → Nat) (groups : List (List Nat))
    (nine : groups.length = 9) (holes : holeCount groups = 28)
    (ok : ∀ xs, List.Mem xs groups → distinct xs ∧ compatible mate xs) : False := by
  have total := group_sum mate groups ok
  omega

/-- All transversal triples have nonnegative signed weight. -/
theorem transversal_triple (w : Int) (cap : 255 - w ≤ 255) : 0 ≤ w := by omega

/-- The signed four-deletion cap gives two units of weight on a transversal quadruple. -/
theorem transversal_four (a b c d : Int) (cap : 206 - (a+b+c+d) ≤ 204) :
    2 ≤ a+b+c+d := by omega

/-- A source cannot point at three distinct vertices in the transversal. -/
theorem transversal_degree (root : Nat) (outs : List Nat) (w : Nat → Nat → Nat → Int)
    (hd : distinct outs) (fresh : ∀ a, List.Mem a outs → root ≠ a)
    (weights : ∀ a b c, w a b c ≤ 1)
    (fork : ∀ a b, List.Mem a outs → List.Mem b outs → a ≠ b → w root a b = 0)
    (four : ∀ a b c, List.Mem a outs → List.Mem b outs → List.Mem c outs →
      root ≠ a → root ≠ b → root ≠ c → a ≠ b → a ≠ c → b ≠ c →
      2 ≤ w root a b + w root a c + w root b c + w a b c) : outs.length ≤ 2 := by
  cases outs with
  | nil => decide
  | cons a more =>
    cases more with
    | nil => change 1 ≤ 2; decide
    | cons b more =>
      cases more with
      | nil => change 2 ≤ 2; decide
      | cons c more =>
        have ma : List.Mem a (a :: b :: c :: more) := List.Mem.head _
        have mb : List.Mem b (a :: b :: c :: more) := List.Mem.tail _ (List.Mem.head _)
        have mc : List.Mem c (a :: b :: c :: more) := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        have ab := hd.1 b (List.Mem.head _)
        have ac := hd.1 c (List.Mem.tail _ (List.Mem.head _))
        have bc := hd.2.1 c (List.Mem.head _)
        have hab := fork a b ma mb ab
        have hac := fork a c ma mc ac
        have hbc := fork b c mb mc bc
        have hfour := four a b c ma mb mc (fresh a ma) (fresh b mb) (fresh c mc) ab ac bc
        have hrest := weights a b c
        omega

def forkPairs : Nat → Nat
  | 0 => 0
  | n+1 => forkPairs n + n

def transversalForks : List (List Nat) → Nat
  | [] => 0
  | xs :: more => forkPairs xs.length + transversalForks more

theorem fork_bound (groups : List (List Nat))
    (bound : ∀ xs, List.Mem xs groups → xs.length ≤ 2) :
    transversalForks groups ≤ groups.length := by
  induction groups with
  | nil => decide
  | cons xs more ih =>
    have h := bound xs (List.Mem.head _)
    have hcases : xs.length=0 ∨ xs.length=1 ∨ xs.length=2 := by omega
    have hf : forkPairs xs.length ≤ 1 := by
      rcases hcases with h | h | h <;> rw [h] <;> decide
    have rest := ih (fun ys hy => bound ys (List.Mem.tail _ hy))
    change forkPairs xs.length + transversalForks more ≤ more.length + 1
    omega

/-- A hole-free transversal on nine vertices with no three-target star cannot be tetrahedron-free. -/
theorem impossible_transversal (groups : List (List Nat)) (E : Nat) (nine : groups.length=9)
    (bound : ∀ xs, List.Mem xs groups → xs.length ≤ 2)
    (partition : E + transversalForks groups = 84) (tetrahedronFree : 6*E ≤ 3*126) : False := by
  have h := fork_bound groups bound
  omega

/-- Combining the local fork-star prohibition over all nine sources. -/
theorem matching_contradiction (groups : List (List Nat)) (E : Nat) (w : Nat → Nat → Nat → Int)
    (nine : groups.length=9) (weights : ∀ i j k, w i j k ≤ 1)
    (stars : ∀ outs, List.Mem outs groups → ∃ root, distinct outs ∧
      (∀ a, List.Mem a outs → root ≠ a) ∧
      (∀ a b, List.Mem a outs → List.Mem b outs → a ≠ b → w root a b = 0) ∧
      (∀ a b c, List.Mem a outs → List.Mem b outs → List.Mem c outs →
        root ≠ a → root ≠ b → root ≠ c → a ≠ b → a ≠ c → b ≠ c →
        206 - (w root a b + w root a c + w root b c + w a b c) ≤ 204))
    (partition : E + transversalForks groups = 84) (tetrahedronFree : 6*E ≤ 3*126) : False := by
  apply impossible_transversal groups E nine _ partition tetrahedronFree
  intro outs member
  obtain ⟨root,hd,fresh,fork,four⟩ := stars outs member
  apply transversal_degree root outs w hd fresh weights fork
  intro a b c ma mb mc ra rb rc ab ac bc
  exact transversal_four _ _ _ _ (four a b c ma mb mc ra rb rc ab ac bc)

def deficitSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + deficitSum xs

def unitCount : List Nat → Nat
  | [] => 0
  | x :: xs => (if x=1 then 1 else 0) + unitCount xs

theorem zero_row (xs : List Nat) (total : deficitSum xs = 0) :
    (∀ x, List.Mem x xs → x = 0) ∧ unitCount xs=0 := by
  induction xs with
  | nil =>
    constructor
    · intro _ h
      cases h
    · rfl
  | cons x xs ih =>
    change x + deficitSum xs = 0 at total
    have xzero : x=0 := by omega
    have tailzero : deficitSum xs=0 := by omega
    obtain ⟨mem,none⟩ := ih tailzero
    subst x
    constructor
    · intro z h
      cases h with
      | head => rfl
      | tail _ ht => exact mem z ht
    · change 0 + unitCount xs = 0
      omega

theorem unique_unit (xs : List Nat) (total : deficitSum xs=1) :
    (∀ x, List.Mem x xs → x ≤ 1) ∧ unitCount xs=1 := by
  induction xs with
  | nil => change 0=1 at total; omega
  | cons x xs ih =>
    change x + deficitSum xs=1 at total
    by_cases zero : x=0
    · subst x
      have t : deficitSum xs=1 := by omega
      obtain ⟨mem,one⟩ := ih t
      constructor
      · intro z h
        cases h with
        | head => decide
        | tail _ ht => exact mem z ht
      · change 0 + unitCount xs=1
        omega
    · have xo : x=1 := by omega
      have t : deficitSum xs=0 := by omega
      obtain ⟨mem,none⟩ := zero_row xs t
      subst x
      constructor
      · intro z h
        cases h with
        | head => decide
        | tail _ ht => have eq := mem z ht; omega
      · change 1 + unitCount xs=1
        omega

def tally {α : Type} (ws : List α) (f : α → Nat) : Nat :=
  match ws with
  | [] => 0
  | a :: more => f a + tally more f

private theorem tally_add {α : Type} (ws : List α) (f g : α → Nat) :
    tally ws (fun a => f a + g a) = tally ws f + tally ws g := by
  induction ws with
  | nil => rfl
  | cons a more ih => simp only [tally, ih]; omega

private theorem tally_zero {α : Type} (ws : List α) : tally ws (fun _ => 0) = 0 := by
  induction ws with
  | nil => rfl
  | cons x xs ih => simp only [tally, ih]

private theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    tally xs (fun x => tally ys (f x)) = tally ys (fun y => tally xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (tally_zero ys).symm
  | cons x tail ih =>
    change tally ys (f x) + tally tail (fun u => tally ys (f u)) =
      tally ys (fun y => f x y + tally tail (fun u => f u y))
    rw [tally_add, ih]

private theorem total_upper {α : Type} (xs : List α) (f : α → Nat) (k : Nat)
    (h : ∀ x, List.Mem x xs → f x ≤ k) : tally xs f ≤ k * xs.length := by
  induction xs with
  | nil => simp only [tally, List.length_nil, Nat.mul_zero, Nat.le_refl]
  | cons a tail ih =>
    have head := h a (List.Mem.head _)
    have rest := ih (fun x hx => h x (List.Mem.tail _ hx))
    change f a + tally tail f ≤ k * (tail.length+1)
    rw [Nat.mul_add, Nat.mul_one]
    omega

private theorem total_lower {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ x, List.Mem x xs → 1 ≤ f x) : xs.length ≤ tally xs f := by
  induction xs with
  | nil => change 0 ≤ 0; decide
  | cons a tail ih =>
    have head := h a (List.Mem.head _)
    have rest := ih (fun x hx => h x (List.Mem.tail _ hx))
    change tail.length+1 ≤ f a + tally tail f
    omega

/-- The 35 triples and 35 quadruples on seven points, in increasing-index vertex order. -/
def triples7 : List Nat := [7, 11, 19, 35, 67, 13, 21, 37, 69, 25, 41, 73, 49, 81, 97, 14, 22, 38, 70, 26, 42, 74, 50, 82, 98, 28, 44, 76, 52, 84, 100, 56, 88, 104, 112]
def quadruples7 : List Nat := [15, 23, 39, 71, 27, 43, 75, 51, 83, 99, 29, 45, 77, 53, 85, 101, 57, 89, 105, 113, 30, 46, 78, 54, 86, 102, 58, 90, 106, 114, 60, 92, 108, 116, 120]

def incident (p q : Nat) : Nat := if Nat.land p q = p then 1 else 0

private def rowsSafe : List Nat → Bool
  | [] => true
  | p :: more => decide (tally quadruples7 (incident p) ≤ 4) && rowsSafe more

private theorem small_rows : rowsSafe triples7 = true := by decide

private theorem small_row_of_mem (xs : List Nat) (h : rowsSafe xs = true) (p : Nat)
    (hp : List.Mem p xs) : tally quadruples7 (incident p) ≤ 4 := by
  induction xs with
  | nil => cases hp
  | cons x more ih =>
    change (decide (tally quadruples7 (incident x) ≤ 4) && rowsSafe more) = true at h
    have hc := Bool.and_eq_true_iff.mp h
    cases hp with
    | head => exact of_decide_eq_true hc.1
    | tail _ hm => exact ih hc.2 hm

/-- Any seven fork triples leave a quadruple uncovered. -/
theorem seven_forks_do_not_cover (ps : List Nat) (slots : ps.length ≤ 7)
    (valid : ∀ p, List.Mem p ps → List.Mem p triples7)
    (cover : ∀ q, List.Mem q quadruples7 → 1 ≤ tally ps (fun p => incident p q)) : False := by
  have lo := total_lower quadruples7 (fun q => tally ps (fun p => incident p q)) cover
  have hi := total_upper ps (fun p => tally quadruples7 (incident p)) 4
    (fun p hp => small_row_of_mem triples7 small_rows p (valid p hp))
  have sw := sum_swap ps quadruples7 incident
  have n : quadruples7.length = 35 := by decide
  omega

end FleetHelpers.HoleMatching

#print axioms FleetHelpers.HoleMatching.excludes_twenty_eight
#print axioms FleetHelpers.HoleMatching.transversal_degree
#print axioms FleetHelpers.HoleMatching.impossible_transversal

#print axioms FleetHelpers.HoleMatching.seven_forks_do_not_cover

#print axioms FleetHelpers.HoleMatching.unique_unit
#print axioms FleetHelpers.HoleMatching.matching_contradiction
