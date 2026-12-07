import Init

namespace Erdos132.Conductor150.Census

abbrev Matrix := List (List Nat)

def color (m : Matrix) (a b : Nat) : Nat :=
  (m.getD (max a b) []).getD (min a b) 0

def labels (m : Matrix) : List Nat → List Nat
  | [] => []
  | x::xs => xs.map (color m x) ++ labels m xs

def rare (m : Matrix) (sites : List Nat) : Nat :=
  let d := labels m sites
  (d.eraseDups.filter fun c => decide (d.count c ≤ sites.length)).length

abbrev Outcome (m : Matrix) (s : List Nat) : Prop :=
  s.length < 11 ∨
    (s.length = 11 ∧ (labels m s).eraseDups.length = rare m s ∧ (rare m s = 41 ∨ rare m s = 46))

def neighbors (m : Matrix) (i : Nat) (t : List Nat) : List Nat :=
  t.filter (fun j => decide (0 < color m i j))

/-- Choose an arbitrary compatible subconfiguration, in the listed order. -/
inductive Select (m : Matrix) : List Nat → List Nat → List Nat → Prop
  | done (c : List Nat) : Select m c [] c
  | skip (c : List Nat) (i : Nat) (t f : List Nat) :
      Select m c t f → Select m c (i::t) f
  | take (c : List Nat) (i : Nat) (t f : List Nat) :
      Select m (i::c) (neighbors m i t) f → Select m c (i::t) f

theorem size_bound {m : Matrix} {c t f : List Nat} (pick : Select m c t f) :
    f.length ≤ c.length+t.length := by
  induction pick with
  | done c => simp
  | skip c i t f pick ih => simp only [List.length_cons]; omega
  | take c i t f pick ih =>
    have ne : (neighbors m i t).length ≤ t.length := List.length_filter_le _ _
    simp only [List.length_cons] at *
    omega

def check (m : Matrix) : Nat → List Nat → List Nat → Bool
  | 0, c, t => t.isEmpty && decide (Outcome m c)
  | _+1, c, [] => decide (Outcome m c)
  | k+1, c, i::t =>
    if c.length+(i::t).length < 11 then true else
      check m k c t && check m k (i::c) (neighbors m i t)

theorem sound {m : Matrix} {c t f : List Nat} (pick : Select m c t f) :
    ∀ k, t.length ≤ k → check m k c t = true → Outcome m f := by
  induction pick with
  | done c =>
    intro k enough pass
    cases k <;> simpa [check] using pass
  | skip c i t f pick ih =>
    intro k enough pass
    cases k with
    | zero => simp at enough
    | succ k =>
      by_cases small : c.length+(i::t).length < 11
      · exact Or.inl (Nat.lt_of_le_of_lt (size_bound (Select.skip c i t f pick)) small)
      · have both : check m k c t = true ∧ check m k (i::c) (neighbors m i t) = true := by
          simpa only [check,if_neg small,Bool.and_eq_true] using pass
        exact ih k (by simpa using enough) both.1
  | take c i t f pick ih =>
    intro k enough pass
    cases k with
    | zero => simp at enough
    | succ k =>
      by_cases small : c.length+(i::t).length < 11
      · exact Or.inl (Nat.lt_of_le_of_lt (size_bound (Select.take c i t f pick)) small)
      · have both : check m k c t = true ∧ check m k (i::c) (neighbors m i t) = true := by
          simpa only [check,if_neg small,Bool.and_eq_true] using pass
        have ne : (neighbors m i t).length ≤ t.length := List.length_filter_le _ _
        exact ih k (ne.trans (by simpa using enough)) both.2

def candidates (m : Matrix) := (List.range m.length).drop 3
def verify (m : Matrix) := check m (candidates m).length [0,1,2] (candidates m)

theorem checked {m : Matrix} {f : List Nat} (ok : verify m = true)
    (pick : Select m [0,1,2] (candidates m) f) : Outcome m f :=
  sound pick _ (Nat.le_refl _) ok

theorem member {ms : List Matrix} {m : Matrix} {f : List Nat}
    (pass : ms.all verify = true) (hm : m ∈ ms)
    (pick : Select m [0,1,2] (candidates m) f) : Outcome m f :=
  checked (List.all_eq_true.mp pass m hm) pick

end Erdos132.Conductor150.Census
#print axioms Erdos132.Conductor150.Census.size_bound
#print axioms Erdos132.Conductor150.Census.sound
#print axioms Erdos132.Conductor150.Census.checked
#print axioms Erdos132.Conductor150.Census.member
