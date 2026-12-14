import E128Session1a4f.Compact.Certificate

/-
Session sess-20261211-2255-82f0. Ordinary recursive soundness for a complete
binary certificate. Each split is discharged by the real linear order;
neither side is an additional hypothesis of the exported theorem.
This draft has not yet passed the hosted strict Lean gate.
-/

set_option autoImplicit false

namespace E128Session1a4f.Compact

/-- Append the new row after every existing row, matching the exact Fraction
checkers' path order and preserving all existing product and dual indices. -/
def LinearSystem.append {r : ℕ} (s : LinearSystem r) (a : IVec) (b : ℤ) :
    LinearSystem (r + 1) where
  row j := if h : j.val < r then s.row ⟨j.val, h⟩ else a
  beta j := if h : j.val < r then s.beta ⟨j.val, h⟩ else b

theorem LinearSystem.append_holds {r : ℕ} (s : LinearSystem r)
    (a : IVec) (b : ℤ) (w : W) (hs : s.Holds w)
    (ha : 0 ≤ lin (affine40 a b) w) : (s.append a b).Holds w := by
  intro j
  by_cases hj : j.val < r
  · simpa only [LinearSystem.normal, LinearSystem.append, dif_pos hj]
      using hs ⟨j.val, hj⟩
  · simpa only [LinearSystem.normal, LinearSystem.append, dif_neg hj]
      using ha

theorem lin_affine40_neg (a : IVec) (b : ℤ) (w : W) :
    lin (affine40 (fun i => -a i) (-b)) w = -lin (affine40 a b) w := by
  have h : affine40 (fun i => -a i) (-b) = fun i => -(affine40 a b i) := by
    funext i
    unfold affine40
    ring
  rw [h, lin_neg]

inductive ProofTree : ℕ → Type where
  | leaf {r : ℕ} (data : Leaf r) : ProofTree r
  | split {r : ℕ} (normal : IVec) (beta : ℤ)
      (ge le : ProofTree (r + 1)) : ProofTree r

/-- Every leaf must pass the same integer check under exactly its full signed
path. A branch checks both sides; no open or admitted leaf constructor exists. -/
def CheckTree {r : ℕ} (s : LinearSystem r) (g : Graph) (tree : ProofTree r) : Prop :=
  match tree with
  | .leaf data => CheckLeaf s g data
  | .split a b ge le =>
      CheckTree (s.append a b) g ge ∧
        CheckTree (s.append (fun i => -a i) (-b)) g le

def checkTreeDecidable {r : ℕ} (s : LinearSystem r) (g : Graph)
    (tree : ProofTree r) : Decidable (CheckTree s g tree) :=
  match tree with
  | .leaf data => inferInstanceAs (Decidable (CheckLeaf s g data))
  | .split a b ge le =>
      letI : Decidable (CheckTree (s.append a b) g ge) :=
        checkTreeDecidable (s.append a b) g ge
      letI : Decidable (CheckTree (s.append (fun i => -a i) (-b)) g le) :=
        checkTreeDecidable (s.append (fun i => -a i) (-b)) g le
      inferInstanceAs (Decidable
        (CheckTree (s.append a b) g ge ∧
          CheckTree (s.append (fun i => -a i) (-b)) g le))

instance {r : ℕ} (s : LinearSystem r) (g : Graph) (tree : ProofTree r) :
    Decidable (CheckTree s g tree) := checkTreeDecidable s g tree

/-- A complete checked tree yields the original half-weight conclusion using
only the starting system's assumptions. Homogeneous zero mass is retained. -/
theorem tree_sound {r : ℕ} (tree : ProofTree r) :
    ∀ (s : LinearSystem r) (g : Graph), CheckTree s g tree →
      ∀ (w : W), (∀ i, 0 ≤ w i) → s.Holds w → Good g w := by
  induction tree with
  | leaf data =>
      intro s g hc w hw hs
      exact leaf_sound s g data hc w hw hs
  | split a b ge le ihge ihle =>
      intro s g hc w hw hs
      change CheckTree (s.append a b) g ge ∧
        CheckTree (s.append (fun i => -a i) (-b)) g le at hc
      rcases le_total 0 (lin (affine40 a b) w) with hge | hle
      · exact ihge (s.append a b) g hc.1 w hw (s.append_holds a b w hs hge)
      · have hn : 0 ≤ lin (affine40 (fun i => -a i) (-b)) w := by
          rw [lin_affine40_neg]
          exact neg_nonneg.mpr hle
        exact ihle (s.append (fun i => -a i) (-b)) g hc.2 w hw
          (s.append_holds (fun i => -a i) (-b) w hs hn)

end E128Session1a4f.Compact

-- Dimension-14 adaptation by sess-20261214-0603-1a4f.
-- Original compact semantics: sess-20261211-2255-82f0; original donor framework W9061604/W160/W17.
