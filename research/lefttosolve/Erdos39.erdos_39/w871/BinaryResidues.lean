prelude
import ValuationCapacity

namespace Erdos39.BinaryResidues

open Erdos39.ValuationCapacity

/-- Every occupied pair whose positive gap is 2^r times an odd number uses an allowed level. -/
def Allows (flag : Nat → Bool) (P : Nat → Bool) : Prop :=
  ∀ a b r k : Nat, P a = true → P b = true → b = a + 2 ^ r * (2 * k + 1) → flag r = true

def mask : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n+1, f => f 0 :: mask n (fun i => f (i+1))

def asTrie : Nat → (Nat → Bool) → Trie
  | 0, P => .leaf (P 0)
  | n+1, P => .fork (asTrie n (fun i => P (2*i))) (asTrie n (fun i => P (2*i+1)))

def indicator (b : Bool) : Nat := if b then 1 else 0

/-- Count marked integers in the usual half-open interval [0,n). -/
def countBelow : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, P => countBelow n P + indicator (P n)

theorem even_odd_count (n : Nat) (P : Nat → Bool) :
    countBelow (2*n) P = countBelow n (fun i => P (2*i)) + countBelow n (fun i => P (2*i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2*n + 2 from by omega]
    simp only [countBelow]
    omega

theorem count_asTrie (d : Nat) (P : Nat → Bool) :
    marks (asTrie d P) = countBelow (2^d) P := by
  induction d generalizing P with
  | zero =>
    change marks (.leaf (P 0)) = 0 + indicator (P 0)
    cases P 0 <;> rfl
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^d) 2, even_odd_count]
    change marks (asTrie d _) + marks (asTrie d _) = _ + _
    rw [ih, ih]

private theorem positive_mark (d : Nat) (P : Nat → Bool)
    (h : 0 < marks (asTrie d P)) : ∃ i, P i = true := by
  induction d generalizing P with
  | zero =>
    refine ⟨0, ?_⟩
    cases he : P 0 with
    | true => rfl
    | false =>
      change 0 < marks (.leaf (P 0)) at h
      rw [he] at h
      exact False.elim (Nat.not_lt_zero _ h)
  | succ d ih =>
    change 0 < marks (asTrie d (fun i => P (2*i))) +
      marks (asTrie d (fun i => P (2*i+1))) at h
    by_cases hn : 0 < marks (asTrie d (fun i => P (2*i)))
    · obtain ⟨i, hi⟩ := ih _ hn
      exact ⟨2*i, hi⟩
    · obtain ⟨i, hi⟩ := ih (fun i => P (2*i+1)) (by omega)
      exact ⟨2*i+1, hi⟩

private theorem child_allows {flag P} (hm : Allows flag P) (e : Nat) :
    Allows (fun r => flag (r+1)) (fun i => P (2*i+e)) := by
  intro a b r k ha hb he
  apply hm (2*a+e) (2*b+e) (r+1) k ha hb
  rw [Nat.pow_succ, Nat.mul_comm (2^r) 2, Nat.mul_assoc]
  omega

theorem fits_actual {flag P} (hm : Allows flag P) (d : Nat) :
    Fits (mask d flag) (asTrie d P) := by
  induction d generalizing flag P with
  | zero => trivial
  | succ d ih =>
    refine ⟨?_, ih (child_allows hm 1), ?_⟩
    · simpa only [Nat.add_zero] using ih (child_allows hm 0)
    · intro hoff
      by_cases hz : marks (asTrie d (fun i => P (2*i))) = 0
      · exact Or.inl hz
      · right
        apply Decidable.byContradiction
        intro hn
        obtain ⟨i, hi⟩ := positive_mark d (fun i => P (2*i)) (by omega)
        obtain ⟨j, hj⟩ := positive_mark d (fun i => P (2*i+1)) (by omega)
        have hon : flag 0 = true := by
          by_cases hij : i ≤ j
          · apply hm (2*i) (2*j+1) 0 (j-i) hi hj
            simp only [Nat.pow_zero, Nat.one_mul]
            omega
          · apply hm (2*j+1) (2*i) 0 (i-j-1) hj hi
            simp only [Nat.pow_zero, Nat.one_mul]
            omega
        rw [hoff] at hon
        exact Bool.noConfusion hon

theorem count_le_mask_capacity {flag P} (hm : Allows flag P) (d : Nat) :
    countBelow (2^d) P ≤ capacity (mask d flag) := by
  rw [← count_asTrie]
  exact marks_le_capacity _ _ (fits_actual hm d)

/-- A finite family of integer predicates; the masks assigned at depth d are disjoint. -/
inductive Distribution (d : Nat) : List Bool → List (Nat → Bool) → Prop where
  | empty (unused : List Bool) : Distribution d unused []
  | add {flag P rest total Ps} :
    Allows flag P → Distribution d rest Ps → Split (mask d flag) rest total →
      Distribution d total (P :: Ps)

def productCounts (X : Nat) : List (Nat → Bool) → Nat
  | [] => 1
  | P :: Ps => countBelow X P * productCounts X Ps

theorem product_le_integer_capacity {d levels Ps} (h : Distribution d levels Ps) :
    productCounts (2^d) Ps ≤ capacity levels := by
  induction h with
  | empty unused => exact capacity_pos unused
  | add hallow _ hsplit ih =>
    rw [← capacity_split hsplit]
    exact Nat.mul_le_mul (count_le_mask_capacity hallow _) ih

theorem product_le_power {d levels Ps} (hd : levels.length = d) (h : Distribution d levels Ps) :
    productCounts (2^d) Ps ≤ 2^d := by
  have hb := capacity_le_power levels
  rw [hd] at hb
  exact Nat.le_trans (product_le_integer_capacity h) hb

/-- The scale-15-to-29 quota product exceeds the binary capacity of width 2^30. -/
theorem no_actual_scale_29_assignment {levels Ps} (hd : levels.length = 30)
    (h : Distribution 30 levels Ps) (hq : 5898816000 ≤ productCounts (2^30) Ps) : False := by
  have hb := product_le_power hd h
  omega

end Erdos39.BinaryResidues
