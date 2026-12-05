prelude
import Init.Data.List.Nat.Range
import Init.Data.Nat.Div.Lemmas
import Init.Omega

namespace Fleet687.Weighted

abbrev Profile := List (Nat × Nat)

def Agrees (a : Nat → Nat) (F : Profile) : Prop :=
  ∀ z ∈ F, a z.1 % z.1 = z.2

/-- The histogram depth controls speed. Even a table with collisions gives
a sound upper bound because all site weights are nonnegative. -/
structure Spec where
  primes : List Nat
  length : Nat
  depth : Nat

def CoversFromPrimes (spec : Spec) (a : Nat → Nat) : Prop :=
  ∀ m : Nat, 1 ≤ m → m ≤ spec.length →
    ∃ p : Nat, p ∈ spec.primes ∧ m % p = a p % p

def BlockedFromPrimes (spec : Spec) (F : Profile) : Prop :=
  ∀ a : Nat → Nat, Agrees a F → ¬ CoversFromPrimes spec a

theorem blockedFromPrimes_of_all_residues {spec : Spec} (F : Profile) (p : Nat) (hp : 0 < p)
    (children : ∀ r : Fin p, BlockedFromPrimes spec ((p, r.val) :: F)) : BlockedFromPrimes spec F := by
  intro a ha
  apply children ⟨a p % p, Nat.mod_lt _ hp⟩ a
  intro z hz
  rcases List.mem_cons.mp hz with h | h
  · subst z
    rfl
  · exact ha z h

private def total {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: tail => f x + total tail f

private theorem total_mono {α : Type} (xs : List α) (f g : α → Nat)
    (le : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x tail ih =>
    exact Nat.add_le_add (le x (List.mem_cons_self ..))
      (ih (fun y hy => le y (List.mem_cons_of_mem x hy)))

private theorem member_le_total {α : Type} (xs : List α) (f : α → Nat)
    (x : α) (hx : x ∈ xs) : f x ≤ total xs f := by
  induction xs with
  | nil => simp at hx
  | cons y tail ih =>
    rcases List.mem_cons.mp hx with e | e
    · subst y
      exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih e) (Nat.le_add_left _ _)

private theorem total_zero {α : Type} (xs : List α) :
    total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x tail ih => simp [total, ih]

private theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    simp only [total, ih]
    omega

private theorem total_swap {α β : Type} (xs : List α) (ys : List β)
    (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (total_zero ys).symm
  | cons x tail ih =>
    simp only [total, total_add, ih]

private def rowMass (samples : Profile) (p r : Nat) : Nat :=
  total samples (fun s => if s.1 % p = r then s.2 else 0)

/-- Samples record (site, weight), caps record (modulus, upper bound).
The caller supplies the upper bounds and this test recomputes all residue masses. -/
def LeafOK (spec : Spec) (F samples caps : Profile) : Bool :=
  decide (
    (∀ s ∈ samples, (1 ≤ s.1 ∧ s.1 ≤ spec.length) ∧
        ∀ z ∈ F, s.1 % z.1 ≠ z.2) ∧
    (∀ p ∈ spec.primes, (∃ z ∈ F, z.1 = p) ∨ (∃ c ∈ caps, c.1 = p)) ∧
    (∀ c ∈ caps, 0 < c.1 ∧ ∀ r ∈ List.range c.1, rowMass samples c.1 r ≤ c.2) ∧
    total caps Prod.snd < total samples Prod.snd)

theorem blockedFromPrimes_of_leaf {spec : Spec} (F samples caps : Profile) (ok : LeafOK spec F samples caps = true) :
    BlockedFromPrimes spec F := by
  obtain ⟨sites, partition, bounds, gap⟩ := of_decide_eq_true ok
  intro a agrees cover
  let hit (s c : Nat × Nat) := if s.1 % c.1 = a c.1 % c.1 then s.2 else 0
  have charged : total samples Prod.snd ≤ total samples (fun s => total caps (hit s)) := by
    apply total_mono
    intro s hs
    obtain ⟨inside, misses⟩ := sites s hs
    obtain ⟨p, mem, selected⟩ := cover s.1 inside.1 inside.2
    rcases partition p mem with ⟨z, hz, he⟩ | ⟨c, hc, he⟩
    · have choose : s.1 % z.1 = a z.1 % z.1 := by simpa only [he] using selected
      exact False.elim ((misses z hz) (choose.trans (agrees z hz)))
    · have choose : s.1 % c.1 = a c.1 % c.1 := by simpa only [he] using selected
      have one := member_le_total caps (hit s) c hc
      simpa [hit, choose] using one
  have under : total caps (fun c => total samples (fun s => hit s c)) ≤ total caps Prod.snd := by
    apply total_mono
    intro c hc
    obtain ⟨pos, rows⟩ := bounds c hc
    exact rows (a c.1 % c.1) (List.mem_range.mpr (Nat.mod_lt _ pos))
  rw [total_swap] at charged
  exact (Nat.not_lt_of_ge (Nat.le_trans charged under)) gap

inductive BucketTable
  | leaf (weight : Nat)
  | fork (lo hi : BucketTable)

namespace BucketTable

def empty : Nat → BucketTable
  | 0 => .leaf 0
  | d + 1 => let prior := empty d; .fork prior prior

def get : BucketTable → Nat → Nat
  | .leaf v, _ => v
  | .fork lo hi, i => if i % 2 = 0 then lo.get (i/2) else hi.get (i/2)

def add : BucketTable → Nat → Nat → BucketTable
  | .leaf v, _, w => .leaf (w + v)
  | .fork lo hi, i, w =>
    if i % 2 = 0 then .fork (lo.add (i/2) w) hi else .fork lo (hi.add (i/2) w)

theorem get_add_self (t : BucketTable) (i w : Nat) :
    (t.add i w).get i = w + t.get i := by
  induction t generalizing i with
  | leaf => rfl
  | fork lo hi l r =>
    by_cases h : i % 2 = 0 <;> simp [add, get, h, l, r]

theorem get_le_add (t : BucketTable) (i j w : Nat) :
    t.get i ≤ (t.add j w).get i := by
  induction t generalizing i j with
  | leaf => exact Nat.le_add_left ..
  | fork lo hi l r =>
    by_cases a : i % 2 = 0 <;> by_cases b : j % 2 = 0 <;> simp [add, get, a, b, l, r]

def bounded : BucketTable → Nat → Bool
  | .leaf w, c => decide (w ≤ c)
  | .fork lo hi, c => lo.bounded c && hi.bounded c

theorem get_le_bound (t : BucketTable) (c : Nat) (h : t.bounded c = true) (i : Nat) :
    t.get i ≤ c := by
  induction t generalizing i with
  | leaf w => exact of_decide_eq_true h
  | fork lo hi l r =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    by_cases a : i % 2 = 0
    · simpa [get, a] using l hl (i/2)
    · simpa [get, a] using r hr (i/2)

end BucketTable

def histogram (depth p : Nat) : Profile → BucketTable
  | [] => BucketTable.empty depth
  | s :: ss => (histogram depth p ss).add (s.1 % p) s.2

private theorem rowMass_le_histogram (depth p r : Nat) (ss : Profile) :
    rowMass ss p r ≤ (histogram depth p ss).get r := by
  induction ss with
  | nil => exact Nat.zero_le _
  | cons s ss ih =>
    by_cases e : s.1 % p = r
    · simpa [rowMass, total, histogram, e, BucketTable.get_add_self] using Nat.add_le_add_left ih s.2
    · simp only [rowMass, total, if_neg e, Nat.zero_add, histogram]
      exact Nat.le_trans ih (BucketTable.get_le_add _ _ _ _)

def BucketOK (spec : Spec) (F samples caps : Profile) : Bool :=
  decide (
    (∀ s ∈ samples, (1 ≤ s.1 ∧ s.1 ≤ spec.length) ∧
        ∀ z ∈ F, s.1 % z.1 ≠ z.2) ∧
    (∀ p ∈ spec.primes, (∃ z ∈ F, z.1 = p) ∨ (∃ c ∈ caps, c.1 = p)) ∧
    (∀ c ∈ caps, 0 < c.1 ∧ (histogram spec.depth c.1 samples).bounded c.2 = true) ∧
    total caps Prod.snd < total samples Prod.snd)

theorem leafOK_of_bucketOK {spec : Spec} (F samples caps : Profile) (h : BucketOK spec F samples caps = true) :
    LeafOK spec F samples caps = true := by
  obtain ⟨sites, partition, rows, gap⟩ := of_decide_eq_true h
  apply decide_eq_true
  refine ⟨sites, partition, ?_, gap⟩
  intro c hc
  obtain ⟨hp, hB⟩ := rows c hc
  exact ⟨hp, fun r _ => Nat.le_trans (rowMass_le_histogram _ _ _ _) (BucketTable.get_le_bound _ _ hB r)⟩

end Fleet687.Weighted
#print axioms Fleet687.Weighted.leafOK_of_bucketOK
#print axioms Fleet687.Weighted.blockedFromPrimes_of_leaf
#print axioms Fleet687.Weighted.blockedFromPrimes_of_all_residues
