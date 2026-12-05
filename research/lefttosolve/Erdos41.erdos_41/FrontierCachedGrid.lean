module
prelude
public import FrontierSignedTable

@[expose] public section
namespace Erdos41.FrontierCachedGrid

/-- Twelve materialized bitsets for all degrees required by triple uniqueness. -/
structure Grid where
  a00 : Nat
  a01 : Nat
  a02 : Nat
  a10 : Nat
  a11 : Nat
  a12 : Nat
  a20 : Nat
  a21 : Nat
  a22 : Nat
  a30 : Nat
  a31 : Nat
  a32 : Nat

def get (s : Grid) : Nat → Nat → Nat
  | 0,0 => s.a00
  | 0,1 => s.a01
  | 0,2 => s.a02
  | 1,0 => s.a10
  | 1,1 => s.a11
  | 1,2 => s.a12
  | 2,0 => s.a20
  | 2,1 => s.a21
  | 2,2 => s.a22
  | 3,0 => s.a30
  | 3,1 => s.a31
  | 3,2 => s.a32
  | _,_ => 0

def start : Grid := ⟨1,0,0,0,0,0,0,0,0,0,0,0⟩

/-- Each available negative multiplicity is added first. Shared intermediate
results then add positive multiplicities in increasing order. -/
def step (s : Grid) (p q : Nat) : Grid :=
  let n01 := s.a01 ||| (s.a00 <<< q)
  let n02 := s.a02 ||| (n01 <<< q)
  let n11 := s.a11 ||| (s.a10 <<< q)
  let n12 := s.a12 ||| (n11 <<< q)
  let n21 := s.a21 ||| (s.a20 <<< q)
  let n22 := s.a22 ||| (n21 <<< q)
  let n31 := s.a31 ||| (s.a30 <<< q)
  let n32 := s.a32 ||| (n31 <<< q)
  let z10 := s.a10 ||| (s.a00 <<< p)
  let z11 := n11 ||| (n01 <<< p)
  let z12 := n12 ||| (n02 <<< p)
  let z20 := s.a20 ||| (z10 <<< p)
  let z21 := n21 ||| (z11 <<< p)
  let z22 := n22 ||| (z12 <<< p)
  ⟨s.a00,n01,n02,z10,z11,z12,z20,z21,z22,
    s.a30 ||| (z20 <<< p),n31 ||| (z21 <<< p),n32 ||| (z22 <<< p)⟩

private theorem step_get (s : Grid) (p q i j : Nat) (hi : i≤3) (hj : j≤2) :
    get (step s p q) i j=FrontierCoefficients.insertPair (get s) p q i j := by
  have ip : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  have jp : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases ip with rfl|rfl|rfl|rfl <;> rcases jp with rfl|rfl|rfl <;> rfl

private theorem insert_congr (u v : Nat → Nat) (w n : Nat) (h : ∀k, k≤n → u k=v k) :
    FrontierCoefficients.insert u w n=FrontierCoefficients.insert v w n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih =>
    simp only [FrontierCoefficients.insert,h _ (Nat.le_refl _),ih (fun k hk => h k (by omega))]

def Matches (s : Grid) (cap : Nat) (r : List Nat) :=
  ∀ i j, i≤3 → j≤2 → get s i j=FrontierSignedTable.table cap r i j

theorem start_matches (cap : Nat) : Matches start cap [] := by
  intro i j hi hj
  have ip : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  have jp : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases ip with rfl|rfl|rfl|rfl <;> rcases jp with rfl|rfl|rfl <;> rfl

theorem step_matches (s : Grid) (cap x : Nat) (r : List Nat) (h : Matches s cap r) :
    Matches (step s x (cap-x)) cap (x::r) := by
  intro i j hi hj
  rw [step_get s x (cap-x) i j hi hj,FrontierSignedTable.table]
  apply insert_congr
  intro a ha
  apply insert_congr
  intro b hb
  exact h a b (by omega) (by omega)

def build (cap : Nat) : List Nat → Grid
  | [] => start
  | x::r => step (build cap r) x (cap-x)

theorem build_matches (cap : Nat) (r : List Nat) : Matches (build cap r) cap r := by
  induction r with
  | nil => exact start_matches cap
  | cons x r ih => exact step_matches _ cap x r ih

end Erdos41.FrontierCachedGrid
#print axioms Erdos41.FrontierCachedGrid.step_matches
#print axioms Erdos41.FrontierCachedGrid.build_matches
