import Init

namespace Fleet687.Exact59

abbrev Profile := List (Nat × Nat)

def Agrees (a : Nat → Nat) (F : Profile) : Prop :=
  ∀ z ∈ F, a z.1 % z.1 = z.2

def primes : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

def CoversFromPrimes (a : Nat → Nat) : Prop :=
  ∀ m : Nat, 1 ≤ m → m ≤ 118 →
    ∃ p : Nat, p ∈ primes ∧ m % p = a p % p

def BlockedFromPrimes (F : Profile) : Prop :=
  ∀ a : Nat → Nat, Agrees a F → ¬ CoversFromPrimes a

theorem blockedFromPrimes_of_all_residues (F : Profile) (p : Nat) (hp : 0 < p)
    (children : ∀ r : Fin p, BlockedFromPrimes ((p, r.val) :: F)) : BlockedFromPrimes F := by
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
def LeafOK (F samples caps : Profile) : Bool :=
  decide (
    (∀ s ∈ samples, (1 ≤ s.1 ∧ s.1 ≤ 118) ∧
        ∀ z ∈ F, s.1 % z.1 ≠ z.2) ∧
    (∀ p ∈ primes, (∃ z ∈ F, z.1 = p) ∨ (∃ c ∈ caps, c.1 = p)) ∧
    (∀ c ∈ caps, 0 < c.1 ∧ ∀ r ∈ List.range c.1, rowMass samples c.1 r ≤ c.2) ∧
    total caps Prod.snd < total samples Prod.snd)

theorem blockedFromPrimes_of_leaf (F samples caps : Profile) (ok : LeafOK F samples caps = true) :
    BlockedFromPrimes F := by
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

end Fleet687.Exact59

#print axioms Fleet687.Exact59.blockedFromPrimes_of_leaf
#print axioms Fleet687.Exact59.blockedFromPrimes_of_all_residues
