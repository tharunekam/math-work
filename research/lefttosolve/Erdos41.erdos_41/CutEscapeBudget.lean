module
prelude
public import Init.Data.List.Pairwise
public import Init.Data.List.Lemmas
public import Init.Omega
public import Init.RCases

@[expose] public section
namespace Erdos41.CutEscapeBudget

abbrev Bin := Nat × Nat

def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => f x + total f xs

def count {α : Type} (p : α → Bool) := total (fun x => if p x then 1 else 0)

def above (r : Nat) (row : List Nat) := count (fun x => decide (r<x)) row

def inBin (b : Bin) (x : Nat) := decide (b.1<x ∧ x≤b.2)

def separated (l r : Bin) := l.2≤r.1

def score (bins : List Bin) (row : List Nat) := total (fun b : Bin => above b.1 row) bins

private theorem add_total {α : Type} (f g : α → Nat) (xs : List α) :
    total (fun x => f x+g x) xs=total f xs+total g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [total,ih]; omega

private theorem zero_total {α : Type} (xs : List α) : total (fun _ => 0) xs=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [total,ih]

private theorem swap {α β : Type} (f : α → β → Nat) (xs : List α) (ys : List β) :
    total (fun x => total (f x) ys) xs=total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil => exact (zero_total ys).symm
  | cons a xs ih =>
    change total (f a) ys+total (fun x => total (f x) ys) xs =
      total (fun y => f a y+total (fun x => f x y) xs) ys
    rw [ih,add_total]

theorem score_by_sites (bins : List Bin) (row : List Nat) :
    score bins row = total (fun x => count (fun b : Bin => decide (b.1<x)) bins) row := by
  exact swap (fun b x => if decide (b.1<x) then 1 else 0) bins row

private theorem count_le_length {α : Type} (p : α → Bool) (xs : List α) :
    count p xs≤xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    change (if p a then 1 else 0)+count p xs≤xs.length+1
    split <;> omega

private theorem count_zero {α : Type} (p : α → Bool) (xs : List α)
    (no : ∀x∈xs,p x=false) : count p xs=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h := no a (.head _)
    have t := ih (fun x hx => no x (.tail _ hx))
    change (if p a then 1 else 0)+count p xs=0
    simp [h,t]

private theorem count_pos {α : Type} (p : α → Bool) (xs : List α)
    (yes : ∃x,x∈xs ∧ p x=true) : 0<count p xs := by
  induction xs with
  | nil => simp at yes
  | cons a xs ih =>
    obtain ⟨x,hx,hit⟩ := yes
    rcases List.mem_cons.mp hx with eq|inside
    · subst x
      change 0<(if p a then 1 else 0)+count p xs
      simp [hit]
      omega
    · have positive := ih ⟨x,inside,hit⟩
      change 0<(if p a then 1 else 0)+count p xs
      omega

private theorem one_bin (x : Nat) (bins : List Bin) (disj : bins.Pairwise separated) :
    count (fun b => inBin b x) bins≤1 := by
  induction bins with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp disj
    have next := ih tail
    change (if inBin b x then 1 else 0)+count (fun c => inBin c x) bs≤1
    rcases Decidable.em (inBin b x=true) with here|here
    · have hx : b.1<x ∧ x≤b.2 := of_decide_eq_true here
      have zero := count_zero (fun c => inBin c x) bs (by
        intro c hc
        have sep : b.2≤c.1 := head c hc
        have no : ¬(c.1<x ∧ x≤c.2) := by omega
        simp [inBin,no])
      simp [here,zero]
    · simpa [here] using next

private theorem ones_le {α : Type} (f : α → Nat) (xs : List α)
    (h : ∀x∈xs,f x≤1) : total f xs≤xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    have f₁ := h a (.head _)
    have tail := ih (fun x hx => h x (.tail _ hx))
    change f a+total f xs≤xs.length+1
    omega

private theorem charge (bins : List Bin) (row : List Nat) (disj : bins.Pairwise separated) :
    total (fun b => count (inBin b) row) bins≤row.length := by
  change total (fun b => total (fun x => if inBin b x then 1 else 0) row) bins≤row.length
  rw [swap]
  exact ones_le _ row (fun x _ => one_bin x bins disj)

private theorem sum_bound {α : Type} (f g h : α → Nat) (k : Nat) (xs : List α)
    (bound : ∀x∈xs,f x≤g x+k*h x) : total f xs≤total g xs+k*total h xs := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have ha := bound a (.head _)
    have tail := ih (fun x hx => bound x (.tail _ hx))
    simp only [total,Nat.mul_add]
    omega

/-- Each unequal cut requires a vertex in its own disjoint next bin. -/
theorem budget (bins : List Bin) (l r : List Nat) (disj : bins.Pairwise separated)
    (paid : ∀b∈bins,above b.1 l≠above b.1 r →
      ∃x,x∈l++r ∧ inBin b x=true) :
    score bins l≤score bins r+l.length*(l.length+r.length) := by
  let costs (b : Bin) := count (inBin b) (l++r)
  have point (b : Bin) (hb : b∈bins) : above b.1 l≤above b.1 r+l.length*costs b := by
    rcases Decidable.em (above b.1 l=above b.1 r) with eq|eq
    · omega
    · have positive : 0<costs b := count_pos _ _ (paid b hb eq)
      have cap := count_le_length (fun x => decide (b.1<x)) l
      change above b.1 l≤l.length at cap
      have mul : l.length≤l.length*costs b := by
        have h := Nat.mul_le_mul_left l.length (show 1≤costs b from positive)
        simpa using h
      omega
  have summed := sum_bound (fun b : Bin => above b.1 l) (fun b : Bin => above b.1 r)
    costs l.length bins point
  have used := charge bins (l++r) disj
  have cap : total costs bins≤l.length+r.length := by simpa [costs] using used
  exact Nat.le_trans summed (Nat.add_le_add_left (Nat.mul_le_mul_left l.length cap) _)

theorem four (bins : List Bin) (l r : List Nat) (hl : l.length=4) (hr : r.length=4)
    (disj : bins.Pairwise separated) (paid : ∀b∈bins,above b.1 l≠above b.1 r →
      ∃x,x∈l++r ∧ inBin b x=true) :
    score bins l≤score bins r+32 ∧ score bins r≤score bins l+32 := by
  have forward := budget bins l r disj paid
  have reverse := budget bins r l disj (by
    intro b hb diff
    obtain ⟨x,hx,hit⟩ := paid b hb (Ne.symm diff)
    exact ⟨x,List.mem_append.mpr (List.mem_append.mp hx).symm,hit⟩)
  rw [hl,hr] at forward reverse
  exact ⟨forward,reverse⟩

end Erdos41.CutEscapeBudget
#print axioms Erdos41.CutEscapeBudget.score_by_sites
#print axioms Erdos41.CutEscapeBudget.budget
#print axioms Erdos41.CutEscapeBudget.four
