import Init

/-! Counting the two orientations through a finite list preserved by a
permutation, followed by the general bounded-child calculation. -/

namespace CayleyGrowth.DirectionalOccupancy

def total {α : Type} (weight : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => weight x + total weight xs

private theorem sum_add {α : Type} (u v : α → Nat) (xs : List α) :
    total (fun x => u x+v x) xs = total u xs + total v xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,ih]
    omega

private theorem sum_le {α : Type} (u v : α → Nat) (xs : List α)
    (h : ∀ x, u x ≤ v x) : total u xs ≤ total v xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem sum_map {α : Type} (u : α → Nat) (a : α → α) (xs : List α) :
    total u (xs.map a) = total (fun x => u (a x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,ih]

private theorem sum_perm {α : Type} (u : α → Nat) {xs ys : List α}
    (h : xs.Perm ys) : total u xs = total u ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [total,ih]
  | swap x y s => simp only [total,Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

def ind (P : Prop) [Decidable P] : Nat := if P then 1 else 0

def outflow (u v d : Nat) := ind (d≤u ∧ ¬d≤v)
def inflow (u v d : Nat) := ind (¬d≤u ∧ d≤v)

private theorem local_flow (u v d : Nat) :
    outflow u v d + ind (d≤v) = inflow u v d + ind (d≤u) := by
  by_cases hu : d≤u <;> by_cases hv : d≤v <;> simp [outflow,inflow,ind,hu,hv]

theorem crossing_balance {α : Type} (xs : List α) (height : α → Nat)
    (a : α → α) (perm : (xs.map a).Perm xs) (d : Nat) :
    total (fun x => outflow (height x) (height (a x)) d) xs =
    total (fun x => inflow (height x) (height (a x)) d) xs := by
  let w := fun x => ind (d≤height x)
  have inv : total (fun x => w (a x)) xs = total w xs := by
    rw [←sum_map]
    exact sum_perm w perm
  have h := congrArg (fun g => total g xs) (funext (fun x =>
    local_flow (height x) (height (a x)) d))
  change total (fun x => outflow (height x) (height (a x)) d+w (a x)) xs =
    total (fun x => inflow (height x) (height (a x)) d+w x) xs at h
  rw [sum_add,sum_add,inv] at h
  omega

private theorem disjoint_at_middle (u v d : Nat) (h : u≤v+1) (j : v≤u+1) :
    inflow u v (d+1) + outflow u v d ≤ ind (u=d) := by
  by_cases up : ¬d+1≤u ∧ d+1≤v
  · have me : u=d := by omega
    have no : ¬(d≤u ∧ ¬d≤v) := by omega
    simp [inflow,outflow,ind,up,no,me] at * <;> omega
  · by_cases down : d≤u ∧ ¬d≤v
    · have me : u=d := by omega
      simp [inflow,outflow,ind,up,down,me] at * <;> omega
    · simp [inflow,outflow,ind,up,down]

theorem neighboring_exits {α : Type} (xs : List α) (height : α → Nat)
    (a : α → α) (perm : (xs.map a).Perm xs) (d : Nat)
    (step : ∀ x, height x ≤ height (a x)+1 ∧ height (a x) ≤ height x+1) :
    total (fun x => outflow (height x) (height (a x)) (d+1)) xs +
      total (fun x => outflow (height x) (height (a x)) d) xs ≤
      total (fun x => ind (height x=d)) xs := by
  rw [crossing_balance xs height a perm (d+1),←sum_add]
  exact sum_le _ _ xs (fun x => disjoint_at_middle _ _ d (step x).1 (step x).2)

private theorem flatten_bound {α : Type} (children : List (List α)) (k : Nat)
    (cap : ∀ l ∈ children, l.length ≤ k) : children.flatten.length ≤ k*children.length := by
  induction children with
  | nil => simp
  | cons l ls ih =>
    have hl := cap l (by simp)
    have hr := ih (fun w hw => cap w (by simp [hw]))
    change (l ++ ls.flatten).length ≤ k*(ls.length+1)
    rw [List.length_append,Nat.mul_succ,Nat.add_comm (k*ls.length) k]
    exact Nat.add_le_add hl hr

theorem parent_bound {α : Type} (children : List (List α)) (selected : List α)
    (covered : selected.Sublist children.flatten) (k : Nat)
    (cap : ∀ l ∈ children, l.length ≤ k) : selected.length ≤ k*children.length :=
  Nat.le_trans covered.length_le (flatten_bound children k cap)

theorem signed_occupancy {c b p : Nat} (children : c ≤ 3*b)
    (crossing : c+b ≤ p) : 4*c ≤ 3*p := by omega

theorem projective_occupancy {c b p : Nat} (children : c ≤ 2*b)
    (crossing : c+b ≤ p) : 3*c ≤ 2*p := by omega

theorem terminal_horizontal {f c e p : Nat} (partition : c+e=f)
    (occupancy : 4*c≤3*p) (nondecrease : p≤f) : f≤4*e := by omega

end CayleyGrowth.DirectionalOccupancy

#print axioms CayleyGrowth.DirectionalOccupancy.crossing_balance
#print axioms CayleyGrowth.DirectionalOccupancy.neighboring_exits
#print axioms CayleyGrowth.DirectionalOccupancy.parent_bound
#print axioms CayleyGrowth.DirectionalOccupancy.signed_occupancy
#print axioms CayleyGrowth.DirectionalOccupancy.projective_occupancy
#print axioms CayleyGrowth.DirectionalOccupancy.terminal_horizontal
