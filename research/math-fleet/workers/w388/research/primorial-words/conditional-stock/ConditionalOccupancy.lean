prelude
import Init.Classical
import Init.Omega
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas

namespace W388ConditionalStock

/-- Number of ordered selections of r distinct labels from j live labels. -/
def falling (j : Nat) : Nat → Nat
  | 0 => 1
  | r+1 => (j-r)*falling j r

private theorem falling_zero {j r : Nat} (h : j < r) : falling j r = 0 := by
  cases r with
  | zero => omega
  | succ r =>
    have e : j-r = 0 := by omega
    simp only [falling,e,Nat.zero_mul]

private theorem remove_one (j r : Nat) :
    j*falling (j-1) r = (j-r)*falling j r := by
  induction r with
  | zero => simp only [falling,Nat.sub_zero,Nat.mul_one]
  | succ r ih =>
    have e : j-1-r = j-(r+1) := by omega
    simp only [falling,e]
    calc
      j*((j-(r+1))*falling (j-1) r)
          = (j-(r+1))*(j*falling (j-1) r) := Nat.mul_left_comm _ _ _
      _ = (j-(r+1))*((j-r)*falling j r) := congrArg _ ih

/-- d−j choices leave all j sites alive, while j choices delete one distinct site. -/
theorem one_row (j d r : Nat) (cap : j ≤ d) :
    (d-j)*falling j r + j*falling (j-1) r = (d-r)*falling j r := by
  rw [remove_one]
  cases Nat.le_total r j with
  | inl le =>
    have e : (d-j)+(j-r)=d-r := by omega
    rw [← Nat.add_mul,e]
  | inr le =>
    cases Nat.eq_or_lt_of_le le with
    | inl eq =>
      have e : (d-j)+(j-r)=d-r := by omega
      rw [← Nat.add_mul,e]
    | inr lt =>
      simp only [falling_zero lt,Nat.mul_zero,Nat.add_zero]

/-- Sum a terminal statistic over all choices of the independent rows. For a row with
    d permitted classes, the current j sites occupy distinct classes. -/
def sumOverRows (j : Nat) (weight : Nat → Nat) : List Nat → Nat
  | [] => weight j
  | d::ds => (d-j)*sumOverRows j weight ds+j*sumOverRows (j-1) weight ds

def productAfter (r : Nat) : List Nat → Nat
  | [] => 1
  | d::ds => (d-r)*productAfter r ds

/-- Exact integer factorial-moment numerator, for any list of allowed row sizes. -/
theorem factorial_count (rows : List Nat) (n r : Nat) (valid : ∀ d ∈ rows, n ≤ d) :
    sumOverRows n (fun j => falling j r) rows = falling n r*productAfter r rows := by
  induction rows generalizing n with
  | nil => simp only [sumOverRows,productAfter,Nat.mul_one]
  | cons d ds ih =>
    have hd := valid d (List.mem_cons_self ..)
    have cap (x : Nat) (hx : x ∈ ds) : n ≤ x := valid x (List.mem_cons_of_mem d hx)
    have smaller (x : Nat) (hx : x ∈ ds) : n-1 ≤ x := Nat.le_trans (by omega) (cap x hx)
    simp only [sumOverRows,productAfter]
    rw [ih n cap,ih (n-1) smaller]
    calc
      (d-n)*(falling n r*productAfter r ds) + n*(falling (n-1) r*productAfter r ds)
          = ((d-n)*falling n r+n*falling (n-1) r)*productAfter r ds := by
            rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
      _ = ((d-r)*falling n r)*productAfter r ds := congrArg (fun a : Nat => a * productAfter r ds) (one_row n d r hd)
      _ = falling n r*((d-r)*productAfter r ds) := by
        rw [Nat.mul_comm (d-r) (falling n r),Nat.mul_assoc]

#print axioms one_row
#print axioms factorial_count

end W388ConditionalStock
