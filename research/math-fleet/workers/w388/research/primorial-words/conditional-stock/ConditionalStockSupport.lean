prelude
import ConditionalOccupancy

namespace W388ConditionalStock

/-- Integer weight of the histories with no unmarked survivors. -/
def emptyHistories (n : Nat) (rows : List Nat) : Nat :=
  sumOverRows n (fun j => if j=0 then 1 else 0) rows

private theorem too_few_rows (rows : List Nat) (n : Nat) (short : rows.length<n) :
    emptyHistories n rows=0 := by
  induction rows generalizing n with
  | nil =>
    have ne : n ≠ 0 := by simpa only [List.length_nil] using Nat.ne_of_gt short
    simp only [emptyHistories, sumOverRows, if_neg ne]
  | cons d ds ih =>
    have a := ih n (by simp only [List.length_cons] at short; omega)
    have b := ih (n-1) (by simp only [List.length_cons] at short; omega)
    change (d-n)*emptyHistories n ds + n*emptyHistories (n-1) ds=0
    simp only [a,b,Nat.mul_zero,Nat.add_zero]

private theorem enough_rows (rows : List Nat) (n : Nat) (enough : n≤rows.length)
    (valid : ∀ d ∈ rows, 0<d ∧ n≤d) : 0<emptyHistories n rows := by
  induction rows generalizing n with
  | nil =>
    have eq : n=0 := by simp only [List.length_nil] at enough; omega
    simp only [eq,emptyHistories,sumOverRows,if_pos rfl,Nat.zero_lt_one]
  | cons d ds ih =>
    have hd := (valid d (List.mem_cons_self ..)).1
    have cap (x : Nat) (hx : x∈ds) := valid x (List.mem_cons_of_mem d hx)
    cases n with
    | zero =>
      have happy := ih 0 (Nat.zero_le _) cap
      change 0 < (d-0)*emptyHistories 0 ds+0*emptyHistories (0-1) ds
      simpa only [Nat.sub_zero,Nat.zero_mul,Nat.add_zero] using Nat.mul_pos hd happy
    | succ n =>
      have ne : n ≤ ds.length := by simp only [List.length_cons] at enough; omega
      have valid' (x : Nat) (hx : x∈ds) : 0<x ∧ n≤x :=
        ⟨(cap x hx).1, Nat.le_trans (Nat.le_succ _) (cap x hx).2⟩
      have happy := ih n ne valid'
      have hit := Nat.mul_pos (Nat.succ_pos n) happy
      change 0 < (d-(n+1))*emptyHistories (n+1) ds+(n+1)*emptyHistories (n+1-1) ds
      have e : n+1-1=n := by omega
      rw [e]
      omega

/-- With positive row alphabets in which all n initial sites are distinct, there exists a
    completion deleting them all exactly when there are at least n rows. -/
theorem empty_histories_positive_iff (rows : List Nat) (n : Nat)
    (valid : ∀ d ∈ rows, 0<d ∧ n≤d) : 0<emptyHistories n rows ↔ n≤rows.length := by
  constructor
  · intro yes
    cases Nat.le_total n rows.length with
    | inl le => exact le
    | inr le =>
      cases Nat.eq_or_lt_of_le le with
      | inl eq => omega
      | inr lt =>
        rw [too_few_rows rows n lt] at yes
        omega
  · intro h
    exact enough_rows rows n h valid

#print axioms empty_histories_positive_iff

end W388ConditionalStock
