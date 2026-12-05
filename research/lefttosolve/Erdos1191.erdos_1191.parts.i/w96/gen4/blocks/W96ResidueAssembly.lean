import W96ResidueCertificate

/-! Finite coverage and balanced assembly of separately checked gap residues. -/

namespace W96ResidueCertificate

def covers (m : ℕ) (bucket : ℕ → List ℕ) (marks : List ℕ) : Bool :=
  marks.all fun x => (bucket (x % m)).contains x

theorem cover_of_check {m : ℕ} {bucket : ℕ → List ℕ} {marks : List ℕ}
    (h : covers m bucket marks = true) : ∀ x ∈ marks, x ∈ bucket (x % m) := by
  intro x hx
  simpa using (List.all_eq_true.mp h x hx)

/-- Half-open bounds allow checked leaves to be assembled without rerunning them. -/
def Interval (P : ℕ → Prop) (lo hi : ℕ) : Prop :=
  ∀ r : ℕ, lo ≤ r → r < hi → P r

theorem single {P : ℕ → Prop} {r : ℕ} (h : P r) : Interval P r (r+1) := by
  intro x hlo hhi
  obtain rfl : x = r := by omega
  exact h

theorem join {P : ℕ → Prop} {lo mid hi : ℕ} (left : Interval P lo mid)
    (right : Interval P mid hi) : Interval P lo hi := by
  intro x hlo hhi
  by_cases middle : x < mid
  · exact left x hlo middle
  · exact right x (Nat.le_of_not_lt middle) hhi

theorem sidon_of_interval {m : ℕ} (hm : 0 < m) (bucket : ℕ → List ℕ)
    (marks : List ℕ) (covered : covers m bucket marks = true)
    (cert : Interval (fun r => check m bucket marks r = true) 0 m) :
    IsSidon {x : ℕ | x ∈ marks} :=
  sidon_of_checks hm bucket marks (cover_of_check covered)
    (fun r => cert r (Nat.zero_le _) r.isLt)

private def sample (r : ℕ) : List ℕ := if r = 0 then [0] else [1,3,7]

example : IsSidon {x : ℕ | x ∈ ([0,1,3,7] : List ℕ)} := by
  apply sidon_of_interval (m := 2) (by decide) sample _ (by decide +kernel)
  exact join (mid := 1) (single (r := 0) (by decide +kernel)) (single (r := 1) (by decide +kernel))

example : check 2 (fun r => if r = 0 then [0,2] else [1]) [0,1,2] 1 = false := by
  decide +kernel

end W96ResidueCertificate
