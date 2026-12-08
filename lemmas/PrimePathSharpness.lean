import PrimePathBound

/-! Optimality when admissibility excludes just one vertex of the doubling
trajectory. The witness paths are integer paths, with no primality requirement. -/
namespace PrimePathSharpness

open BranchPathGain BranchMultiplierInterval BranchPathTail PrimePathBarrier

private def two : Step := ⟨0, 0⟩
private def four : Step := ⟨1, 0⟩

private def doubles : Nat → List Step
  | 0 => []
  | r + 1 => two :: doubles r

/-- Take h doubling edges, skip the forbidden vertex with a single factor-four
edge, and take r more doubling edges. The forbidden depth is h+1. -/
def bypass : Nat → Nat → List Step
  | 0, r => four :: doubles r
  | h + 1, r => two :: bypass h r

def forbidden (p h : Nat) : Nat := 2^(h+1) * (p - 1) + 1
def capNumerator (p h : Nat) : Nat := 2^(h+1) * (p + 1)

private theorem two_step {p : Nat} (hp : 1 < p) :
    1 < next two p ∧ next two p - 1 = 2 * (p - 1) := by
  change 1 < 2*p-1 ∧ 2*p-1-1 = 2*(p-1)
  omega

private theorem forbidden_shift {p : Nat} (hp : 1 < p) (h : Nat) :
    forbidden p (h+1) = forbidden (next two p) h := by
  simp only [forbidden, (two_step hp).2, Nat.pow_succ 2 (h+1), Nat.mul_assoc]

private theorem doubles_data (r : Nat) {v z : Nat} (hv : 1 < v) (hz : z < v) :
    AllVertices (· ≠ z) v (doubles r) ∧ endpoint v (doubles r) = 2^r * (v-1) + 1 := by
  induction r generalizing v with
  | zero => simpa [doubles, endpoint, AllVertices] using
      (show v ≠ z ∧ v = v-1+1 from ⟨by omega, by omega⟩)
  | succ r ih =>
    have hs := two_step hv
    obtain ⟨ha, he⟩ := ih hs.1 (by omega)
    refine ⟨⟨by omega, ha⟩, ?_⟩
    change endpoint (next two v) (doubles r) = _
    rw [he, hs.2, Nat.pow_succ, Nat.mul_assoc]

private theorem lt_forbidden {p : Nat} (hp : 1 < p) (i : Nat) : p < forbidden p i := by
  have h2 : 2 ≤ 2^(i+1) := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left 1 i)
  have scaled := Nat.mul_le_mul_right (p-1) h2
  unfold forbidden
  omega

/-- Along the bypass every vertex avoids z, and its endpoint is exactly
2^(r+1) z + 1. -/
theorem bypass_vertices (h r : Nat) {p : Nat} (hp : 1 < p) :
    AllVertices (· ≠ forbidden p h) p (bypass h r) ∧
      endpoint p (bypass h r) = 2^(r+1) * forbidden p h + 1 := by
  induction h generalizing p with
  | zero =>
    let q := next four p
    have jump : q = 4*p-1 := rfl
    have z : forbidden p 0 = 2*(p-1)+1 := rfl
    have hq : 1 < q := by omega
    have hdiff : q-1 = 2 * forbidden p 0 := by omega
    obtain ⟨ha, he⟩ := doubles_data r hq (z := forbidden p 0) (by omega)
    refine ⟨⟨(Nat.ne_of_lt (lt_forbidden hp 0)), ha⟩, ?_⟩
    change endpoint q (doubles r) = _
    rw [he, hdiff, Nat.pow_succ, Nat.mul_assoc]
  | succ h ih =>
    have hq := (two_step hp).1
    have inner := ih hq
    rw [forbidden_shift hp h]
    exact ⟨⟨(forbidden_shift hp h) ▸ Nat.ne_of_lt (lt_forbidden hp (h+1)), inner.1⟩, inner.2⟩

/-- The Euler ratio of any positive path is the product of its edge
multipliers times (p+1), divided by its final vertex. -/
theorem euler_telescopes (ss : List Step) {p : Nat} (hp : 1 < p) :
    eulerNumerator p ss * endpoint p ss =
      eulerDenominator p ss * ((p+1) * total ss) := by
  induction ss generalizing p with
  | nil => simp [eulerNumerator,eulerDenominator,endpoint,total,Nat.mul_comm]
  | cons s ss ih =>
    let q := next s p
    have f2 := two_le_factor s
    have scaled := Nat.mul_le_mul_right p f2
    have hq : 1 < q := by change 1 < factor s * p - 1; omega
    have restored : q + 1 = factor s * p := by change factor s * p - 1 + 1 = _; omega
    change ((p+1)*eulerNumerator q ss)*endpoint q ss =
      (p*eulerDenominator q ss)*((p+1)*(total ss*factor s))
    rw [Nat.mul_assoc, ih hq, restored]
    ac_rfl

private theorem doubles_total (r : Nat) : total (doubles r) = 2^r := by
  induction r with
  | zero => rfl
  | succ r ih => change total (doubles r)*2 = _; rw [ih, Nat.pow_succ]

private theorem bypass_total (h r : Nat) : total (bypass h r) = 2^(r+1)*2^(h+1) := by
  induction h with
  | zero =>
    change total (doubles r)*4 = (2^r * 2)*2
    rw [doubles_total, Nat.mul_assoc]
  | succ h ih =>
    change total (bypass h r)*2 = _
    rw [ih, Nat.pow_succ 2 (h+1), Nat.mul_assoc]

/-- With U = 2^(h+1)(p+1), z = 2^(h+1)(p−1)+1, and L = 2^(r+1),
the bypass has Euler ratio LU/(Lz+1). Its gap below U/z is U/[z(Lz+1)]. -/
theorem bypass_ratio (h r : Nat) {p : Nat} (hp : 1 < p) :
    eulerNumerator p (bypass h r) * (2^(r+1)*forbidden p h+1) =
      eulerDenominator p (bypass h r) * (2^(r+1)*capNumerator p h) := by
  have he := euler_telescopes (bypass h r) hp
  rw [(bypass_vertices h r hp).2, bypass_total] at he
  unfold capNumerator
  exact he.trans (by ac_rfl)

/-- Every rational strictly below U/z is exceeded by some path avoiding z.
Together with the strict upper bound this characterizes its exact supremum. -/
theorem cofinal_below_cap (h : Nat) {p a b : Nat} (hp : 1 < p)
    (below : a * forbidden p h < b * capNumerator p h) :
    ∃ ss : List Step, AllVertices (· ≠ forbidden p h) p ss ∧
      a * eulerDenominator p ss < b * eulerNumerator p ss := by
  let ss := bypass h a
  let L := 2^(a+1)
  let z := forbidden p h
  let U := capNumerator p h
  let N := eulerNumerator p ss
  let D := eulerDenominator p ss
  have he : N * (L*z+1) = D * (L*U) := bypass_ratio h a hp
  have pos : 0 < D := euler_den_pos ss hp
  have lower : a < L := Nat.lt_trans (Nat.lt_succ_self a) (Nat.lt_two_pow_self)
  have gap := Nat.mul_le_mul_left L (show a*z+1 ≤ b*U from below)
  have small : a*(L*z+1) < b*(L*U) := by
    calc
      _ = L*(a*z)+a := by rw [Nat.mul_add, Nat.mul_one]; ac_rfl
      _ < L*(a*z)+L := Nat.add_lt_add_left lower _
      _ = L*(a*z+1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ L*(b*U) := gap
      _ = _ := by ac_rfl
  refine ⟨ss, (bypass_vertices h a hp).1, ?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a := L*z+1)
  calc
    _ = D*(a*(L*z+1)) := by ac_rfl
    _ < D*(b*(L*U)) := Nat.mul_lt_mul_of_pos_left small pos
    _ = b*(D*(L*U)) := by ac_rfl
    _ = _ := by rw [← he, Nat.mul_assoc]

end PrimePathSharpness
