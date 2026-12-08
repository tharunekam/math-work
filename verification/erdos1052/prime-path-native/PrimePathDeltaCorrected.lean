import PrimePathBound
import PrimePathExamples
import PrimePathSingleTerminal
section

namespace PrimePathSeedBounds

open BranchPathGain BranchPathTail PrimePathBarrier PrimePathExamples

/-- The first composite on the minimal trajectory bounds the Euler product
of all prime paths from this start, without a restriction on their lengths. -/
theorem prime_path_cap {p : Nat} (hp : PrimeVertex p) (hodd : 2 < p) :
    ∃ k, 0 < k ∧ k ≤ p - 1 ∧ ¬ PrimeVertex (2 ^ k * (p - 1) + 1) ∧
      (∀ i < k, PrimeVertex (2 ^ i * (p - 1) + 1)) ∧
      ∀ ss : List Step, AllVertices PrimeVertex p ss →
        eulerNumerator p ss * (2 ^ k * (p - 1) + 1) <
          eulerDenominator p ss * (2 ^ k * (p + 1)) := by
  obtain ⟨k,hk,hle,hbad,hprior⟩ := first_composite hp hodd
  exact ⟨k,hk,hle,hbad,hprior,fun ss h => PrimePathBound.euler_lt_at_forbidden ss (by omega) h hbad⟩

private theorem certified_divisor_cap {p k d : Nat} (hp : 1 < p) (hd : 1 < d)
    (hlt : d < 2 ^ k * (p - 1) + 1) (hdvd : d ∣ 2 ^ k * (p - 1) + 1)
    (ss : List Step) (hall : AllVertices PrimeVertex p ss) :
    eulerNumerator p ss * (2 ^ k * (p - 1) + 1) <
      eulerDenominator p ss * (2 ^ k * (p + 1)) := by
  apply PrimePathBound.euler_lt_at_forbidden ss hp hall
  intro h
  have := h.2 d hdvd
  omega

/-- Numerator and denominator of a strict cap for each of the seven forced
ordinary primes in the Witeg finite-abundance branch. Each row applies to
one path, independently of what other paths occur. -/
theorem seven_seed_caps {p A B : Nat}
    (row : (p,A,B) ∈ ([(3,16,9),(5,4,3),(7,32,25),(19,32,29),
      (31,128,121),(223,448,445),(607,2432,2425)] : List (Nat × Nat × Nat)))
    (ss : List Step) (hall : AllVertices PrimeVertex p ss) :
    eulerNumerator p ss * B < eulerDenominator p ss * A := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have h := certified_divisor_cap (p := 3) (k := 2) (d := 3) (by decide) (by decide) (by decide) (by decide) ss hall
    change eulerNumerator 3 ss * 9 < eulerDenominator 3 ss * 16 at h
    omega
  · have h := certified_divisor_cap (p := 5) (k := 1) (d := 3) (by decide) (by decide) (by decide) (by decide) ss hall
    change eulerNumerator 5 ss * 9 < eulerDenominator 5 ss * 12 at h
    omega
  · have h := certified_divisor_cap (p := 7) (k := 2) (d := 5) (by decide) (by decide) (by decide) (by decide) ss hall
    change eulerNumerator 7 ss * 25 < eulerDenominator 7 ss * 32 at h
    omega
  · have h := certified_divisor_cap (p := 19) (k := 3) (d := 5) (by decide) (by decide) (by decide) (by decide) ss hall
    change eulerNumerator 19 ss * 145 < eulerDenominator 19 ss * 160 at h
    omega
  · have h := certified_divisor_cap (p := 31) (k := 2) (d := 11) (by decide) (by decide) (by decide) (by decide) ss hall
    change eulerNumerator 31 ss * 121 < eulerDenominator 31 ss * 128 at h
    omega
  · have h := certified_divisor_cap (p := 223) (k := 1) (d := 5) (by decide) (by decide) (by decide) (by decide) ss hall
    change eulerNumerator 223 ss * 445 < eulerDenominator 223 ss * 448 at h
    omega
  · have h := certified_divisor_cap (p := 607) (k := 2) (d := 5) (by decide) (by decide) (by decide) (by decide) ss hall
    change eulerNumerator 607 ss * 2425 < eulerDenominator 607 ss * 2432 at h
    omega

end PrimePathSeedBounds
end


section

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
end


section

/-! A finite residue check at eleven and the odd-divisor obstruction complete
the W154 prime-chain argument for every binary scale exponent L ≥ 3. -/

namespace PrimePathAllExponents

open BranchPathGain BranchPathTail PrimePathBarrier PrimePathCyclotomic PrimePathSingleTerminal

private def smallIndex (l : Nat) : Nat := if l = 4 then 2 else if l = 6 then 1 else 0
private def smallFactor (l : Nat) : Nat :=
  if l = 4 ∨ l = 6 then 11 else if l = 8 then 7 else if l = 10 then 23 else 3

private theorem small_table : ∀ j : Fin 11, 3 ≤ j.val →
    let k := smallIndex j.val
    let d := smallFactor j.val
    let X := 2 ^ j.val
    let v := 2 ^ (k + 1) * (X - 1) + 1
    k + 1 ≤ j.val ∧ 1 < d ∧ d < v ∧ d ∣ v := by decide

/-- Relative depth, counted from the first vertex p = 2X-1. -/
private def depth11 (r : Nat) : Nat :=
  match r with
  | 1 => 4 | 2 => 6 | 3 => 7 | 4 => 2 | 5 => 8
  | 6 => 1 | 7 => 5 | 8 => 3 | _ => 0

private theorem residue_table : ∀ r : Fin 10, 0 < r.val →
    depth11 r.val + 1 ≤ 10 ∧
    (2 ^ (depth11 r.val + 1) * ((2 ^ r.val + 10) % 11) + 1) % 11 = 0 := by decide

private theorem residue_period (L : Nat) : 2 ^ L % 11 = 2 ^ (L % 10) % 11 := by
  conv => lhs; rw [← Nat.mod_add_div L 10, Nat.pow_add, Nat.pow_mul, Nat.mul_mod,
    Nat.pow_mod (2 ^ 10) (L / 10) 11]
  simp [show 2 ^ 10 % 11 = 1 by decide]

/-- No finite path of prime vertices from 2X−1 supplies the required
cyclotomic product for X=2^L, L≥3 and q≥3. Only absence of proper
divisors of the vertices is used. -/
theorem all_exponents {L q : Nat} (ss : List Step) (hL : 3 ≤ L) (hq : 3 ≤ q)
    (hall : AllVertices NoProperDivisor (2 * 2 ^ L - 1) ss) :
    let X := 2 ^ L
    eulerNumerator (2 * X - 1) ss * (X ^ q + 1) <
      eulerDenominator (2 * X - 1) ss * ((X + 1) * X ^ (q - 1)) := by
  let X := 2 ^ L
  have hX : 1 < X := Nat.one_lt_two_pow (by omega : L ≠ 0)
  by_cases small : L < 11
  · obtain ⟨hk,hd,hl,hm⟩ := small_table ⟨L,small⟩ hL
    exact ratio_lt_of_forbidden ss hX (Nat.pow_le_pow_right (by decide) hk) hq hall
      (fun h => h _ hd hl hm)
  by_cases period : L % 10 = 0
  · let D := L / 5
    have split : D * 5 = L := by dsimp [D]; omega
    have hD : 0 < D := by dsimp [D]; omega
    have premise : AllVertices NoProperDivisor (2 * 2 ^ (D * 5) - 1) ss := by
      simpa only [split] using hall
    simpa only [split] using
      (odd_part_excludes_path (D := D) (s := 5) ss hD (by decide) (by decide) hq premise)
  let r : Fin 10 := ⟨L % 10, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hk,hm⟩ := residue_table r (by dsimp [r]; omega)
  let u := 2 ^ (depth11 r.val + 1)
  have hxmod : (X - 1) % 11 = (2 ^ r.val + 10) % 11 := by
    have he : X % 11 = (2 ^ r.val) % 11 := residue_period L
    omega
  have div : 11 ∣ u * (X - 1) + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    change (u * (X - 1) + 1) % 11 = 0
    let a := (2 ^ r.val + 10) % 11
    have reduced : (u * (X - 1)) % 11 = (u * a) % 11 := by
      calc
        _ = (u % 11 * ((X - 1) % 11)) % 11 := Nat.mul_mod _ _ _
        _ = (u % 11 * (a % 11)) % 11 := by rw [hxmod]; simp [a]
        _ = _ := (Nat.mul_mod _ _ _).symm
    calc
      _ = (((u * (X - 1)) % 11) + (1 % 11)) % 11 := Nat.add_mod _ _ _
      _ = (((u * a) % 11) + (1 % 11)) % 11 := by rw [reduced]
      _ = (u * a + 1) % 11 := (Nat.add_mod _ _ _).symm
      _ = 0 := hm
  have low : 2 ^ 11 ≤ X := Nat.pow_le_pow_right (by decide) (by omega)
  have hu : 1 ≤ u := Nat.two_pow_pos _
  have grow := Nat.mul_le_mul_right (X - 1) hu
  rw [Nat.one_mul] at grow
  have gt : 11 < u * (X - 1) + 1 := by omega
  exact ratio_lt_of_forbidden ss hX (Nat.pow_le_pow_right (by decide) (by omega : depth11 r.val + 1 ≤ L))
    hq hall (fun h => h 11 (by decide) gt div)

end PrimePathAllExponents
end


section

/-! At X=4 the one-edge path 7,13 attains the third cyclotomic ratio.
To bound longer paths, the only prefix requiring examination beyond 13
is 7,13,103. The bounds allow every even edge multiplier. -/
namespace PrimePathFour

open BranchPathGain BranchPathTail BranchMultiplierInterval PrimePathBarrier PrimePathCyclotomic

private theorem start_admissible {p : Nat} {ss : List Step}
    (h : AllVertices NoProperDivisor p ss) : NoProperDivisor p := by
  cases ss with
  | nil => exact h
  | cons s ss => exact h.1

private theorem successor_form (s : Step) (p : Nat) :
    ∃ m : Nat, 0 < m ∧ next s p = 2 * m * p - 1 := by
  refine ⟨2 ^ s.jump * (s.sideExcess + 1), Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _), ?_⟩
  simp only [next, multiplier, Nat.pow_succ]
  rw [show 2 ^ s.jump * 2 * (s.sideExcess + 1) = 2 * (2 ^ s.jump * (s.sideExcess + 1)) by ac_rfl]

private theorem exclude {p a : Nat} (h : NoProperDivisor p) (d : Nat) (h₁ : 1 < d)
    (h₂ : d < a) (h₃ : d ∣ a) : p ≠ a := by
  rintro rfl; exact h d h₁ h₂ h₃

private theorem from_thirteen (s : Step) (h : NoProperDivisor (next s 13)) :
    next s 13 = 103 ∨ 155 ≤ next s 13 := by
  have h25 := exclude (a := 25) h 5 (by decide) (by decide) (by decide)
  have h51 := exclude (a := 51) h 3 (by decide) (by decide) (by decide)
  have h77 := exclude (a := 77) h 7 (by decide) (by decide) (by decide)
  have h129 := exclude (a := 129) h 3 (by decide) (by decide) (by decide)
  obtain ⟨m, hm, he⟩ := successor_form s 13
  omega

private theorem from_103 (s : Step) (h : NoProperDivisor (next s 103)) : 617 ≤ next s 103 := by
  have h205 := exclude (a := 205) h 5 (by decide) (by decide) (by decide)
  have h411 := exclude (a := 411) h 3 (by decide) (by decide) (by decide)
  obtain ⟨m, hm, he⟩ := successor_form s 103
  omega

private theorem tail_cutoff (ss : List Step) {p A B : Nat} (hp : 1 < p) (ha : 0 < A)
    (hc : (p + 1) * A ≤ (p - 1) * B) :
    eulerNumerator p ss * A < eulerDenominator p ss * B := by
  have h := euler_product_strict ss hp
  apply Nat.lt_of_mul_lt_mul_right (a := p - 1)
  calc
    _ = (eulerNumerator p ss * (p - 1)) * A := by ac_rfl
    _ < (eulerDenominator p ss * (p + 1)) * A := Nat.mul_lt_mul_of_pos_right h ha
    _ = eulerDenominator p ss * ((p + 1) * A) := Nat.mul_assoc _ _ _
    _ ≤ eulerDenominator p ss * ((p - 1) * B) := Nat.mul_le_mul_left _ hc
    _ = _ := by ac_rfl

private theorem skip_thirteen (s : Step) (ss : List Step) (hs : next s 7 ≠ 13) :
    eulerNumerator 7 (s :: ss) * 13 < eulerDenominator 7 (s :: ss) * 16 := by
  obtain ⟨m, hm, he⟩ := successor_form s 7
  have bound : 27 ≤ next s 7 := by omega
  have cut := tail_cutoff ss (p := next s 7) (A := 104) (B := 112) (by omega) (by decide) (by omega)
  change (8 * eulerNumerator (next s 7) ss) * 13 < (7 * eulerDenominator (next s 7) ss) * 16
  omega

/-- For X=4 every admissible path has ratio strictly below W(4,5)=256/205. -/
theorem below_fifth (ss : List Step) (hall : AllVertices NoProperDivisor 7 ss) :
    eulerNumerator 7 ss * 205 < eulerDenominator 7 ss * 256 := by
  cases ss with
  | nil => decide
  | cons s ss =>
    by_cases h13 : next s 7 = 13
    · have ha : AllVertices NoProperDivisor 13 ss := h13 ▸ hall.2
      simp only [eulerNumerator, eulerDenominator, h13]
      cases ss with
      | nil => decide
      | cons t ts =>
        have ht := from_thirteen t (start_admissible ha.2)
        simp only [eulerNumerator, eulerDenominator]
        rcases ht with h103 | hlarge
        · rw [h103]
          have hb : AllVertices NoProperDivisor 103 ts := h103 ▸ ha.2
          cases ts with
          | nil => decide
          | cons u us =>
            have hu := from_103 u (start_admissible hb.2)
            have cut := tail_cutoff us (p := next u 103) (A := 8 * 14 * 104 * 205)
              (B := 7 * 13 * 103 * 256) (by omega) (by decide) (by omega)
            simp only [eulerNumerator, eulerDenominator]
            omega
        · have cut := tail_cutoff ts (p := next t 13) (A := 8 * 14 * 205)
            (B := 7 * 13 * 256) (by omega) (by decide) (by omega)
          omega
    · have cut := skip_thirteen s ss h13
      omega

private theorem den_lt_num (p : Nat) (ss : List Step) :
    eulerDenominator p ss < eulerNumerator p ss := by
  induction ss generalizing p with
  | nil => exact Nat.lt_succ_self _
  | cons s ss ih =>
    change p * eulerDenominator (next s p) ss < (p+1) * eulerNumerator (next s p) ss
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ p))
      (Nat.mul_lt_mul_of_pos_left (ih (next s p)) (Nat.succ_pos _))

/-- Even without a primality assumption, the ratio W(4,3)=16/13 is
attained precisely by paths with the vertex list 7,13. -/
theorem at_third_iff (ss : List Step) :
    eulerNumerator 7 ss * 13 = eulerDenominator 7 ss * 16 ↔
      ∃ s : Step, ss = [s] ∧ next s 7 = 13 := by
  constructor
  · intro h
    cases ss with
    | nil => contradiction
    | cons s ss =>
      by_cases h13 : next s 7 = 13
      · cases ss with
        | nil => exact ⟨s, rfl, h13⟩
        | cons t ts =>
          simp only [eulerNumerator, eulerDenominator, h13] at h
          have strict := den_lt_num (next t 13) ts
          omega
      · have strict := skip_thirteen s ss h13
        omega
  · rintro ⟨s,rfl,h13⟩
    simp [eulerNumerator, eulerDenominator, h13]

/-- Both vertices of the explicit realization have no proper divisor. -/
theorem third_witness :
    AllVertices NoProperDivisor 7 [⟨0,0⟩] ∧
      eulerNumerator 7 [⟨0,0⟩] * 13 = eulerDenominator 7 [⟨0,0⟩] * 16 := by
  have prime7 : NoProperDivisor 7 := fun d lo hi =>
    (by decide : ∀ i : Fin 7, 1 < i.val → ¬ i.val ∣ 7) ⟨d,hi⟩ lo
  have prime13 : NoProperDivisor 13 := fun d lo hi =>
    (by decide : ∀ i : Fin 13, 1 < i.val → ¬ i.val ∣ 13) ⟨d,hi⟩ lo
  exact ⟨⟨prime7,prime13⟩, by decide⟩

end PrimePathFour
end


section

/-! The interval [256/171,3/2) contains no Euler product of an all-prime
supplier path starting at three. Each branch either exceeds the upper
threshold or is bounded using the whole remaining Euler product. -/

namespace PrimePathTwo

open BranchPathGain BranchPathTail BranchMultiplierInterval PrimePathBarrier PrimePathCyclotomic

private def Gap (a b p : Nat) (ss : List Step) : Prop :=
  a * eulerNumerator p ss * 171 < b * eulerDenominator p ss * 256 ∨
  b * eulerDenominator p ss * 3 ≤ a * eulerNumerator p ss * 2

private theorem denominator_le (p : Nat) (ss : List Step) :
    eulerDenominator p ss ≤ eulerNumerator p ss := by
  induction ss generalizing p with
  | nil => exact Nat.le_succ p
  | cons s ss ih => exact Nat.mul_le_mul (Nat.le_succ p) (ih (next s p))

private theorem more_numerator (p : Nat) (ss : List Step) :
    (p+1) * eulerDenominator p ss ≤ p * eulerNumerator p ss := by
  cases ss with
  | nil => exact Nat.le_of_eq (Nat.mul_comm _ _)
  | cons s ss =>
    let v := next s p
    change (p+1)*(p*eulerDenominator v ss) ≤ p*((p+1)*eulerNumerator v ss)
    calc
      _ = (p*(p+1))*eulerDenominator v ss := by ac_rfl
      _ ≤ (p*(p+1))*eulerNumerator v ss := Nat.mul_le_mul_left _ (denominator_le v ss)
      _ = _ := by ac_rfl

private theorem small {a b p : Nat} (ss : List Step) (ha : 0 < a) (hp : 1 < p)
    (h : (a*171)*(p+1) ≤ (b*256)*(p-1)) : Gap a b p ss := by
  left
  have t := euler_product_strict ss hp
  apply Nat.lt_of_mul_lt_mul_right (a := p-1)
  calc
    _ = (a*171)*(eulerNumerator p ss*(p-1)) := by ac_rfl
    _ < (a*171)*(eulerDenominator p ss*(p+1)) := Nat.mul_lt_mul_of_pos_left t (by omega)
    _ = eulerDenominator p ss*((a*171)*(p+1)) := by ac_rfl
    _ ≤ eulerDenominator p ss*((b*256)*(p-1)) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

private theorem large {a b p : Nat} (ss : List Step) (hp : 0 < p)
    (h : (b*3)*p ≤ (a*2)*(p+1)) : Gap a b p ss := by
  right
  refine Nat.le_of_mul_le_mul_right (c := p) ?_ hp
  calc
    _ = eulerDenominator p ss*((b*3)*p) := by ac_rfl
    _ ≤ eulerDenominator p ss*((a*2)*(p+1)) := Nat.mul_le_mul_left _ h
    _ = (a*2)*((p+1)*eulerDenominator p ss) := by ac_rfl
    _ ≤ (a*2)*(p*eulerNumerator p ss) := Nat.mul_le_mul_left _ (more_numerator p ss)
    _ = _ := by ac_rfl

private theorem extend {a b p : Nat} (s : Step) (ss : List Step)
    (h : Gap (a*(p+1)) (b*p) (next s p) ss) : Gap a b p (s::ss) := by
  simpa only [Gap, eulerNumerator, eulerDenominator, Nat.mul_assoc] using h

private theorem even_factor (s : Step) : ∃ j, factor s = 2*j := by
  refine ⟨2^s.jump*(s.sideExcess+1),?_⟩
  simp only [factor,multiplier,Nat.pow_succ]
  ac_rfl

private theorem prime_start {p : Nat} {ss : List Step} (h : AllVertices NoProperDivisor p ss) :
    NoProperDivisor p := by
  cases ss with
  | nil => exact h
  | cons s ss => exact h.1

private theorem at_257 (ss : List Step) (hall : AllVertices NoProperDivisor 257 ss) : Gap 2112 1419 257 ss := by
  cases ss with
  | nil => left; decide
  | cons s ss =>
    apply extend
    obtain ⟨j,hj⟩ := even_factor s
    have hlo := two_le_factor s
    have hq : next s 257 = factor s * 257 - 1 := rfl
    by_cases big : 4 ≤ factor s
    · apply small _ (by decide) (by omega : 1 < next s 257)
      change 93177216 * (next s 257 + 1) ≤ 93358848 * (next s 257 - 1)
      omega
    · have opts : factor s = 2 := by omega
      have h := opts
      have hv : next s 257 = 513 := by simp only [hq,h]
      have tail := hall.2
      rw [hv] at tail ⊢
      exact False.elim ((prime_start tail) 3 (by decide) (by decide) (by decide))

private theorem at_43 (ss : List Step) (hall : AllVertices NoProperDivisor 43 ss) : Gap 48 33 43 ss := by
  cases ss with
  | nil => left; decide
  | cons s ss =>
    apply extend
    obtain ⟨j,hj⟩ := even_factor s
    have hlo := two_le_factor s
    have hq : next s 43 = factor s * 43 - 1 := rfl
    by_cases big : 8 ≤ factor s
    · apply small _ (by decide) (by omega : 1 < next s 43)
      change 361152 * (next s 43 + 1) ≤ 363264 * (next s 43 - 1)
      omega
    · have opts : factor s = 2 ∨ factor s = 4 ∨ factor s = 6 := by omega
      rcases opts with h | h | h
      · have hv : next s 43 = 85 := by simp only [hq,h]
        have tail := hall.2
        rw [hv] at tail ⊢
        exact False.elim ((prime_start tail) 5 (by decide) (by decide) (by decide))
      · have hv : next s 43 = 171 := by simp only [hq,h]
        have tail := hall.2
        rw [hv] at tail ⊢
        exact False.elim ((prime_start tail) 3 (by decide) (by decide) (by decide))
      · have hv : next s 43 = 257 := by simp only [hq,h]
        have tail := hall.2
        rw [hv] at tail ⊢
        exact at_257 ss tail

private theorem at_11 (ss : List Step) (hall : AllVertices NoProperDivisor 11 ss) : Gap 4 3 11 ss := by
  cases ss with
  | nil => left; decide
  | cons s ss =>
    apply extend
    obtain ⟨j,hj⟩ := even_factor s
    have hlo := two_le_factor s
    have hq : next s 11 = factor s * 11 - 1 := rfl
    by_cases big : 8 ≤ factor s
    · apply small _ (by decide) (by omega : 1 < next s 11)
      change 8208 * (next s 11 + 1) ≤ 8448 * (next s 11 - 1)
      omega
    · have opts : factor s = 2 ∨ factor s = 4 ∨ factor s = 6 := by omega
      rcases opts with h | h | h
      · have hv : next s 11 = 21 := by simp only [hq,h]
        have tail := hall.2
        rw [hv] at tail ⊢
        exact False.elim ((prime_start tail) 3 (by decide) (by decide) (by decide))
      · have hv : next s 11 = 43 := by simp only [hq,h]
        have tail := hall.2
        rw [hv] at tail ⊢
        exact at_43 ss tail
      · have hv : next s 11 = 65 := by simp only [hq,h]
        have tail := hall.2
        rw [hv] at tail ⊢
        exact False.elim ((prime_start tail) 5 (by decide) (by decide) (by decide))

private theorem at_17 (ss : List Step) (hall : AllVertices NoProperDivisor 17 ss) : Gap 4 3 17 ss := by
  cases ss with
  | nil => left; decide
  | cons s ss =>
    apply extend
    obtain ⟨j,hj⟩ := even_factor s
    have hlo := two_le_factor s
    have hq : next s 17 = factor s * 17 - 1 := rfl
    by_cases big : 4 ≤ factor s
    · apply small _ (by decide) (by omega : 1 < next s 17)
      change 12312 * (next s 17 + 1) ≤ 13056 * (next s 17 - 1)
      omega
    · have opts : factor s = 2 := by omega
      have h := opts
      have hv : next s 17 = 33 := by simp only [hq,h]
      have tail := hall.2
      rw [hv] at tail ⊢
      exact False.elim ((prime_start tail) 3 (by decide) (by decide) (by decide))

private theorem at_3 (ss : List Step) (hall : AllVertices NoProperDivisor 3 ss) : Gap 1 1 3 ss := by
  cases ss with
  | nil => left; decide
  | cons s ss =>
    apply extend
    obtain ⟨j,hj⟩ := even_factor s
    have hlo := two_le_factor s
    have hq : next s 3 = factor s * 3 - 1 := rfl
    by_cases big : 8 ≤ factor s
    · apply small _ (by decide) (by omega : 1 < next s 3)
      change 684 * (next s 3 + 1) ≤ 768 * (next s 3 - 1)
      omega
    · have opts : factor s = 2 ∨ factor s = 4 ∨ factor s = 6 := by omega
      rcases opts with h | h | h
      · have hv : next s 3 = 5 := by simp only [hq,h]
        have tail := hall.2
        rw [hv] at tail ⊢
        exact large _ (by decide) (by decide)
      · have hv : next s 3 = 11 := by simp only [hq,h]
        have tail := hall.2
        rw [hv] at tail ⊢
        exact at_11 ss tail
      · have hv : next s 3 = 17 := by simp only [hq,h]
        have tail := hall.2
        rw [hv] at tail ⊢
        exact at_17 ss tail

theorem gap_at_three (ss : List Step) (hall : AllVertices NoProperDivisor 3 ss) :
    eulerNumerator 3 ss * 171 < eulerDenominator 3 ss * 256 ∨
    eulerDenominator 3 ss * 3 ≤ eulerNumerator 3 ss * 2 := by
  simpa only [Gap, Nat.one_mul] using at_3 ss hall

end PrimePathTwo
end


section

/-! Classification of the formal single-path Euler identity. This theorem
starts with the product identity and the primality property of the path.
Identification of which components of a unitary perfect number meet
these hypotheses is a separate number-theoretic step. -/

namespace PrimePathClassification

open BranchPathGain BranchPathTail PrimePathBarrier PrimePathCyclotomic

/-- A path realizes the cyclotomic ratio at scale X=2^L. -/
def Realized (L q : Nat) : Prop :=
  let X := 2 ^ L
  ∃ ss : List Step, AllVertices NoProperDivisor (2 * X - 1) ss ∧
    eulerNumerator (2 * X - 1) ss * (X ^ q + 1) =
      eulerDenominator (2 * X - 1) ss * ((X + 1) * X ^ (q - 1))

/-- The four exhibited paths use vertices 3; 3,11; 3,11,43; and 7,13. -/
private theorem good_literal (p : Nat) (h : ∀ d : Fin p, 1 < d.val → ¬ d.val ∣ p) :
    NoProperDivisor p := by
  intro d hd hl
  exact h ⟨d,hl⟩ hd

private theorem three_good : NoProperDivisor 3 := good_literal 3 (by decide)
private theorem seven_good : NoProperDivisor 7 := good_literal 7 (by decide)
private theorem eleven_good : NoProperDivisor 11 := good_literal 11 (by decide)
private theorem thirteen_good : NoProperDivisor 13 := good_literal 13 (by decide)
private theorem fortythree_good : NoProperDivisor 43 := good_literal 43 (by decide)

private theorem exhibits : Realized 1 3 ∧ Realized 1 5 ∧ Realized 1 7 ∧ Realized 2 3 := by
  refine ⟨⟨[],three_good,by decide⟩,⟨[⟨1,0⟩],⟨three_good,eleven_good⟩,by decide⟩,
    ⟨[⟨1,0⟩,⟨1,0⟩],⟨three_good,eleven_good,fortythree_good⟩,by decide⟩,
    ⟨[⟨0,0⟩],⟨seven_good,thirteen_good⟩,by decide⟩⟩

/-- For positive q the required product at X=2 lies strictly below 3/2.
If q≥9 it is at least 256/171. -/
private theorem x_two_large {q : Nat} (hq : 9 ≤ q) : ¬ Realized 1 q := by
  intro witnessed
  obtain ⟨ss,hall,h⟩ := witnessed
  let n := eulerNumerator 3 ss
  let d := eulerDenominator 3 ss
  let y := 2 ^ (q - 1)
  have pos : 0 < d := euler_den_pos ss (by decide)
  have power : 2 ^ q = 2 * y := by
    calc
      _ = 2 ^ ((q - 1) + 1) := congrArg (2 ^ ·) (by omega)
      _ = _ := Nat.pow_add_one'
  have low : 256 ≤ y := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 8 ≤ q-1)
  change n * (2 ^ q + 1) = d * (3 * y) at h
  rw [power] at h
  rcases PrimePathTwo.gap_at_three ss hall with small | large
  · change n * 171 < d * 256 at small
    have lower : 256 * (2*y+1) ≤ (3*y)*171 := by omega
    have absurd : n * (2*y+1) * 171 < d * (3*y) * 171 := by
      calc
        _ = n * 171 * (2*y+1) := by ac_rfl
        _ < d * 256 * (2*y+1) := Nat.mul_lt_mul_of_pos_right small (Nat.succ_pos _)
        _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left d lower
    rw [h] at absurd
    exact (Nat.lt_irrefl _ absurd)
  · change d*3 ≤ n*2 at large
    have npos : 0 < n := by omega
    have infeas := Nat.mul_le_mul_right y large
    have swap : n * 2 * y + n = d * 3 * y := by
      simpa only [Nat.mul_add, Nat.mul_one,Nat.mul_assoc] using h
    omega

/-- For q≥5 the required product at X=4 is at least 256/205. -/
private theorem x_four_large {q : Nat} (hq : 5 ≤ q) : ¬ Realized 2 q := by
  intro witnessed
  obtain ⟨ss,hall,h⟩ := witnessed
  let n := eulerNumerator 7 ss
  let d := eulerDenominator 7 ss
  let y := 4 ^ (q-1)
  have low : 256 ≤ y := Nat.pow_le_pow_right (n:=4) (by decide) (by omega : 4 ≤ q-1)
  have power : 4 ^ q = 4*y := by
    calc
      _ = 4 ^ ((q-1)+1) := congrArg (4 ^ ·) (by omega)
      _ = _ := Nat.pow_add_one'
  change n * (4 ^ q + 1) = d * (5*y) at h
  rw [power] at h
  have small : n * 205 < d * 256 := PrimePathFour.below_fifth ss hall
  have lower : 256 * (4*y+1) ≤ (5*y)*205 := by omega
  have absurd : n * (4*y+1) * 205 < d * (5*y) * 205 := by
    calc
      _ = n * 205 * (4*y+1) := by ac_rfl
      _ < d * 256 * (4*y+1) := Nat.mul_lt_mul_of_pos_right small (Nat.succ_pos _)
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left d lower
  rw [h] at absurd
  exact Nat.lt_irrefl _ absurd

/-- For positive L and odd q≥3 these are exactly the four parameter pairs
admitting the product identity, even when edges may have side factors. -/
theorem classified {L q : Nat} (hL : 1 ≤ L) (hq : 3 ≤ q) (oddq : q % 2 = 1) :
    Realized L q ↔ (L = 1 ∧ (q = 3 ∨ q = 5 ∨ q = 7)) ∨ (L = 2 ∧ q = 3) := by
  constructor
  · intro h
    by_cases big : 3 ≤ L
    · obtain ⟨ss,hall,identity⟩ := h
      have bad := PrimePathAllExponents.all_exponents ss big hq hall
      exact False.elim ((Nat.ne_of_lt bad) identity)
    by_cases first : L = 1
    · subst L
      have hsmall : q < 9 := by
        by_cases nine : 9 ≤ q
        · exact False.elim (x_two_large nine h)
        · omega
      omega
    · have second : L = 2 := by omega
      subst L
      have hsmall : q < 5 := by
        by_cases five : 5 ≤ q
        · exact False.elim (x_four_large five h)
        · omega
      omega
  · rintro (⟨rfl,h⟩ | ⟨rfl,rfl⟩)
    · rcases h with rfl|rfl|rfl
      · exact exhibits.1
      · exact exhibits.2.1
      · exact exhibits.2.2.1
    · exact exhibits.2.2.2

/-- In the even binary prime-power case of W154, L = 2^t q^j with
t positive. The only single-path identity occurs at t=1, j=0, q=3. -/
theorem even_binary_prime_power {t j q : Nat} (ht : 0 < t) (hq : 3 ≤ q)
    (hodd : q % 2 = 1) :
    Realized (2 ^ t * q ^ j) q ↔ t = 1 ∧ j = 0 ∧ q = 3 := by
  have a : 2 ≤ 2 ^ t := Nat.pow_le_pow_right (n := 2) (by decide) ht
  have b : 1 ≤ q ^ j := Nat.pow_pos (by omega) (n := j)
  have low := Nat.mul_le_mul_left (2 ^ t) b
  rw [Nat.mul_one] at low
  constructor
  · intro h
    obtain cases := (classified (by omega : 1 ≤ 2 ^ t * q ^ j) hq hodd).mp h
    obtain ⟨eq,q3⟩ : 2 ^ t * q ^ j = 2 ∧ q = 3 := by
      rcases cases with h1 | h2
      · omega
      · exact h2
    have t1 : t = 1 := by
      by_cases tt : 2 ≤ t
      · have high := Nat.pow_le_pow_right (n := 2) (by decide) tt
        omega
      · omega
    have j0 : j = 0 := by
      by_cases jj : 1 ≤ j
      · have high := Nat.pow_le_pow_right (n := q) (by omega) jj
        rw [Nat.pow_one] at high
        have big := Nat.mul_le_mul_left (2 ^ t) (Nat.le_trans hq high)
        omega
      · omega
    exact ⟨t1,j0,q3⟩
  · intro cases
    obtain ⟨rfl,rfl,rfl⟩ := cases
    exact exhibits.2.2.2

end PrimePathClassification
end

#print axioms PrimePathBarrier.endpoint_of_factors_two
#print axioms PrimePathBarrier.first_departure
#print axioms PrimePathEulerLoss.prefix_bound
#print axioms PrimePathEulerLoss.marked_loss
#print axioms PrimePathEulerLoss.uniform_loss
#print axioms PrimePathFiniteEuler.finite_length_bound
#print axioms PrimePathBound.euler_lt_at_forbidden
#print axioms PrimePathExamples.fermat_dvd
#print axioms PrimePathExamples.dvd_of_return
#print axioms PrimePathExamples.fermat_return
#print axioms PrimePathExamples.first_composite
#print axioms PrimePathExamples.seed19
#print axioms PrimePathCyclotomic.ratio_ge_barrier
#print axioms PrimePathCyclotomic.odd_power_four
#print axioms PrimePathCyclotomic.depth_two_divisor
#print axioms PrimePathCyclotomic.single_path_lt
#print axioms PrimePathCyclotomic.odd_four_power_single_path
#print axioms PrimePathSingleTerminal.critical_divisor
#print axioms PrimePathSingleTerminal.ratio_lt_of_forbidden
#print axioms PrimePathSingleTerminal.odd_part_excludes_path
#print axioms PrimePathSeedBounds.prime_path_cap
#print axioms PrimePathSeedBounds.seven_seed_caps
#print axioms PrimePathSharpness.bypass_vertices
#print axioms PrimePathSharpness.euler_telescopes
#print axioms PrimePathSharpness.bypass_ratio
#print axioms PrimePathSharpness.cofinal_below_cap
#print axioms PrimePathAllExponents.all_exponents
#print axioms PrimePathFour.below_fifth
#print axioms PrimePathFour.at_third_iff
#print axioms PrimePathFour.third_witness
#print axioms PrimePathTwo.gap_at_three
#print axioms PrimePathClassification.classified
#print axioms PrimePathClassification.even_binary_prime_power
