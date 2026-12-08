module
public import FiniteDensity

@[expose] public section
namespace Erdos1191.MissingBand
open Finset EndpointTriangle EndpointScale

/-- Gap labels up to G = 4^(2qk) whose smaller mark is between
G^(p/q) and G^(t/q), using integer powers throughout. -/
def labels (b : ℕ → ℕ) (p q t k : ℕ) : Finset ℕ :=
  (Icc 1 (4^(2*q*k))).filter (fun d => 4^(2*p*k)<b d ∧ b d≤4^(2*t*k))

private theorem linear (k : ℕ) : k+1≤2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

private theorem four (k : ℕ) : ((2:ℕ)^k)^2=4^k := by
  rw [←pow_mul,Nat.mul_comm k 2,pow_mul]; rfl

/-- Every eventually positive lower mean forces a positive lower density in
each fixed rational exponent interval contained in [1,2), already at all
sufficiently large geometric cutoffs. No upper bound on the mean is needed. -/
theorem positive_density (b : ℕ → ℕ) (h : Consistent b) (p q t : ℕ)
    (qp : q≤p) (pt : p<t) (tq : t<2*q) (m J : ℕ)
    (means : ∀ n≥J, 4^n≤m*value b (4^n)) :
    let C := 33344*m^2*t
    ∀ k≥32*C+J+1, 4^(2*q*k) ≤ 32*C*(labels b p q t k).card := by
  intro C k large
  let G := (4:ℕ)^(2*q*k)
  let D := (labels b p q t k).card
  let r := 2*p*k
  let len := (2*(t-p))*k
  let last := 2*t*k
  let F := count b last
  have pos : 0<k := by omega
  have qpos : 0<q := by omega
  have ppos : 0<2*p := by omega
  have finish : r+len=last := by
    dsimp [r,len,last]
    rw [←Nat.add_mul]
    congr 1
    omega
  have lwin : 2*k≤len := Nat.mul_le_mul_right k (by omega : 2≤2*(t-p))
  have rbig : J≤r := (show J≤k by omega).trans (Nat.le_mul_of_pos_left k ppos)
  have gsize : G≤4^r := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right k (by omega : 2*q≤2*p))
  have sep : 16672*m^2*(r+len)≤4^k := by
    have ck : C≤k := by omega
    have powb : k≤2^k := (Nat.le_succ k).trans (linear k)
    calc _ = C*k := by rw [finish]; dsimp [C,last]; ring
         _ ≤ k^2 := by simpa [pow_two] using Nat.mul_le_mul_right k ck
         _ ≤ (2^k)^2 := Nat.pow_le_pow_left powb 2
         _ = 4^k := four k
  have win := FiniteDensity.from_means b h r len k G m (Nat.pow_pos (by decide)) gsize sep
    (fun i _ _ => means (r+i) (by omega))
  rw [finish] at win
  change G*(len-k)≤16672*m^2*last*(8*(F-count b r)+16*D) at win
  have low : G ≤ C*(8*F+16*D) := by
    have less := (Nat.mul_le_mul_left G (show k≤len-k by omega)).trans win
    have sub := Nat.sub_le F (count b r)
    have subcap := Nat.mul_le_mul_left (16672*m^2*last) (show
      8*(F-count b r)+16*D ≤ 8*F+16*D by omega)
    have go : k*G≤k*(C*(8*F+16*D)) := by
      calc _ = G*k := by ring
           _ ≤ _ := less.trans subcap
           _ = _ := by dsimp [C,last]; ring
    by_contra! bad
    exact (Nat.not_lt_of_ge go) (Nat.mul_lt_mul_of_pos_left bad pos)
  have fbound : F≤2*2^last := by
    have pop := FiniteDensity.population_square b h last
    change F^2 ≤ 4*4^last at pop
    have sq : (2*2^last:ℕ)^2=4*4^last := by rw [mul_pow,four]; rfl
    rw [←sq] at pop
    by_contra! bad
    exact (Nat.not_lt_of_ge pop) (Nat.pow_lt_pow_left bad (by decide : 2≠0))
  have err : 16*C*F≤G := by
    have ct : 32*C≤2^k := (show 32*C≤k by omega).trans ((Nat.le_succ k).trans (linear k))
    have ex : k+last≤2*(2*q*k) := by
      have lim := Nat.mul_le_mul_right k (show 1+2*t≤2*(2*q) by omega)
      dsimp [last]
      nlinarith only [lim]
    calc _ ≤ 16*C*(2*2^last) := Nat.mul_le_mul_left _ fbound
         _ = (32*C)*2^last := by ring
         _ ≤ 2^k*2^last := Nat.mul_le_mul_right _ ct
         _ = 2^(k+last) := (pow_add ..).symm
         _ ≤ 2^(2*(2*q*k)) := Nat.pow_le_pow_right (by decide) ex
         _ = G := by dsimp [G]; rw [pow_mul]; rfl
  change G≤32*C*D
  nlinarith only [low,err]

/-- If a rational band of exponent values has no positive lower density at
the indicated geometric cutoffs, the exact small-mean H2 alternative follows. -/
theorem small_mean (b : ℕ → ℕ) (h : Consistent b) (p q t : ℕ)
    (qp : q≤p) (pt : p<t) (tq : t<2*q)
    (missing : ∀ c L : ℕ, ∃ k≥L, c*(labels b p q t k).card < 4^(2*q*k)) (m U : ℕ) :
    ∃ N≥U, m*value b N<N := by
  by_contra none
  have bounded (n : ℕ) (hn : U≤n) : 4^n≤m*value b (4^n) := by
    have large : n≤4^n := ((Nat.le_succ n).trans (linear n)).trans (Nat.pow_le_pow_left (by decide) n)
    exact Nat.le_of_not_gt (fun bad => none ⟨4^n,hn.trans large,bad⟩)
  let C := 33344*m^2*t
  obtain ⟨k,hk,bad⟩ := missing (32*C) (32*C+U+1)
  exact (Nat.not_lt_of_ge (positive_density b h p q t qp pt tq m U bounded k hk)) bad

end Erdos1191.MissingBand
#print axioms Erdos1191.MissingBand.positive_density
#print axioms Erdos1191.MissingBand.small_mean
