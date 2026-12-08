module
public import MissingBand
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace Erdos1191.IntrinsicBand
open Finset EndpointTriangle

/-- Labels in a given band relative to their own size. A positive denominator
q gives the ordinary interval (p/q,t/q) of power exponents. -/
def labels (b : ℕ → ℕ) (p q t H : ℕ) :=
  (Icc 1 H).filter (fun d => d^p < (b d)^q ∧ (b d)^q < d^t)

private theorem lin (n : ℕ) : n≤4^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have positive := Nat.pow_pos (a:=4) (n:=n) (by decide)
    rw [pow_succ]; omega

private theorem monotone_card (b : ℕ → ℕ) (p q t : ℕ) : Monotone (fun H => (labels b p q t H).card) := by
  intro H N le
  apply card_le_card
  intro d hd
  obtain ⟨hr,prop⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hr).1,(mem_Icc.mp hr).2.trans le⟩,prop⟩

/-- A positive lower normalized mean forces positive lower natural density
of gap labels in every rational subinterval of [1,2], on all integer cutoffs.
Both bounding powers use the size of the gap itself. -/
theorem positive_density (b : ℕ → ℕ) (h : Consistent b) (p q t : ℕ)
    (qp : q≤p) (pt : p<t) (tq : t≤2*q) (m J : ℕ)
    (means : ∀ n≥J, 4^n≤m*value b (4^n)) :
    ∃ c L : ℕ, 0<c ∧ ∀ H≥L, H≤c*(labels b p q t H).card := by
  classical
  let C := 33344*m^2*(p+t)
  let K := 32*C
  let B := 2*K+1
  let start := K+J+1+B^t
  let A := (4:ℕ)^(4*q)
  have qpos : 0<q := by omega
  have tpos : 0<t := by omega
  have Bpos : 0<B := by dsimp [B]; omega
  have Abig : 1<A := by
    have pow := Nat.pow_lt_pow_left (by decide : 1<4) (show 4*q≠0 by omega)
    simpa [A] using pow
  have local_bound (k : ℕ) (enough : start≤k) :
      A^k≤B*(labels b p q t (A^k)).card := by
    let G := (4:ℕ)^(4*q*k)
    let low := (4:ℕ)^(4*p*k)
    let high := (4:ℕ)^(2*(p+t)*k)
    let D := MissingBand.labels b (2*p) (2*q) (p+t) k
    have kt : K+J+1≤k := by dsimp [start] at enough; omega
    have kpos : 0<k := by omega
    have total := MissingBand.positive_density b h (2*p) (2*q) (p+t)
      (by omega) (by omega) (by omega) m J means k kt
    change 4^(2*(2*q)*k) ≤ K*D.card at total
    have re (z : ℕ) : 2*(2*z)*k=4*z*k := by ring
    rw [re] at total
    have top : G≤K*D.card := total
    have cost : B^t ≤ 4^k := (show B^t≤k by dsimp [start] at enough; omega).trans (lin k)
    have old : G^p=low^q := by
      dsimp [G,low]
      rw [←pow_mul,←pow_mul]
      congr 1
      ring
    have slack : high^q*4^k<G^t := by
      have one : 2*(p+t)*q+1 < 4*q*t := by
        have base := Nat.mul_le_mul_left (2*q) (show p+1≤t by omega)
        nlinarith only [base,qpos]
      have e := Nat.mul_lt_mul_of_pos_right one kpos
      dsimp [high,G]
      rw [←pow_mul,←pow_add,←pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by nlinarith only [e])
    have sub : D ⊆ Icc 1 (G/B) ∪ labels b p q t G := by
      intro d hd
      obtain ⟨hr,lower,upper⟩ := mem_filter.mp hd
      rw [re] at hr lower
      replace hr : 1≤d ∧ d≤G := mem_Icc.mp hr
      change low<b d at lower
      change b d≤high at upper
      by_cases small : d≤G/B
      · exact mem_union_left _ (mem_Icc.mpr ⟨hr.1,small⟩)
      · have far : G<d*B := (Nat.div_lt_iff_lt_mul Bpos).mp (by omega)
        have initial : d^p<(b d)^q :=
          (Nat.pow_le_pow_left hr.2 p).trans_lt (old ▸ Nat.pow_lt_pow_left lower qpos.ne')
        have right := Nat.mul_le_mul (Nat.pow_le_pow_left upper q) cost
        have large := (right.trans_lt slack).trans_le (Nat.pow_le_pow_left far.le t)
        rw [mul_pow] at large
        have last : (b d)^q<d^t := by
          by_contra! bad
          exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right (B^t) bad)) large
        exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr hr,initial,last⟩)
    have cap := (card_le_card sub).trans (card_union_le ..)
    have cap' : D.card≤G/B+(labels b p q t G).card := by simpa using cap
    have frac : 2*K*(G/B)≤G := by
      have rem := Nat.div_mul_le_self G B
      rw [Nat.mul_comm] at rem
      exact (Nat.mul_le_mul_right _ (show 2*K≤B by dsimp [B]; omega)).trans rem
    have chain := top.trans (Nat.mul_le_mul_left K cap')
    have result : G≤B*(labels b p q t G).card := by
      dsimp [B]
      nlinarith only [chain,frac,Nat.zero_le (labels b p q t G).card]
    simpa [A,G,←pow_mul] using result
  refine ⟨A*B,A^start,Nat.mul_pos (by omega) Bpos,?_⟩
  intro H HH
  have Hpos : 0<H := (Nat.pow_pos (by omega : 0<A)).trans_le HH
  let k := Nat.log A H
  have high : start≤k := Nat.le_log_of_pow_le Abig HH
  have flo : A^k ≤ H := Nat.pow_log_le_self _ Hpos.ne'
  have ceil : H < A^k*A := by
    simpa [k,pow_succ] using Nat.lt_pow_succ_log_self Abig H
  have lower := local_bound k high
  have mono := monotone_card b p q t flo
  calc H ≤ A^k*A := ceil.le
       _ ≤ (B*(labels b p q t (A^k)).card)*A := Nat.mul_le_mul_right A lower
       _ = (A*B)*(labels b p q t (A^k)).card := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ mono

/-- The exact small-mean H2 conclusion if a single intrinsic exponent band
has vanishing lower natural density. -/
theorem small_mean (b : ℕ → ℕ) (h : Consistent b) (p q t : ℕ)
    (qp : q≤p) (pt : p<t) (tq : t≤2*q)
    (hole : ∀ c L : ℕ, ∃ H≥L, c*(labels b p q t H).card<H) (m U : ℕ) :
    ∃ N≥U, m*value b N<N := by
  by_contra none
  have bounded (n : ℕ) (hn : U≤n) : 4^n≤m*value b (4^n) :=
    Nat.le_of_not_gt (fun bad => none ⟨4^n,hn.trans (lin n),bad⟩)
  obtain ⟨c,L,_,lower⟩ := positive_density b h p q t qp pt tq m U bounded
  obtain ⟨H,hH,bad⟩ := hole c L
  exact (Nat.not_lt_of_ge (lower H hH)) bad

/-- The exact two-branch conclusion of the upstream H2 statement for every
consistent code satisfying this intrinsic missing-band criterion. -/
theorem dichotomy (b : ℕ → ℕ) (h : Consistent b)
    (missing : ∃ p q t : ℕ, q≤p ∧ p<t ∧ t≤2*q ∧
      ∀ c L : ℕ, ∃ H≥L, c*(labels b p q t H).card<H) (m M U : ℕ) :
    ∃ N≥U, let S := ∑ i∈Icc 1 N, Nat.sqrt (N/b i)
           m*S<N ∨ M*N<S := by
  obtain ⟨p,q,t,qp,pt,tq,hole⟩ := missing
  obtain ⟨N,hN,low⟩ := small_mean b h p q t qp pt tq hole m U
  exact ⟨N,hN,Or.inl low⟩

end Erdos1191.IntrinsicBand
#print axioms Erdos1191.IntrinsicBand.positive_density
#print axioms Erdos1191.IntrinsicBand.small_mean

#print axioms Erdos1191.IntrinsicBand.dichotomy
