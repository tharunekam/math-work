module
public import EndpointScale
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1191.Subquadratic
open Finset EndpointTriangle EndpointScale

private theorem square_prefix (b : ℕ → ℕ) (h : Consistent b) (s : ℕ) (hs : 0<s) :
    (markPrefix b (s^2)).card ≤ 2*s := by
  have cap := interval_capacity b h (markPrefix b (s^2)) (s^2)
    (fun _ hx => (in_prefix.mp hx).2) (fun x _ y hy => (Nat.sub_le y x).trans (in_prefix.mp hy).1.2)
  by_contra! big
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 2*s+1 ≤ (markPrefix b (s^2)).card by omega)
  rw [hr] at cap
  nlinarith only [cap,hs,Nat.zero_le (s*r),Nat.zero_le (r*r),Nat.zero_le r]

private theorem read {b : ℕ → ℕ} (h : Consistent b) {x y : ℕ} (hx : Mark b x) (hy : Mark b y)
    (hlt : x<y) : b (y-x)=x := by
  obtain ⟨i,hi,bi,xe⟩ := hx
  obtain ⟨j,hj,bj,ye⟩ := hy
  exact h i j x y hi hj bi bj xe ye hlt

/-- A finite low/high split for codes with a rational-power upper envelope.
The lower range uses the Sidon capacity. Above the cutoff all occupied points
are separated in the rescaled coordinate. -/
theorem split_bound (b : ℕ → ℕ) (h : Consistent b) (p q C s : ℕ) (hp : 0<p) (hs : 0<s)
    (env : ∀ d>0, (b d)^q ≤ (C*d)^p) :
    (markPrefix b (s^(p+2*q))).card ≤ (C+2)*s^p+1 := by
  classical
  let N := s^(p+2*q)
  let V := s^p
  let G := s^(2*q)
  let E := markPrefix b N
  let high := E \ markPrefix b (V^2)
  have Gpos : 0<G := Nat.pow_pos hs
  have fact : N=V*G := pow_add ..
  have info (x) (hx : x∈high) : Mark b x ∧ V^2<x ∧ x≤N := by
    obtain ⟨hE,lo⟩ := mem_sdiff.mp hx
    obtain ⟨⟨xpos,small⟩,xm⟩ := in_prefix.mp hE
    exact ⟨xm,by by_contra! le; exact lo (in_prefix.mpr ⟨⟨xpos,le⟩,xm⟩),small⟩
  have rank (x) (hx : x∈high) (y) (hy : y∈high) (xy : x<y) : C*x/G<C*y/G := by
    have bound := env (y-x) (by omega)
    rw [read h (info x hx).1 (info y hy).1 xy] at bound
    have identity : G^p = (V^2)^q := by
      dsimp [G,V]
      simp only [←pow_mul]
      congr 1
      ring
    have lower : G^p ≤ (C*(y-x))^p := identity ▸ (Nat.pow_le_pow_left (info x hx).2.1.le q).trans bound
    have sep : G ≤ C*(y-x) := by
      by_contra! bad
      exact (Nat.not_lt_of_ge lower) (Nat.pow_lt_pow_left bad hp.ne')
    have sum : C*x+G≤C*y := by
      have eq := Nat.mul_sub_left_distrib C y x
      have ord := Nat.mul_le_mul_left C xy.le
      omega
    have quot := Nat.div_le_div_right (c:=G) sum
    rw [Nat.add_div_right _ Gpos] at quot
    omega
  have high_cap : high.card ≤ C*V+1 := by
    have emb : high.card ≤ (range (C*V+1)).card := by
      apply card_le_card_of_injOn (fun x => C*x/G)
      · intro x hx
        apply mem_range.mpr
        change C*x/G < C*V+1
        have max := Nat.mul_le_mul_left C (info x hx).2.2
        rw [fact,←Nat.mul_assoc] at max
        have quot := Nat.div_le_div_right (c:=G) max
        rw [Nat.mul_div_cancel _ Gpos] at quot
        omega
      · intro x hx y hy eq
        change C*x/G=C*y/G at eq
        rcases lt_trichotomy x y with xy|xy|yx
        · have := rank x hx y hy xy; omega
        · exact xy
        · have := rank y hy x hx yx; omega
    simpa using emb
  have under : E ⊆ markPrefix b (V^2) ∪ high := by
    intro x hx
    by_cases yes : x∈markPrefix b (V^2)
    · exact mem_union_left _ yes
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,yes⟩)
  have merge := (card_le_card under).trans (card_union_le ..)
  have lo := square_prefix b h V (Nat.pow_pos hs)
  change E.card ≤ (C+2)*V+1
  nlinarith only [high_cap,merge,lo]

private theorem global_aggregate (b : ℕ → ℕ) (h : Consistent b) (k : ℕ) :
    aggregate b k ≤ 2*(k+1)*2^k := by
  have card (j : ℕ) : count b j ≤ 2*2^j := by
    have low := square_prefix b h (2^j) (Nat.pow_pos (by decide))
    have eq : ((2:ℕ)^j)^2=4^j := by rw [←pow_mul,Nat.mul_comm,pow_mul]; rfl
    simpa only [count,eq] using low
  induction k with
  | zero => simpa [aggregate] using card 0
  | succ k ih =>
    rw [step]
    have next := card (k+1)
    rw [pow_succ] at *
    nlinarith only [ih,next]

private theorem quadratic_le_exp (k : ℕ) : (k+4)^2 ≤ 2^(k+4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+4=k+4+1 by omega,pow_succ (2:ℕ)]
    nlinarith only [ih,Nat.zero_le (k*k),Nat.zero_le k]

private theorem horizon (k : ℕ) : k ≤ 4^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have pos : 0 < (4:ℕ)^k := Nat.pow_pos (by decide)
    rw [pow_succ]; omega

/-- The actual H2 average has arbitrarily small normalized values if the
positive-gap code is bounded above by a fixed power strictly below two. -/
theorem small_mean (b : ℕ → ℕ) (h : Consistent b) (p q C : ℕ) (hp : 0<p) (strict : p<2*q)
    (env : ∀ d>0, (b d)^q ≤ (C*d)^p) (m U : ℕ) :
    ∃ N ≥ U, m*value b N<N := by
  let B := p+2*q
  let A := 4*m*(C+3)*B
  let k := A+U+4
  let j := B*k-1
  have Bpos : 0<B := by dsimp [B]; omega
  have kpos : 0<k := by dsimp [k]; omega
  have Kpos : 0<B*k := Nat.mul_pos Bpos kpos
  have fill : j+1=B*k := by dsimp [j]; omega
  have high : U≤j := by
    have room := Nat.le_mul_of_pos_left k Bpos
    dsimp [k,j] at *; omega
  have cutoff : (2*p+1)*k ≤ B*k := Nat.mul_le_mul_right k (by dsimp [B]; omega)
  have grow : A*k < (2:ℕ)^k := by
    have small := Nat.mul_lt_mul_of_pos_right (show A<k by dsimp [k]; omega) kpos
    exact small.trans_le (by simpa [k,pow_two] using quadratic_le_exp (A+U))
  let V := (4^k:ℕ)^p
  have Vform : V = (2:ℕ)^(2*p*k) := by
    dsimp [V]
    rw [show (4:ℕ) = 2^2 by decide,←pow_mul,←pow_mul]
    congr 1
    ring
  have margin : A*k*V < 2^(B*k) := by
    have pos : 0<V := Nat.pow_pos (Nat.pow_pos (by decide))
    calc
      _ < 2^k*V := Nat.mul_lt_mul_of_pos_right grow pos
      _ = 2^((2*p+1)*k) := by rw [Vform,←pow_add]; congr 1; ring
      _ ≤ 2^(B*k) := Nat.pow_le_pow_right (by decide) cutoff
  have card := split_bound b h p q C (4^k) hp (Nat.pow_pos (by decide)) env
  have upper : count b (j+1) ≤ (C+3)*V := by
    have vp : 0<V := Nat.pow_pos (Nat.pow_pos (by decide))
    change (markPrefix b (4^(j+1))).card ≤ (C+3)*V
    have eq : (4^k:ℕ)^(p+2*q)=4^(j+1) := by rw [←pow_mul,fill,Nat.mul_comm k]
    rw [eq] at card
    change (markPrefix b (4^(j+1))).card ≤ (C+2)*V+1 at card
    nlinarith only [card,vp]
  have val := (code_bounds b h j).2.trans (Nat.mul_le_mul upper (global_aggregate b h j))
  have mj : m*value b (4^j) ≤ m*((C+3)*V*(2*(j+1)*2^j)) := Nat.mul_le_mul_left _ val
  have marg : 4*(m*((C+3)*V*(j+1))) < 2^j*2 := by
    rw [←pow_succ,fill]
    calc
      _ = A*k*V := by dsimp [A]; ring
      _ < _ := margin
  have gain : 2*(m*((C+3)*V*(j+1))) < 2^j := by omega
  have times := Nat.mul_lt_mul_of_pos_right gain (Nat.pow_pos (a:=2) (by decide) (n:=j))
  have sq : (2:ℕ)^j*2^j=4^j := by rw [←mul_pow]; rfl
  refine ⟨4^j,high.trans (horizon j),mj.trans_lt ?_⟩
  rwa [←sq,show m*((C+3)*V*(2*(j+1)*2^j)) = 2*(m*((C+3)*V*(j+1)))*2^j by ring]

/-- Finitely many exceptional gap labels do not affect the small-mean result. -/
theorem eventual_small_mean (b : ℕ → ℕ) (h : Consistent b) (p q C t : ℕ)
    (hp : 0<p) (strict : p<2*q) (env : ∀ d ≥ t, (b d)^q ≤ (C*d)^p) (m U : ℕ) :
    ∃ N ≥ U, m*value b N<N := by
  let B := C + (∑ d ∈ range t, (b d)^q) + 1
  apply small_mean b h p q B hp strict _ m U
  intro d hd
  by_cases big : t≤d
  · exact (env d big).trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right d (show C≤B by dsimp [B]; omega)) p)
  · have lt : d<t := by omega
    have term : (b d)^q ≤ ∑ i ∈ range t, (b i)^q := single_le_sum
      (fun i _ => Nat.zero_le ((b i)^q)) (mem_range.mpr lt)
    have below : (b d)^q ≤ B := by dsimp [B]; omega
    have pos : 0<B*d := Nat.mul_pos (by dsimp [B]; omega) hd
    have pow : (B*d)^1 ≤ (B*d)^p := Nat.pow_le_pow_right pos hp
    simpa only [pow_one] using (below.trans (Nat.le_mul_of_pos_right B hd)).trans (by simpa using pow)

end Erdos1191.Subquadratic

#print axioms Erdos1191.Subquadratic.split_bound
#print axioms Erdos1191.Subquadratic.small_mean

#print axioms Erdos1191.Subquadratic.eventual_small_mean
