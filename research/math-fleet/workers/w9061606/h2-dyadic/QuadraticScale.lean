module
public import FiniteDensity
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace Erdos1191.QuadraticScale
open Finset EndpointTriangle EndpointScale

private theorem pow2 (n : ℕ) : ((2:ℕ)^n)^2=4^n := by
  rw [←pow_mul,Nat.mul_comm n 2,pow_mul]; rfl
private theorem lin (n : ℕ) : n≤2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have positive := Nat.pow_pos (a:=2) (n:=n) (by decide)
    rw [pow_succ]; omega
private theorem lin4 (n : ℕ) : n≤4^n :=
  (lin n).trans <| Nat.pow_le_pow_left (by decide) n

/-- A positive lower mean forces arbitrarily late scales where the population
over two steps more than doubles. -/
theorem jumps (b : ℕ → ℕ) (h : Consistent b) (m J : ℕ)
    (means : ∀ n≥J,4^n≤m*value b (4^n)) (L : ℕ) :
    ∃ j≥L, 2*count b j<count b (j+2) := by
  by_contra none
  let n := 66688*m^2+J+L+1
  have pos : 0<n := by dsimp [n]; omega
  have recu (i : ℕ) : count b (n+1+2*i) ≤ 2^i*count b (n+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have high : L≤n+1+2*i := by dsimp [n]; omega
      have cap : count b (n+1+2*i+2)≤2*count b (n+1+2*i) :=
        Nat.le_of_not_gt (fun bad => none ⟨_,high,bad⟩)
      rw [show n+1+2*(i+1)=n+1+2*i+2 by omega,pow_succ]
      exact cap.trans (by nlinarith only [ih])
  have upper := Nat.pow_le_pow_left (recu n) 2
  rw [show n+1+2*n=3*n+1 by omega,mul_pow,pow2] at upper
  have sq := FiniteDensity.population_square b h (n+1)
  have endcap := upper.trans (Nat.mul_le_mul_left _ sq)
  rw [pow_succ (4:ℕ) n] at endcap
  have lower := CodeEnergy.count_lower b h (3*n) m (means _ (by dsimp [n]; omega))
  have joined := lower.trans (Nat.mul_le_mul_left _ endcap)
  have form : (4:ℕ)^(3*n)=4^n*(4^n*4^n) := by
    rw [show 3*n=n+(n+n) by omega,pow_add (4:ℕ) n (n+n),pow_add (4:ℕ) n n]
  rw [form] at joined
  have impossible : 4^n≤16672*m^2*(3*n+1) := by
    by_contra! bad
    have strict := Nat.mul_lt_mul_of_pos_right bad (Nat.mul_pos
      (Nat.pow_pos (a:=4) (n:=n) (by decide)) (Nat.pow_pos (a:=4) (n:=n) (by decide)))
    nlinarith only [joined,strict]
  have c : 16672*m^2*(3*n+1) ≤ 66688*m^2*n := by
    have := Nat.mul_le_mul_left (16672*m^2) (show 3*n+1≤4*n by omega)
    nlinarith only [this]
  have small := Nat.mul_lt_mul_of_pos_right (show 66688*m^2<n by dsimp [n]; omega) pos
  have large := Nat.pow_le_pow_left (lin n) 2
  rw [pow2,pow_two] at large
  exact (Nat.not_lt_of_ge (large.trans (impossible.trans c))) small

/-- Some actual positive gap of any marked finite population has length at
most four times the cutoff divided by its population. -/
theorem close_label (b : ℕ → ℕ) (h : Consistent b) (E : Finset ℕ) (U : ℕ)
    (members : ∀ x∈E, Mark b x ∧ 0<x ∧ x≤U) (many : 2≤E.card) :
    ∃ d>0, b d∈E ∧ d*E.card≤4*U := by
  classical
  let s := E.card
  let G := U/(s-1)+1
  have sp : 0<s-1 := by dsimp [s]; omega
  have gpos : 0<G := Nat.succ_pos _
  have pop : s≤U := by
    have sub : E⊆Icc 1 U := fun x hx => mem_Icc.mpr (members x hx).2
    simpa [s] using card_le_card sub
  have r : U/G<s-1 := by
    apply (Nat.div_lt_iff_lt_mul gpos).mpr
    dsimp [G]
    have decomp := Nat.mod_add_div U (s-1)
    have rem := Nat.mod_lt U sp
    rw [Nat.mul_add]
    omega
  let D := (Icc 1 G).filter (fun d => b d∈E)
  have raw := GapCells.cells b h E U G gpos (fun x hx => ⟨(members x hx).1,(members x hx).2.2⟩)
  change s^2≤(U/G+1)*(s+2*D.card) at raw
  have inhabited : D.Nonempty := by
    by_contra none
    have zero := not_nonempty_iff_eq_empty.mp none
    rw [zero,card_empty] at raw
    have strict := Nat.mul_lt_mul_of_pos_right (show U/G+1<s by omega) (show 0<s by omega)
    simp only [Nat.mul_zero,Nat.add_zero,pow_two] at raw
    exact (Nat.not_lt_of_ge raw) strict
  obtain ⟨d,hd⟩ := inhabited
  obtain ⟨bound,live⟩ := mem_filter.mp hd
  have s2 : s≤2*(s-1) := by dsimp [s] at *; omega
  have gap : G*(s-1)≤2*U := by
    have prod := Nat.div_mul_le_self U (s-1)
    dsimp [G]
    rw [Nat.add_mul]
    omega
  refine ⟨d,(mem_Icc.mp bound).1,live,?_⟩
  change d*s≤4*U
  have cap := Nat.mul_le_mul (mem_Icc.mp bound).2 s2
  nlinarith only [cap,gap]

private theorem cancel_square {X C d Q : ℕ} (pos : 0<X) (low : X≤Q*C^2)
    (small : d*C≤128*X) : d^2≤16384*Q*X := by
  have pair := Nat.pow_le_pow_left small 2
  have a := Nat.mul_le_mul_left (d^2) low
  have b := Nat.mul_le_mul_left Q pair
  by_contra! bad
  have late := Nat.mul_lt_mul_of_pos_left bad pos
  nlinarith only [a,b,late]

/-- The smaller endpoints exceed a fixed multiple of d²/(1+log₄ d) along
arbitrarily large actual labels whenever the normalized H2 means stay positive. -/
theorem near_quadratic (b : ℕ → ℕ) (h : Consistent b) (m J : ℕ)
    (means : ∀ n≥J,4^n≤m*value b (4^n)) (H : ℕ) :
    ∃ d≥H, 0<d ∧ d^2≤(51216384*m^2+1)*b d*(Nat.log 4 d+1) := by
  classical
  let early := ∑ d∈range H, b d
  obtain ⟨j,large,jump⟩ := jumps b h m J means (J+early+1)
  let X := (4:ℕ)^j
  let U := (4:ℕ)^(j+2)
  let A := count b j
  let C := count b (j+2)
  let Q := 1042*m^2*(j+2)
  let E := markPrefix b U \ markPrefix b X
  have inc {i t : ℕ} (le : i≤t) : markPrefix b (4^i)⊆markPrefix b (4^t) := by
    intro x hx
    obtain ⟨⟨xp,low⟩,xm⟩ := in_prefix.mp hx
    exact in_prefix.mpr ⟨⟨xp,low.trans (Nat.pow_le_pow_right (by decide) le)⟩,xm⟩
  have card : E.card=C-A := card_sdiff_of_subset (inc (by omega))
  have first := CodeEnergy.count_lower b h J m (means J le_rfl)
  have apos : 0<A := by
    have prev : count b (J+1)≤A := card_le_card (inc (by omega))
    by_contra! dead
    have zero : count b (J+1)=0 := by omega
    rw [zero] at first
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,Nat.mul_zero] at first
    exact (Nat.not_lt_of_ge first) (Nat.pow_pos (by decide))
  change 2*A<C at jump
  have members (x) (hx : x∈E) : Mark b x ∧ X<x ∧ x≤U := by
    obtain ⟨hi,lo⟩ := mem_sdiff.mp hx
    obtain ⟨⟨xp,low⟩,xm⟩ := in_prefix.mp hi
    exact ⟨xm,by by_contra! small; exact lo (in_prefix.mpr ⟨⟨xp,small⟩,xm⟩),low⟩
  have xpos : 0<X := Nat.pow_pos (by decide)
  obtain ⟨d,dp,hit,short⟩ := close_label b h E U
    (fun x hx => ⟨(members x hx).1,xpos.trans (members x hx).2.1,(members x hx).2.2⟩) (by omega)
  have bx := (members (b d) hit).2.1
  have dh : H≤d := by
    by_contra! before
    have term : b d≤early := single_le_sum (fun i _ => Nat.zero_le (b i)) (mem_range.mpr before)
    have le : early≤X := (show early≤j by omega).trans (lin4 j)
    omega
  have eq : U=16*X := by dsimp [U,X]; rw [pow_add (4:ℕ) j 2]; ring
  have compare : C≤2*E.card := by omega
  have small : d*C≤128*X := by
    have hyp := Nat.mul_le_mul_left d compare
    rw [eq] at short
    nlinarith only [hyp,short]
  have raw := CodeEnergy.count_lower b h (j+1) m (means _ (by omega))
  have low : X≤Q*C^2 := (Nat.pow_le_pow_right (n:=4) (by decide) (Nat.le_succ j)).trans raw
  have bound := cancel_square xpos low small
  let Z := Nat.log 4 d+1
  have zp : 0<Z := Nat.succ_pos _
  refine ⟨d,dh,dp,?_⟩
  change d^2≤(51216384*m^2+1)*b d*Z
  by_cases enough : 2*Z≤j
  · have size := Nat.lt_pow_succ_log_self (by decide : 1<4) d
    change d<4^Z at size
    have strict := Nat.pow_lt_pow_left size (by decide : 2≠0)
    rw [←pow_mul,Nat.mul_comm Z 2] at strict
    have up : d^2≤b d := ((strict.le.trans (Nat.pow_le_pow_right (by decide) enough)).trans bx.le)
    have extra := Nat.le_mul_of_pos_right (b d) zp
    have more := Nat.le_mul_of_pos_left (b d*Z) (show 0<51216384*m^2+1 by omega)
    rw [←Nat.mul_assoc] at more
    exact up.trans (extra.trans more)
  · have factor : j+2≤3*Z := by omega
    have scale := Nat.mul_le_mul factor bx.le
    have growth := Nat.mul_le_mul_left (16384*1042*m^2) scale
    dsimp [Q] at bound
    nlinarith only [bound,growth,Nat.zero_le (b d*Z)]

/-- The small H2 branch follows even for envelopes approaching quadratic
growth from below, provided b(d)(1+log₄ d)/d² tends to zero. -/
theorem small_mean (b : ℕ → ℕ) (h : Consistent b)
    (decay : ∀ c : ℕ, ∃ L : ℕ, ∀ d≥L, c*b d*(Nat.log 4 d+1)<d^2) (m U : ℕ) :
    ∃ N≥U, m*value b N<N := by
  by_contra none
  have lower (n : ℕ) (hn : U≤n) : 4^n≤m*value b (4^n) :=
    Nat.le_of_not_gt (fun bad => none ⟨4^n,hn.trans (lin4 n),bad⟩)
  obtain ⟨L,cut⟩ := decay (51216384*m^2+1)
  obtain ⟨d,late,_,bad⟩ := near_quadratic b h m U lower L
  exact (Nat.not_lt_of_ge bad) (cut d late)

end Erdos1191.QuadraticScale
#print axioms Erdos1191.QuadraticScale.jumps
#print axioms Erdos1191.QuadraticScale.close_label

#print axioms Erdos1191.QuadraticScale.near_quadratic
#print axioms Erdos1191.QuadraticScale.small_mean
