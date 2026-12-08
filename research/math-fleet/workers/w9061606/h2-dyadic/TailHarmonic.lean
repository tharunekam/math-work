module
public import UniformTail

@[expose] public section
namespace Erdos1191.TailHarmonic
open Finset EndpointTriangle CriticalTailCount

def reciprocal (b : ℕ → ℕ) (K N : ℕ) : ℚ :=
  ∑ d∈tail b K N, 1/(d:ℚ)

private theorem monotone_tail (b : ℕ → ℕ) (K : ℕ) : Monotone (tail b K) := by
  intro X Y le d hd
  obtain ⟨hr,cond⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hr).1,(mem_Icc.mp hr).2.trans le⟩,cond⟩

def cost (b : ℕ → ℕ) (K j : ℕ) : ℚ := ((tail b K (4^j)).card:ℚ)/(4:ℚ)^j

/-- Each label pays at most a bounded multiple of its reciprocal into all
geometric cutoff counts, proved by a finite partial summation. -/
theorem partial_sum (b : ℕ → ℕ) (K k : ℕ) :
    (∑ j∈range (k+1), cost b K j) + cost b K k ≤ 2*reciprocal b K (4^k) := by
  classical
  induction k with
  | zero =>
    have base (d) (hd : d∈tail b K 1) : (1:ℚ)≤1/(d:ℚ) := by
      have bounds := mem_Icc.mp (mem_filter.mp hd).1
      have one : d=1 := by omega
      simp [one]
    have small := sum_le_sum base
    simpa [cost,reciprocal,two_mul] using add_le_add small small
  | succ k ih =>
    let A := tail b K (4^k)
    let B := tail b K (4^(k+1))
    let X := (4:ℚ)^k
    let T := B \ A
    have inc : A⊆B := monotone_tail b K (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
    have eq : T.card=B.card-A.card := card_sdiff_of_subset inc
    have tq : (T.card:ℚ)=(B.card:ℚ)-A.card := by rw [eq,Nat.cast_sub (card_le_card inc)]
    have pos : 0<X := by dsimp [X]; positivity
    have point (d) (hd : d∈T) : 1/(4*X)≤1/(d:ℚ) := by
      have bounds := mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hd).1).1
      have positive : 0<(d:ℚ) := by exact_mod_cast bounds.1
      apply one_div_le_one_div_of_le positive
      have top : (d:ℚ)≤(4:ℚ)^(k+1) := by exact_mod_cast bounds.2
      rw [pow_succ (4:ℚ) k,mul_comm ((4:ℚ)^k)] at top
      exact top
    have add := sum_le_sum point
    simp only [sum_const,nsmul_eq_mul] at add
    rw [tq] at add
    have split : reciprocal b K (4^(k+1)) = (∑ d∈T,1/(d:ℚ)) + reciprocal b K (4^k) :=
      (sum_sdiff inc).symm
    rw [sum_range_succ,split]
    have old : cost b K k=(A.card:ℚ)/X := rfl
    have next : cost b K (k+1)=(B.card:ℚ)/(4*X) := by
      dsimp [cost,B,X]
      rw [pow_succ (4:ℚ) k,mul_comm ((4:ℚ)^k)]
    rw [old] at ih
    rw [next]
    have denom : 1/X = 4*(1/(4*X)) := by field_simp
    have rem : (A.card:ℚ)*(1/(4*X))≥0 := mul_nonneg (by positivity) (by positivity)
    rw [div_eq_mul_one_div,denom] at ih
    rw [div_eq_mul_one_div]
    linarith only [ih,add,rem]

/-- A uniform G/log G population of fixed near-quadratic labels forces
unbounded finite sums of their reciprocals. -/
theorem divergence_of_population (b : ℕ → ℕ) (K c L : ℕ)
    (pop : ∀ G≥L, G≤c*(Nat.log 4 G+1)*(tail b K G).card) (B : ℕ) :
    ∃ N, (B:ℚ)≤reciprocal b K N := by
  let f (j : ℕ) := (c:ℚ)*cost b K j
  have fpos (i : ℕ) : 0≤f i := by dsimp [f,cost]; positivity
  have horizon (j : ℕ) : j≤4^j := by
    induction j with
    | zero => decide
    | succ j ih =>
      have pos := Nat.pow_pos (a:=4) (n:=j) (by decide)
      rw [pow_succ]; omega
  have val (j : ℕ) (jl : L≤j) : 1≤((j:ℚ)+1)*f j := by
    have p := pop (4^j) (jl.trans (horizon j))
    rw [Nat.log_pow (by decide : 1<4)] at p
    have q : (4:ℚ)^j≤(c:ℚ)*((j:ℚ)+1)*((tail b K (4^j)).card:ℚ) := by exact_mod_cast p
    dsimp [f,cost]
    rw [←mul_div_assoc,←mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [q]
  have lin (j : ℕ) : j≤2^j := by
    induction j with
    | zero => decide
    | succ j ih =>
      have pos := Nat.pow_pos (a:=2) (n:=j) (by decide)
      rw [pow_succ]; omega
  have blocks (t : ℕ) : (t:ℚ) ≤ 2*∑ j∈range (2^(L+t)), f j := by
    induction t with
    | zero =>
      have nn := sum_nonneg (s:=range (2^(L+0))) (fun j _ => fpos j)
      simp only [Nat.cast_zero]; linarith only [nn]
    | succ t ih =>
      let N := 2^(L+t)
      have Npos : 0<N := Nat.pow_pos (by decide)
      have land (i) (hi : i∈range N) : (1:ℚ) ≤ (2*(N:ℚ))*f (N+i) := by
        have le : L≤N := (show L≤L+t by omega).trans (lin (L+t))
        have lower := val (N+i) (by omega)
        have max : N+i+1≤2*N := by have := mem_range.mp hi; omega
        have qm : (N:ℚ)+(i:ℚ)+1 ≤ 2*(N:ℚ) := by exact_mod_cast max
        apply lower.trans
        rw [Nat.cast_add]
        exact mul_le_mul_of_nonneg_right qm (fpos _)
      have extra := sum_le_sum land
      simp only [sum_const,nsmul_eq_mul,card_range,mul_one,←mul_sum] at extra
      have pos : (0:ℚ)<N := by exact_mod_cast Npos
      have unit : (1:ℚ)≤2*∑ i∈range N,f (N+i) := by
        by_contra! bad
        have short := mul_lt_mul_of_pos_left bad pos
        nlinarith only [extra,short]
      have eq : (2:ℕ)^(L+(t+1))=N+N := by dsimp [N]; rw [←Nat.add_assoc,pow_succ]; omega
      rw [eq,sum_range_add,Nat.cast_succ]
      change (t:ℚ)≤2*∑ i∈range N,f i at ih
      linarith only [ih,unit]
  let k := 2^(L+4*c*B)
  have amount := blocks (4*c*B)
  change ((4*c*B:ℕ):ℚ)≤2*∑ i∈range k,((c:ℚ)*cost b K i) at amount
  rw [←mul_sum] at amount
  have p := partial_sum b K k
  have nn : 0≤cost b K k := by dsimp [cost]; positivity
  rw [sum_range_succ] at p
  have sum : (∑ i∈range k,cost b K i)≤2*reciprocal b K (4^k) := by linarith only [p,nn]
  have more := mul_le_mul_of_nonneg_left sum (show (0:ℚ)≤c by positivity)
  have cpos : 0<c := by
    by_contra! dead
    have z : c=0 := by omega
    have no := pop (L+1) (by omega)
    rw [z] at no
    omega
  use 4^k
  by_contra! bad
  have contradict := mul_lt_mul_of_pos_left bad (show (0:ℚ)<c by exact_mod_cast cpos)
  push_cast at amount
  nlinarith only [amount,more,contradict]

/-- Under bounded positive means, near-quadratic labels from one fixed
threshold form a set with divergent reciprocal sum. -/
theorem divergence (b : ℕ → ℕ) (h : Consistent b) (m M J : ℕ)
    (lo : ∀ n≥J,4^n≤m*value b (4^n)) (hi : ∀ n≥J,value b (4^n)≤M*4^n) :
    ∃ K : ℕ, ∀ B : ℕ, ∃ N, (B:ℚ)≤reciprocal b K N := by
  obtain ⟨K,c,L,necessary⟩ := UniformTail.all_cutoffs b h m M J lo hi
  exact ⟨K,divergence_of_population b K c L necessary⟩

/-- Full endpoint dichotomy if each fixed near-quadratic label set has
bounded reciprocal sums. -/
theorem dichotomy (b : ℕ → ℕ) (h : Consistent b)
    (bounded : ∀ K : ℕ, ∃ B : ℕ, ∀ N, reciprocal b K N≤B) (m M U : ℕ) :
    ∃ N≥U, m*value b N<N ∨ M*N<value b N := by
  by_contra none
  have horizon (n : ℕ) : n≤4^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      have positive := Nat.pow_pos (a:=4) (n:=n) (by decide)
      rw [pow_succ]; omega
  have low (n : ℕ) (hn : U≤n) : 4^n≤m*value b (4^n) :=
    Nat.le_of_not_gt (fun bad => none ⟨_,hn.trans (horizon n),Or.inl bad⟩)
  have hi (n : ℕ) (hn : U≤n) : value b (4^n)≤M*4^n :=
    Nat.le_of_not_gt (fun bad => none ⟨_,hn.trans (horizon n),Or.inr bad⟩)
  obtain ⟨K,inf⟩ := divergence b h m M U low hi
  obtain ⟨B,cap⟩ := bounded K
  obtain ⟨N,large⟩ := inf (B+1)
  have contra := large.trans (cap N)
  exact (Nat.not_succ_le_self B) (by exact_mod_cast contra)

end Erdos1191.TailHarmonic
#print axioms Erdos1191.TailHarmonic.partial_sum
#print axioms Erdos1191.TailHarmonic.divergence_of_population
#print axioms Erdos1191.TailHarmonic.divergence

#print axioms Erdos1191.TailHarmonic.dichotomy
