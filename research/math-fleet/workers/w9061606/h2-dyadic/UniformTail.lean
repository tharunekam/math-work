module
public import CriticalTailCount
public import UniformCounts

@[expose] public section
namespace Erdos1191.UniformTail
open Finset EndpointTriangle EndpointScale CriticalTailCount

private theorem power (n : ℕ) : ((2:ℕ)^n)^2=4^n := by
  rw [←pow_mul,Nat.mul_comm n 2,pow_mul]; rfl

def coefficient (m w : ℕ) := 4*(256*(4^w)^2*(1042*m^2))+16*(16*4^w*(1042*m^2))+1

/-- At every late population doubling, the grid yields a dense set of
near-quadratic labels at a height comparable with 2^n times sqrt n. -/
theorem window (b : ℕ → ℕ) (h : Consistent b) (m w n B : ℕ) (wpos : 0<w) (nw : w≤n)
    (nz : 0<count b n) (jump : 2*count b n<count b (n+w))
    (lower : 4^n≤1042*m^2*(n+w)*(count b (n+w))^2)
    (upper : (n+w)*(count b (n+w))^2≤B*4^(n+w)) :
    let K := coefficient m w
    ∃ G>0, 2^n≤G ∧ n*4^n≤B*G^2 ∧ G^2≤K*n*4^n ∧
      G≤K*(Nat.log 4 G+1)*(tail b K G).card := by
  classical
  intro K
  let X := (4:ℕ)^n
  let U := (4:ℕ)^(n+w)
  let R := (4:ℕ)^w
  let C := count b (n+w)
  let E := markPrefix b U \ markPrefix b X
  let P := 1042*m^2
  let α := 256*R^2*P
  let β := 16*R*P
  have kform : K=4*α+16*β+1 := rfl
  have xpositive : 0<X := Nat.pow_pos (by decide)
  have cpos : 0<C := by change 0<count b (n+w); omega
  have factor : U=X*R := pow_add ..
  have inc : markPrefix b X⊆markPrefix b U := by
    intro x hx
    obtain ⟨⟨xp,bound⟩,xm⟩ := in_prefix.mp hx
    exact in_prefix.mpr ⟨⟨xp,bound.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩,xm⟩
  have card : E.card=C-count b n := card_sdiff_of_subset inc
  change 2*count b n<C at jump
  have info (x) (hx : x∈E) : Mark b x ∧ X<x ∧ x≤U := by
    obtain ⟨hi,lo⟩ := mem_sdiff.mp hx
    obtain ⟨⟨xp,small⟩,xm⟩ := in_prefix.mp hi
    exact ⟨xm,by by_contra! small; exact lo (in_prefix.mpr ⟨⟨xp,small⟩,xm⟩),small⟩
  obtain ⟨G,gpos,wide,short,half⟩ := many_close b h E U
    (fun x hx => ⟨(info x hx).1,xpositive.trans (info x hx).2.1,(info x hx).2.2⟩) (by omega)
  let D := (Icc 1 G).filter (fun d => b d∈E)
  change E.card≤2*D.card at half
  have cap := FiniteDensity.population_square b h (n+w)
  change C^2≤4*U at cap
  have left : U<G*C := wide.trans_le (Nat.mul_le_mul_left _ (show E.card≤C by omega))
  have squares := Nat.pow_lt_pow_left left (by decide : 2≠0)
  have uPos : 0<U := Nat.pow_pos (by decide)
  have gLower : U≤4*G^2 := by
    have cmp := Nat.mul_le_mul_left (G^2) cap
    by_contra! bad
    have below := Nat.mul_lt_mul_of_pos_left bad uPos
    nlinarith only [cmp,squares,below]
  have base : 2^n≤G := by
    have fours : 4≤R := (show 4^1≤(4:ℕ)^w from Nat.pow_le_pow_right (by decide) wpos)
    have previous := Nat.mul_le_mul_left X fours
    rw [factor] at gLower
    by_contra! bad
    have diff := Nat.pow_lt_pow_left bad (by decide : 2≠0)
    rw [power] at diff
    change G^2<X at diff
    nlinarith only [previous,gLower,diff]
  have nl : n*X≤B*G^2 := by
    change (n+w)*C^2 ≤ B*U at upper
    have lesser := Nat.mul_le_mul_left (n+w) squares.le
    have greater := Nat.mul_le_mul_left (G^2) upper
    have lowN : n*X≤(n+w)*U := Nat.mul_le_mul (Nat.le_add_right ..)
      (Nat.pow_le_pow_right (by decide) (show n≤n+w by omega))
    by_contra! bad
    have exceeding := Nat.mul_lt_mul_of_pos_left (bad.trans_le lowN) uPos
    nlinarith only [lesser,greater,exceeding]
  have scaled : G*C≤16*R*X := by
    have mul := Nat.mul_le_mul_left G (show C≤2*E.card by omega)
    rw [factor] at short
    nlinarith only [short,mul]
  change X≤P*(n+w)*C^2 at lower
  have amount : G≤β*(n+w)*C := by
    by_contra! bad
    have both := Nat.mul_lt_mul_of_pos_right bad cpos
    have endb := Nat.mul_le_mul_left (16*R) lower
    dsimp [β] at both
    nlinarith only [both,scaled,endb]
  have sq : G^2≤α*(n+w)*X := by
    have raw := Nat.pow_le_pow_left scaled 2
    have sqhi := Nat.mul_le_mul_left (P*(n+w)) raw
    have sqlo := Nat.mul_le_mul_left (G^2) lower
    by_contra! bad
    have cmp := Nat.mul_lt_mul_of_pos_left bad xpositive
    dsimp [α] at cmp
    nlinarith only [cmp,sqhi,sqlo]
  have hot {d : ℕ} (hd : d∈D) : d∈tail b K G := by
    obtain ⟨range,bx⟩ := mem_filter.mp hd
    let z := Nat.log 4 d+1
    have zp : 0<z := Nat.succ_pos _
    have mark := (info (b d) bx).2.1
    change d∈(Icc 1 G).filter (fun i => i^2≤K*b i*(Nat.log 4 i+1))
    apply mem_filter.mpr
    refine ⟨range,?_⟩
    change d^2≤K*b d*z
    by_cases early : 2*z≤n
    · have cut := Nat.lt_pow_succ_log_self (by decide : 1<4) d
      change d<4^z at cut
      have dsq := Nat.pow_lt_pow_left cut (by decide : 2≠0)
      rw [←pow_mul,Nat.mul_comm z 2] at dsq
      have up := (dsq.le.trans (Nat.pow_le_pow_right (by decide) early)).trans mark.le
      have extra := Nat.le_mul_of_pos_right (b d) zp
      have more := Nat.le_mul_of_pos_left (b d*z) (show 0<K by omega)
      rw [←Nat.mul_assoc] at more
      exact up.trans (extra.trans more)
    · have dsq := (Nat.pow_le_pow_left (mem_Icc.mp range).2 2).trans sq
      have s := Nat.mul_le_mul (show n+w≤4*z by omega) mark.le
      have e := Nat.mul_le_mul_left α s
      have f := Nat.mul_le_mul_right (b d*z) (show 4*α≤K by omega)
      nlinarith only [dsq,e,f]
  have sizeD : D.card≤(tail b K G).card := card_le_card (fun _ hx => hot hx)
  have gcut : n<2*(Nat.log 4 G+1) := by
    by_contra! bad
    have more := Nat.pow_le_pow_right (n:=2) (by decide) bad
    rw [pow_mul] at more
    have top := Nat.lt_pow_succ_log_self (by decide : 1<4) G
    change 4^(Nat.log 4 G+1)≤2^n at more
    omega
  refine ⟨G,gpos,base,nl,?_,?_⟩
  · have c := Nat.mul_le_mul_left α (show n+w≤2*n by omega)
    have ok : α*(n+w)≤K*n := c.trans (by
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right n (show 2*α≤K by omega))
    exact sq.trans (Nat.mul_le_mul_right X ok)
  · have cb := Nat.mul_le_mul (show n+w≤4*(Nat.log 4 G+1) by omega)
      (show C≤4*(tail b K G).card by omega)
    have pay := Nat.mul_le_mul_left β cb
    have f := Nat.mul_le_mul_right ((Nat.log 4 G+1)*(tail b K G).card) (show 16*β≤K by omega)
    nlinarith only [pay,amount,f]

/-- A counterexample to the full upstream dichotomy needs a persistent
G/log G-sized near-quadratic tail at all sufficiently large integer cutoffs. -/
theorem all_cutoffs (b : ℕ → ℕ) (h : Consistent b) (m M J : ℕ)
    (lower : ∀ n≥J,4^n≤m*value b (4^n)) (upper : ∀ n≥J,value b (4^n)≤M*4^n) :
    ∃ K c L : ℕ, ∀ H≥L, H≤c*(Nat.log 4 H+1)*(tail b K H).card := by
  classical
  obtain ⟨w,L,wp,jump⟩ := UniformCounts.fixed_jumps b h m M J lower upper
  let start := 2*(J+w+L+1)
  let B := 1067008*m^2*M^2+1
  let K := coefficient m w
  let R := 8*K*B+1
  have data (i : ℕ) :
      ∃ G>0, 2^(start+i)≤G ∧ (start+i)*4^(start+i)≤B*G^2 ∧ G^2≤K*(start+i)*4^(start+i) ∧
      G≤K*(Nat.log 4 G+1)*(tail b K G).card := by
    let n := start+i
    let j := n+(w-1)
    have eq : j+1=n+w := by dsimp [j]; omega
    have late : 2*(J+1)≤n := by dsimp [n,start]; omega
    have nw : w≤n := by dsimp [n,start]; omega
    have old := CodeEnergy.count_lower b h (n-1) m (lower _ (by omega))
    have nz : 0<count b n := by
      rw [show n-1+1=n by omega] at old
      by_contra! small
      have zero : count b n=0 := by omega
      simp [zero] at old
    have raw := CodeEnergy.count_lower b h j m (lower _ (by dsimp [j]; omega))
    rw [eq] at raw
    have low : 4^n≤1042*m^2*(n+w)*(count b (n+w))^2 :=
      (Nat.pow_le_pow_right (by decide) (show n≤j by dsimp [j]; omega)).trans raw
    have hi := UniformCounts.critical_upper b h m M J (n+w) (by omega) lower (upper _ (by omega))
    exact window b h m w n B wp nw nz (jump _ (by dsimp [n,start]; omega)) low hi
  choose g positive large low hi pay using data
  have ratio (i : ℕ) : g (i+1)≤R*g i := by
    have npos : 0<start+i := by dsimp [start]; omega
    have ceiling := hi (i+1)
    rw [show start+(i+1)=start+i+1 by omega,pow_succ (4:ℕ) (start+i)] at ceiling
    have index : start+i+1 ≤ 2*(start+i) := by omega
    have adjust := Nat.mul_le_mul_right (K*(4^(start+i)*4)) index
    have bounded := Nat.mul_le_mul_left (8*K) (low i)
    have square : (g (i+1))^2 ≤ (8*K*B)*(g i)^2 := by nlinarith only [ceiling,adjust,bounded]
    have rbig : 8*K*B≤R^2 := by
      dsimp [R]
      nlinarith only [Nat.zero_le ((8*K*B)^2),Nat.zero_le (8*K*B)]
    have top := square.trans (Nat.mul_le_mul_right _ rbig)
    by_contra! bad
    have opp := Nat.pow_lt_pow_left bad (by decide : 2≠0)
    rw [mul_pow] at opp
    exact (Nat.not_lt_of_ge top) opp
  refine ⟨K,R*K,g 0,?_⟩
  intro H first
  have cross (t : ℕ) (above : H<g t) : ∃ i, g i≤H ∧ H≤R*g i := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases high : H<g t
      · exact ih high
      · exact ⟨t,by omega,above.le.trans (ratio t)⟩
  have lin (n : ℕ) : n≤2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      have pos := Nat.pow_pos (a:=2) (n:=n) (by decide)
      rw [pow_succ]; omega
  have goes := (lin (start+(H+1))).trans (large (H+1))
  obtain ⟨i,below,above⟩ := cross (H+1) (by omega)
  have sub : tail b K (g i) ⊆ tail b K H := by
    intro d hd
    obtain ⟨hr,cond⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hr).1,(mem_Icc.mp hr).2.trans below⟩,cond⟩
  have logs : Nat.log 4 (g i)≤Nat.log 4 H := Nat.log_mono_right below
  have mult := Nat.mul_le_mul (Nat.add_le_add_right logs 1) (card_le_card sub)
  have bound := above.trans (Nat.mul_le_mul_left R (pay i))
  have scaled := Nat.mul_le_mul_left (R*K) mult
  nlinarith only [bound,scaled]

/-- The full H2 conclusion is valid whenever each fixed quadratic tail has
subcritical size on some cofinal sequence of cutoffs. -/
theorem dichotomy (b : ℕ → ℕ) (h : Consistent b)
    (holes : ∀ K c L : ℕ, ∃ H≥L, c*(Nat.log 4 H+1)*(tail b K H).card<H) (m M U : ℕ) :
    ∃ N≥U, m*value b N<N ∨ M*N<value b N := by
  by_contra failed
  have horizon (n : ℕ) : n≤4^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      have positive := Nat.pow_pos (a:=4) (n:=n) (by decide)
      rw [pow_succ]; omega
  have lower (n : ℕ) (hn : U≤n) : 4^n≤m*value b (4^n) :=
    Nat.le_of_not_gt (fun bad => failed ⟨_,hn.trans (horizon n),Or.inl bad⟩)
  have upper (n : ℕ) (hn : U≤n) : value b (4^n)≤M*4^n :=
    Nat.le_of_not_gt (fun bad => failed ⟨_,hn.trans (horizon n),Or.inr bad⟩)
  obtain ⟨K,c,L,necessary⟩ := all_cutoffs b h m M U lower upper
  obtain ⟨H,late,impossible⟩ := holes K c L
  exact (Nat.not_lt_of_ge (necessary H late)) impossible

end Erdos1191.UniformTail
#print axioms Erdos1191.UniformTail.window

#print axioms Erdos1191.UniformTail.all_cutoffs
#print axioms Erdos1191.UniformTail.dichotomy
