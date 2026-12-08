module
public import FiniteRuler
public import SymmetricFilter

@[expose] public section
namespace Erdos1191.SymmetricPopulation
open Finset EndpointTriangle EndpointScale

private theorem lin (n : ℕ) : n≤4^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have pos := Nat.pow_pos (a:=4) (n:=n) (by decide)
    rw [pow_succ]; omega

def ceiling (K B w : ℕ) := (K+3)*(4^w)*B
def coefficient (K B w : ℕ) := K+ceiling K B w*(2*K)^2*(2*K+2)

/-- Truncating the original code to its genuine finite ruler keeps both
counts and gives an upper bound on the actual lower endpoint of each label. -/
theorem localized (b : ℕ → ℕ) (h : Consistent b) (m w n B : ℕ) (wp : 0<w) (nw : w≤n)
    (positive : 0<count b n) (jump : 2*count b n<count b (n+w))
    (lower : 4^n≤1042*m^2*(n+w)*(count b (n+w))^2)
    (upper : (n+w)*(count b (n+w))^2≤B*4^(n+w)) :
    let K := UniformTail.coefficient m w
    let C := coefficient K B w
    ∃ G>0, 2^n≤G ∧ n*4^n≤B*G^2 ∧ G^2≤K*n*4^n ∧
      G≤2*K*(Nat.log 4 G+1)*(SymmetricFilter.labels b C G).card := by
  classical
  intro K C
  let X := (4:ℕ)^n
  let U := (4:ℕ)^(n+w)
  let E := markPrefix b U
  let b' := FiniteRuler.restrict b E
  have many : 1<count b (n+w) := by omega
  have first : count b' n=count b n := FiniteRuler.preserve_count b h (Nat.le_add_right ..) many
  have last : count b' (n+w)=count b (n+w) := FiniteRuler.preserve_count b h le_rfl many
  obtain ⟨G,gp,base,lo,hi,density⟩ := UniformTail.window b' (FiniteRuler.consistent b h E) m w n B wp nw
    (first ▸ positive) (by rwa [first,last]) (by rwa [last]) (by rwa [last])
  let D := CriticalTailCount.tail b' K G
  have width : Nat.log 4 G+1≤(K+3)*n := by
    have g2 : G≤G^2 := by simpa [pow_two] using Nat.le_mul_of_pos_right G gp
    have sq := g2.trans hi
    have bounded := Nat.mul_le_mul_right ((4:ℕ)^n) (Nat.mul_le_mul (lin K) (lin n))
    have top : G≤4^(K+n+n) := by
      rw [pow_add (4:ℕ) (K+n) n,pow_add (4:ℕ) K n]
      exact sq.trans bounded
    have lg := Nat.log_mono_right (b:=4) top
    rw [Nat.log_pow (by decide : 1<4)] at lg
    have enlarge := Nat.le_mul_of_pos_right K (show 0<n by omega)
    nlinarith only [lg,enlarge,wp,nw]
  have all (d) (hd : d∈D) :
      d∈Icc 1 G ∧ d^2≤K*b d*(Nat.log 4 d+1) ∧
      (Nat.log 4 G+1)*b d≤ceiling K B w*G^2 := by
    obtain ⟨range,crit⟩ := mem_filter.mp hd
    have dp := (mem_Icc.mp range).1
    have nz : 0<b' d := by
      by_contra! bad
      have zero : b' d=0 := by omega
      rw [zero] at crit
      have pos := Nat.pow_pos (n:=2) (show 0<d by omega)
      simp at crit
      omega
    obtain ⟨eq,member,_⟩ := FiniteRuler.positive_cell nz
    have small := (in_prefix.mp member).1.2
    change b d≤4^(n+w) at small
    rw [pow_add (4:ℕ) n w] at small
    have combined := Nat.mul_le_mul width small
    have cap := Nat.mul_le_mul_left ((K+3)*4^w) lo
    change b' d=b d at eq
    rw [eq] at crit
    refine ⟨range,crit,?_⟩
    dsimp [ceiling]
    nlinarith only [combined,cap]
  exact ⟨G,gp,base,lo,hi,SymmetricFilter.transfer b G K (ceiling K B w) K gp D all density⟩

/-- At all large H a bounded positive H2 profile needs at least H/(c log H)
actual gap labels in one symmetric logarithmic neighborhood of quadratic size. -/
theorem all_cutoffs (b : ℕ → ℕ) (h : Consistent b) (m M J : ℕ)
    (lower : ∀ n≥J,4^n≤m*value b (4^n)) (upper : ∀ n≥J,value b (4^n)≤M*4^n) :
    ∃ C c L : ℕ, ∀ H≥L, H≤c*(Nat.log 4 H+1)*(SymmetricFilter.labels b C H).card := by
  classical
  obtain ⟨w,L,wp,jump⟩ := UniformCounts.fixed_jumps b h m M J lower upper
  let start := 2*(J+w+L+1)
  let B := 1067008*m^2*M^2+1
  let K := UniformTail.coefficient m w
  let C := coefficient K B w
  let R := 8*K*B+1
  have data (i : ℕ) :
      ∃ G>0, 2^(start+i)≤G ∧ (start+i)*4^(start+i)≤B*G^2 ∧ G^2≤K*(start+i)*4^(start+i) ∧
      G≤2*K*(Nat.log 4 G+1)*(SymmetricFilter.labels b C G).card := by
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
    exact localized b h m w n B wp nw nz (jump _ (by dsimp [n,start]; omega)) low hi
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
  refine ⟨C,R*(2*K),g 0,?_⟩
  intro H first
  have cross (t : ℕ) (above : H<g t) : ∃ i, g i≤H ∧ H≤R*g i := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases high : H<g t
      · exact ih high
      · exact ⟨t,by omega,above.le.trans (ratio t)⟩
  have grows (n : ℕ) : n≤2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      have pos := Nat.pow_pos (a:=2) (n:=n) (by decide)
      rw [pow_succ]; omega
  have goes := (grows (start+(H+1))).trans (large (H+1))
  obtain ⟨i,below,above⟩ := cross (H+1) (by omega)
  have sub : SymmetricFilter.labels b C (g i) ⊆ SymmetricFilter.labels b C H := by
    intro d hd
    obtain ⟨hr,cond⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hr).1,(mem_Icc.mp hr).2.trans below⟩,cond⟩
  have logs : Nat.log 4 (g i)≤Nat.log 4 H := Nat.log_mono_right below
  have mult := Nat.mul_le_mul (Nat.add_le_add_right logs 1) (card_le_card sub)
  have bound := above.trans (Nat.mul_le_mul_left R (pay i))
  have scaled := Nat.mul_le_mul_left (R*(2*K)) mult
  nlinarith only [bound,scaled]

theorem dichotomy (b : ℕ → ℕ) (h : Consistent b)
    (holes : ∀ C c L : ℕ, ∃ H≥L, c*(Nat.log 4 H+1)*(SymmetricFilter.labels b C H).card<H)
    (m M U : ℕ) : ∃ N≥U, m*value b N<N ∨ M*N<value b N := by
  by_contra none
  have lo (n : ℕ) (hn : U≤n) : 4^n≤m*value b (4^n) :=
    Nat.le_of_not_gt (fun bad => none ⟨_,hn.trans (lin n),Or.inl bad⟩)
  have hi (n : ℕ) (hn : U≤n) : value b (4^n)≤M*4^n :=
    Nat.le_of_not_gt (fun bad => none ⟨_,hn.trans (lin n),Or.inr bad⟩)
  obtain ⟨C,c,L,need⟩ := all_cutoffs b h m M U lo hi
  obtain ⟨H,late,bad⟩ := holes C c L
  exact (Nat.not_lt_of_ge (need H late)) bad

end Erdos1191.SymmetricPopulation
#print axioms Erdos1191.SymmetricPopulation.localized
#print axioms Erdos1191.SymmetricPopulation.all_cutoffs
#print axioms Erdos1191.SymmetricPopulation.dichotomy
