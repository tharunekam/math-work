import W51ForcedWordReduction

/-! The closed block is read from its first black date: 110.
The sponsor's zero-boundary cut for a physical 011 column in Rule30PrizeKit
PR 615 supplies the corresponding one-way spatial interpretation. Here the
two-bit padding and its exact exit residues apply to every finite integer row. -/
namespace W51.TripleEscape
open W51.ForcedPacked (tick rows cells)
open W51.ForcedHalf (Evolves)

private def cons (n : Nat) (b : Bool) := 2*n+b.toNat

private theorem low (n : Nat) (b : Bool) : (cons n b).testBit 0=b := by
  rw [Nat.testBit_zero]
  cases b <;> simp [cons,Bool.toNat,Nat.add_mod]

private theorem high (n : Nat) (b : Bool) (j : Nat) :
    (cons n b).testBit (j+1)=n.testBit j := by
  rw [Nat.testBit_succ]
  have eq : cons n b/2=n := by
    cases b with
    | false => change (2*n+0)/2=n; omega
    | true => change (2*n+1)/2=n; omega
  rw [eq]

private theorem in_zero (b : Bool) (n : Nat) :
    (tick b n).testBit 0=xor (n.testBit 1) (n.testBit 0 || b) :=
  (W51.ForcedPacked.physical (fun _ => b) n).1 0

private theorem in_succ (b : Bool) (n j : Nat) :
    (tick b n).testBit (j+1)=xor (n.testBit (j+2)) (n.testBit (j+1) || n.testBit j) :=
  (W51.ForcedPacked.physical (fun _ => b) n).2 0 j

private theorem tick_cons (a b : Bool) (n : Nat) :
    tick a (cons n b)=cons (tick b n) (xor (n.testBit 0) (b || a)) := by
  apply Nat.eq_of_testBit_eq
  intro d
  cases d with
  | zero => simp only [in_zero,high,low]
  | succ j =>
    cases j with
    | zero => simp only [in_succ,in_zero,high,low]
    | succ j => simp only [in_succ,high]

private theorem split_digit (n : Nat) : ∃ q b,n=cons q b := by
  by_cases even : n%2=0
  · exact ⟨n/2,false,by change n=2*(n/2)+0; omega⟩
  · exact ⟨n/2,true,by change n=2*(n/2)+1; omega⟩

private theorem mod4_cons (q : Nat) (b c : Bool) :
    cons (cons q b) c%4=2*b.toNat+c.toNat := by
  cases b <;> cases c <;> simp only [cons,Bool.toNat] <;> omega

private theorem mod8_cons (q : Nat) (a b c : Bool) :
    cons (cons (cons q a) b) c%8=4*a.toNat+2*b.toNat+c.toNat := by
  cases a <;> cases b <;> cases c <;> simp only [cons,Bool.toNat] <;> omega

def drive (t : Nat) : Bool := decide (t%3≠2)
def Hit (n t : Nat) := drive t=true ∧ cells drive n t 0=drive (t+1)
def freeThree (n : Nat) := tick false (tick false (tick false n))
def forcedThree (s : Nat) := tick false (tick true (tick true s))
def good (n : Nat) : Bool := decide (n%8=1 ∨ n%8=4)
def delay (n : Nat) : Nat := if n%8=0 ∨ n%8=5 then 4 else 3

def nextLow : Nat → Nat
  | 0 => 2
  | 1 => 0
  | 2 => 3
  | 3 => 3
  | 4 => 0
  | 5 => 2
  | _ => 1

private theorem padding (n : Nat) : 4*n=cons (cons n false) false := by
  simp only [cons,Bool.toNat]; omega

/-- A forced cycle returns to the padded half exactly in residues 1 and 4.
In those two cases the whole unbounded quotient executes three white steps. -/
theorem transition (n : Nat) :
    forcedThree (4*n)%4=nextLow (n%8) ∧
    (good n=true → forcedThree (4*n)=4*freeThree n) := by
  obtain ⟨q,c,rfl⟩ := split_digit n
  obtain ⟨q,b,rfl⟩ := split_digit q
  obtain ⟨q,a,rfl⟩ := split_digit q
  cases a <;> cases b <;> cases c <;>
    simp only [padding,forcedThree,freeThree,good,mod8_cons,tick_cons,low,mod4_cons]
  all_goals first | exact ⟨rfl,fun _ => rfl⟩ | exact ⟨rfl,fun h => by contradiction⟩

def sample (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => freeThree (sample n k)

private theorem clock0 (k : Nat) : drive (3*k)=true := by
  exact decide_eq_true (by omega)
private theorem clock1 (k : Nat) : drive (3*k+1)=true := by
  exact decide_eq_true (by omega)
private theorem clock2 (k : Nat) : drive (3*k+2)=false := by
  exact decide_eq_false (by omega)

private theorem restart (n k : Nat) :
    rows drive n (3*(k+1))=forcedThree (rows drive n (3*k)) := by
  rw [show 3*(k+1)=3*k+3 by omega]
  simp only [rows,clock0,clock1,clock2,forcedThree]

theorem quarters (n k : Nat) (before : ∀ j,j<k → good (sample n j)=true) :
    rows drive (4*n) (3*k)=4*sample n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [restart,ih (fun j hj => before j (by omega))]
    exact (transition (sample n k)).2 (before k (by omega))

private theorem black0 (s k : Nat) : Hit s (3*k) ↔ (rows drive s (3*k)).testBit 0=true := by
  constructor
  · intro found
    exact found.2.trans (clock1 k)
  · intro found
    exact ⟨clock0 k,found.trans (clock1 k).symm⟩

private theorem black1 (s k : Nat) :
    Hit s (3*k+1) ↔ (rows drive s (3*k)).testBit 1=true := by
  change (drive (3*k+1)=true ∧
      (tick (drive (3*k)) (rows drive s (3*k))).testBit 0=drive (3*k+2)) ↔ _
  rw [clock0,clock1,clock2,in_zero]
  cases (rows drive s (3*k)).testBit 0 <;> cases (rows drive s (3*k)).testBit 1 <;> decide

private theorem white (s k : Nat) : ¬Hit s (3*k+2) := by
  intro found
  have first := found.1
  rw [clock2] at first
  contradiction

private theorem quotient_bits (s : Nat) :
    (s.testBit 0=true ↔ s%4=1 ∨ s%4=3) ∧
    (s.testBit 1=true ↔ s%4=2 ∨ s%4=3) := by
  obtain ⟨q,c,rfl⟩ := split_digit s
  obtain ⟨q,b,rfl⟩ := split_digit q
  cases b <;> cases c <;> simp only [mod4_cons,high,low] <;> decide

/-- A complete forced block has no witness precisely when its initial
integer is divisible by four. The two nonwhite dates inspect its low pair. -/
theorem block (s k : Nat) :
    (¬Hit s (3*k) ∧ ¬Hit s (3*k+1)) ↔ rows drive s (3*k)%4=0 := by
  rw [black0,black1,(quotient_bits _).1,(quotient_bits _).2]
  omega

private theorem tracks (n k : Nat) (before : ∀ j,j<k → good (sample n j)=true) :
    ∀ t,t<3*(k+1) → ¬Hit (4*n) t := by
  intro t ht
  let j := t/3
  have fits : j≤k := by dsimp [j]; omega
  have eq := quarters n j (fun i hi => before i (by omega))
  have ok := (block (4*n) j).mpr (by rw [eq]; omega)
  have whereAt : t=3*j ∨ t=3*j+1 ∨ t=3*j+2 := by dsimp [j]; omega
  rcases whereAt with h|h|h
  · rw [h]; exact ok.1
  · rw [h]; exact ok.2
  · rw [h]; exact white _ _

/-- The first escaping residue determines the exact first black-time H1
witness, including its offset within the next forced cycle. -/
theorem first_witness (n k : Nat) (before : ∀ j,j<k → good (sample n j)=true)
    (exit : good (sample n k)=false) :
    let age := 3*k+delay (sample n k)
    Hit (4*n) age ∧ ∀ t,t<age → ¬Hit (4*n) t := by
  let z := sample n k
  have qt := quarters n k before
  have lowNext : rows drive (4*n) (3*(k+1))%4=nextLow (z%8) := by
    rw [restart,qt]
    exact (transition z).1
  have earlier := tracks n k before
  have zero := (black0 (4*n) (k+1)).trans (quotient_bits _).1
  have one := (black1 (4*n) (k+1)).trans (quotient_bits _).2
  rw [lowNext] at zero one
  change Hit (4*n) (3*k+delay z) ∧ ∀ t,t<3*k+delay z → ¬Hit (4*n) t
  have outside : ¬(z%8=1 ∨ z%8=4) := by
    change decide (z%8=1 ∨ z%8=4)=false at exit
    exact of_decide_eq_false exit
  by_cases later : z%8=0 ∨ z%8=5
  · have value : nextLow (z%8)=2 := by rcases later with h|h <;> rw [h] <;> rfl
    rw [value] at zero one
    rw [show delay z=4 by simp [delay,later]]
    constructor
    · rw [show 3*k+4=3*(k+1)+1 by omega]
      exact one.mpr (Or.inl rfl)
    · intro t ht
      by_cases past : t<3*(k+1)
      · exact earlier t past
      · rw [show t=3*(k+1) by omega]
        exact fun h => by have impossible := zero.mp h; omega
  · have value : nextLow (z%8)=1 ∨ nextLow (z%8)=3 := by
      have small := Nat.mod_lt z (by decide : 0<8)
      have disj : z%8=2 ∨ z%8=3 ∨ z%8=6 ∨ z%8=7 := by omega
      rcases disj with h|h|h|h <;> rw [h] <;> decide
    rw [show delay z=3 by simp [delay,later]]
    constructor
    · rw [show 3*k+3=3*(k+1) by omega]
      exact zero.mpr value
    · intro t ht
      exact earlier t (by omega)

private theorem first_false (f : Nat → Bool) (k : Nat) (bad : f k=false) :
    ∃ j,(∀ i,i<j → f i=true) ∧ f j=false := by
  classical
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases prior : ∃ i,i<k ∧ f i=false
    · obtain ⟨i,lt,ex⟩ := prior
      exact ih i lt ex
    · refine ⟨k,?_,bad⟩
      intro i lt
      cases h : f i with
      | false => exact False.elim (prior ⟨i,lt,h⟩)
      | true => rfl

/-- This equivalence allows arbitrary initial integers. No future upper
boundary or eastern realizability assumption is needed. -/
theorem padded_iff (n : Nat) :
    (∃ t,Hit (4*n) t) ↔ ∃ k,good (sample n k)=false := by
  classical
  constructor
  · rintro ⟨t,hit⟩
    by_contra no
    have yes (i : Nat) : good (sample n i)=true := by
      cases h : good (sample n i) with
      | false => exact False.elim (no ⟨i,h⟩)
      | true => rfl
    exact tracks n t (fun i _ => yes i) t (by omega) hit
  · rintro ⟨k,off⟩
    obtain ⟨j,earlier,exit⟩ := first_false (fun i => good (sample n i)) k off
    exact ⟨_,(first_witness n j earlier exit).1⟩

theorem all_seeds (s : Nat) :
    (∃ t,Hit s t) ↔ s%4≠0 ∨ ∃ k,good (sample (s/4) k)=false := by
  classical
  by_cases padded : s%4=0
  · have same : s=4*(s/4) := by omega
    constructor
    · rintro ⟨t,yes⟩
      exact Or.inr ((padded_iff _).mp ⟨t,by rwa [←same]⟩)
    · rintro (bad|ok)
      · exact False.elim (bad padded)
      · obtain ⟨t,yes⟩ := (padded_iff _).mpr ok
        exact ⟨t,by rwa [same]⟩
  · constructor
    · exact fun _ => Or.inl padded
    · intro _
      by_contra no
      have never (t : Nat) : ¬Hit s t := fun e => no ⟨t,e⟩
      have h := (block s 0).mp ⟨never _,never _⟩
      exact padded h

private theorem finiteAt {w X} (ev : Evolves w X) (K : Nat)
    (flat : ∀ j,K≤j → X 0 j=false) (a : Nat) : ∀ j,K+a≤j → X a j=false := by
  induction a with
  | zero => exact flat
  | succ a ih =>
    intro j high
    cases j with
    | zero => omega
    | succ j => rw [ev.2,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]; rfl

private theorem periodic_residue (w : Nat → Bool) (rep : ∀ t,w (t+3)=w t) (a t : Nat) :
    w (a+t)=w (a+t%3) := by
  have times (s k : Nat) : w (s+3*k)=w s := by
    induction k with
    | zero => rfl
    | succ k ih => rw [show s+3*(k+1)=s+3*k+3 by omega,rep,ih]
  rw [show a+t=(a+t%3)+3*(t/3) by omega]
  exact times _ _

/-- The original Hee-San H1 target with its period fixed at three. -/
def PeriodThreeH1 : Prop := ∀ (w : Nat → Bool) (X : Nat → Nat → Bool),
  (∀ t,w (t+3)=w t) → (∃ a,w a=true ∧ w (a+1)=true) →
  W51.IsolatedDriver.FiniteRow X → Evolves w X → W51.IsolatedDriver.Witness w X

/-- Resolving all p=3 adjacent-black drivers, all rotations, and every
finitely supported western row is equivalent to escape from two of
the eight residues under three autonomous white-wall updates. -/
theorem period_three_iff : PeriodThreeH1 ↔ ∀ n,∃ k,good (sample n k)=false := by
  classical
  constructor
  · intro all n
    have finite : W51.IsolatedDriver.FiniteRow (cells drive (4*n)) := by
      refine ⟨4*n,?_⟩
      intro j high
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=4*n))
        (Nat.pow_le_pow_of_le (by decide) high))
    have rep (t : Nat) : drive (t+3)=drive t := by simp only [drive,Nat.add_mod_right]
    obtain ⟨t,on,hit⟩ := all drive (cells drive (4*n)) rep ⟨0,rfl,rfl⟩ finite
      (W51.ForcedPacked.physical drive (4*n))
    exact (padded_iff n).mp ⟨t,on,hit⟩
  · intro escapes w X period two fin ev
    obtain ⟨a,b0,b1⟩ := two
    obtain ⟨K,tail⟩ := fin
    let Y (t j : Nat) := X (a+t) j
    let d (t : Nat) := w (a+t)
    have ey : Evolves d Y := by
      constructor
      · intro t
        simpa only [Y,d,←Nat.add_assoc] using ev.1 (a+t)
      · intro t j
        simpa only [Y,←Nat.add_assoc] using ev.2 (a+t) j
    have fy : W51.IsolatedDriver.FiniteRow Y := ⟨K+a,finiteAt ev K tail a⟩
    have transfer (t : Nat) (on : d t=true) (hit : Y t 0=d (t+1)) :
        W51.IsolatedDriver.Witness w X :=
      ⟨a+t,on,by simpa only [Y,d,Nat.add_assoc] using hit⟩
    cases b2 : w (a+2) with
    | false =>
      have same : d=drive := by
        funext t
        change w (a+t)=decide (t%3≠2)
        rw [periodic_residue w period a t]
        have small : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
        rcases small with h|h|h <;> rw [h]
        · exact b0
        · exact b1
        · exact b2
      have event : Evolves drive Y := same ▸ ey
      obtain ⟨s,agree⟩ := W51.ForcedWordReduction.represents drive Y fy event
      obtain ⟨t,on,hit⟩ := (all_seeds s).mpr (Or.inr (escapes _))
      apply transfer t
      · simpa only [same] using on
      · exact (agree t 0).trans (by simpa only [same] using hit)
    | true =>
      have same : d=(fun _ => true) := by
        funext t
        change w (a+t)=true
        rw [periodic_residue w period a t]
        have small : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
        rcases small with h|h|h <;> rw [h]
        · exact b0
        · exact b1
        · exact b2
      have event : Evolves (fun _ => true) Y := same ▸ ey
      obtain ⟨t,_,hit⟩ := W51.ForcedHalf.constant_black_breaks Y event (K+a) (finiteAt ev K tail a)
      apply transfer t
      · rw [same]
      · rw [same]; exact hit

#print axioms transition
#print axioms quarters
#print axioms block
#print axioms first_witness
#print axioms padded_iff
#print axioms all_seeds
#print axioms period_three_iff
end W51.TripleEscape
