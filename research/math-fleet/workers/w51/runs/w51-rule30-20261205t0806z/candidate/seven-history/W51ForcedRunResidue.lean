import W51ForcedRunClock

/-! Normalize the start of the R2 search at one black driving run.
If its length is d+1, the whole run has a witness unless the current
finite seed is in one explicit residue class modulo 2^(d+1). The
remaining search starts strictly after that run. -/
namespace W51.ForcedRunResidue

open W51.ForcedPacked W51.ForcedWordReduction W51.InitialValuation W51.ForcedRunClock

def base : Nat → Nat
  | 0 => 1
  | 1 => 0
  | d+2 => 4*base d+2

def factor (d : Nat) := if d%2=0 then 5 else 1

/-- Closed arithmetic description of the least surviving seed. -/
theorem base_value : ∀ d : Nat, 3*base d+2=factor d*2^d
  | 0 => by decide
  | 1 => by decide
  | d+2 => by
    have ih := base_value d
    have parity : factor (d+2)=factor d := by
      unfold factor
      rw [show (d+2)%2=d%2 by omega]
    rw [base,parity,Nat.pow_succ,Nat.pow_succ]
    by_cases value : d%2=0 <;> simp only [factor,value,if_false,if_true] at ih ⊢ <;> omega

theorem base_lt (d : Nat) : base d<2^(d+1) := by
  have value := base_value d
  rw [Nat.pow_succ]
  by_cases even : d%2=0 <;> simp only [factor,even,if_true,if_false] at value <;> omega

private theorem base_exact (d : Nat) : Exact (3*base d+2) d := by
  have value : 3*base d+2=2^d*factor d := (base_value d).trans (Nat.mul_comm _ _)
  refine ⟨⟨factor d,value⟩,?_⟩
  rw [value,Nat.pow_succ,Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)]
  by_cases even : d%2=0 <;> simp only [factor,even,if_true,if_false] <;> decide

private def pattern (d j : Nat) :=
  if j<d then stripe false j else !(stripe false j)

private theorem prefix_iff (n d : Nat) :
    Exact (3*n+2) d ↔ ∀ j, j<d+1 → n.testBit j=pattern d j := by
  have pre := prefix_divides false n d
  have next := prefix_divides false n (d+1)
  constructor
  · rintro ⟨divides,fails⟩ j inside
    have old := pre.mpr divides
    by_cases low : j<d
    · simpa only [pattern,if_pos low] using old j low
    · have eq : j=d := by omega
      subst j
      have differs : n.testBit d≠stripe false d := by
        intro same
        apply fails
        apply next.mp
        intro i hi
        by_cases early : i<d
        · exact old i early
        · rwa [show i=d by omega]
      simp only [pattern,Nat.lt_irrefl,if_false]
      cases x : n.testBit d <;> cases y : stripe false d <;> simp_all
  · intro bits
    refine ⟨pre.mp ?_,?_⟩
    · intro j inside
      simpa only [pattern,if_pos inside] using bits j (by omega)
    · intro more
      have atEnd := (next.mpr more) d (by omega)
      have opposite := bits d (by omega)
      simp only [pattern,Nat.lt_irrefl,if_false,atEnd] at opposite
      cases b : stripe false d <;> simp_all

private theorem same_low (n a k : Nat) (small : a<2^k) :
    n%2^k=a ↔ ∀ j, j<k → n.testBit j=a.testBit j := by
  constructor
  · intro eq j hj
    have same := congrArg (fun y : Nat => y.testBit j) eq
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and] using same
  · intro low
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases inside : j<k
    · simpa only [decide_eq_true inside,Bool.true_and] using low j inside
    · have top : a<2^j := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_of_le (by decide) (by omega))
      rw [decide_eq_false inside,Bool.false_and,Nat.testBit_lt_two_pow top]

/-- A run of d+1 blacks followed by white can survive only in this
single residue class, and every seed in the class survives the run. -/
theorem exact_residue (n d : Nat) :
    Exact (3*n+2) d ↔ n%2^(d+1)=base d := by
  rw [prefix_iff,same_low n (base d) (d+1) (base_lt d)]
  have model := (prefix_iff (base d) d).mp (base_exact d)
  exact ⟨fun bits j small => (bits j small).trans (model j small).symm,
    fun bits j small => (bits j small).trans (model j small)⟩

private theorem restart (w : Nat → Bool) (seed A t : Nat) :
    rows w seed (A+t)=rows (fun j => w (A+j)) (rows w seed A) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change tick (w (A+t)) (rows w seed (A+t))=
      tick (w (A+t)) (rows (fun j => w (A+j)) (rows w seed A) t)
    rw [ih]

/-- One normalized class per leading black-run length. Inputs outside
that class already hit inside the leading run. The all-black driver
cannot occur in a witness-free orbit because its predicted finite run
must end. No least-period or minimal-rotation convention is needed. -/
def Normalized : Prop := ∀ p z d q : Nat, 0<p → 0<z → z<2^p → Run (digit p z) 0 d →
  ∃ t, d<t ∧ Hit (digit p z) (2^(d+1)*q+base d) t

theorem both_iff_normalized : H1 ∧ W51.IsolatedDriver.H2 ↔ Normalized := by
  classical
  rw [both_iff_arithmetic]
  constructor
  · intro solve p z d q positive nonzero size run
    let n := 2^(d+1)*q+base d
    have residue : n%2^(d+1)=base d := by
      rw [show n=2^(d+1)*q+base d by rfl,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (base_lt d)]
    have inner := (first_in_run (digit p z) n 0 d d run ((exact_residue n d).mpr residue)).2.2 rfl
    obtain ⟨t,on,reading⟩ := (W51.ForcedCompanion.separation_iff _ _).mp (solve p z n positive nonzero size)
    have hit : Hit (digit p z) n t := ⟨on,reading⟩
    refine ⟨t,?_,hit⟩
    by_cases early : t≤d
    · exact False.elim (inner t early (by simpa only [Nat.zero_add] using hit))
    · omega
  · intro solve p z seed positive nonzero size
    apply (W51.ForcedCompanion.separation_iff _ _).mpr
    apply Classical.byContradiction
    intro no
    let w := digit p z
    let A := z.log2
    have small : A<p := (Nat.log2_lt (Nat.ne_of_gt nonzero)).mpr size
    have on : w A=true := by
      change z.testBit (A%p)=true
      rw [Nat.mod_eq_of_lt small,Nat.testBit_log2 (Nat.ne_of_gt nonzero)]
    let n := rows w seed A
    let v := fun t : Nat => w (A+t)
    have periodic (t : Nat) : v (t+p)=v t := by
      simp only [v,w,digit,←Nat.add_assoc,Nat.add_mod_right]
    obtain ⟨code,alive,fit,repr⟩ := encoded_nonwhite v p positive periodic ⟨0,by simpa only [v,Nat.add_zero] using on⟩
    obtain ⟨d,valuation⟩ := exact_order_exists (3*n+2) (by omega)
    have safe : ∀ t, ¬Hit w seed t := fun t hit => no ⟨t,hit⟩
    have run := forced_duration w seed A d on valuation safe
    have shifted : Run (digit p code) 0 d := by
      rw [repr]
      simpa only [Run,v,Nat.zero_add,Nat.add_assoc] using run
    let q := n/2^(d+1)
    have split : 2^(d+1)*q+base d=n := by
      rw [←(exact_residue n d).mp valuation]
      exact Nat.div_add_mod n (2^(d+1))
    obtain ⟨t,_,bad⟩ := solve p code d q positive alive fit shifted
    rw [split,Hit,repr] at bad
    apply safe (A+t)
    refine ⟨bad.1,?_⟩
    change (rows w seed (A+t)).testBit 0=w (A+t+1)
    rw [restart]
    simpa only [cells,v,Nat.add_assoc] using bad.2

#print axioms base_value
#print axioms base_lt
#print axioms exact_residue
#print axioms both_iff_normalized
end W51.ForcedRunResidue
