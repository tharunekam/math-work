import W51ForcedDensity
import W51ForcedWordReduction

/-! Exact number of ordered driver/seed pairs that avoid an R2 witness
through K ticks, summed over every nonzero p-bit driver. A white phase
with s visits has 2^s independent readings. A black phase has just
one. W51.ForcedRanks.exact_number is the bijection onto actual western
initial rows for each individual word. -/
namespace W51.ForcedPairCensus

open W51.ForcedRanks W51.ForcedWordReduction

private def weight (visits : Nat → Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | k+1,z => weight visits k z * (if z.testBit k then 1 else 2^(visits k))

private def total (visits : Nat → Nat) (p : Nat) : Nat :=
  ((List.range (2^p)).map (weight visits p)).sum

private def alphabet (visits : Nat → Nat) : Nat → Nat
  | 0 => 1
  | p+1 => alphabet visits p*(2^(visits p)+1)

private theorem same_weight (visits : Nat → Nat) (p z y : Nat)
    (agree : ∀ i, i<p → z.testBit i=y.testBit i) : weight visits p z=weight visits p y := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [weight,weight,ih (fun i small => agree i (by omega)),agree p (by omega)]

private theorem scale (ns : List Nat) (c : Nat) :
    (ns.map (fun n => n*c)).sum=ns.sum*c := by
  induction ns with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.add_mul]

private theorem count (visits : Nat → Nat) (p : Nat) : total visits p=alphabet visits p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    let B := 2^p
    let ns := List.range B
    have old : ns.map (weight visits (p+1))=(ns.map (weight visits p)).map (fun n => n*2^(visits p)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro z inRange
      have small : z<2^p := List.mem_range.mp inRange
      change weight visits p z*(if z.testBit p then 1 else 2^(visits p))=weight visits p z*2^(visits p)
      rw [Nat.testBit_lt_two_pow small] <;> rfl
    have newer : (ns.map (B+·)).map (weight visits (p+1))=ns.map (weight visits p) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro z inRange
      have small : z<2^p := List.mem_range.mp inRange
      have splitBit (i : Nat) := Nat.testBit_two_pow_mul_add 1 small i
      simp only [Nat.mul_one] at splitBit
      have bits (i : Nat) (early : i<p) : (B+z).testBit i=z.testBit i := by
        simpa only [B,if_pos early] using splitBit i
      have top : (B+z).testBit p=true := by
        simpa only [B,if_neg (Nat.lt_irrefl p),Nat.sub_self] using splitBit p
      change weight visits p (B+z)*(if (B+z).testBit p then 1 else 2^(visits p))=weight visits p z
      rw [same_weight visits p (B+z) z bits,top] <;> simp
    change ((List.range (2^(p+1))).map (weight visits (p+1))).sum=alphabet visits p*(2^(visits p)+1)
    have twice : 2^(p+1)=B+B := by rw [Nat.pow_succ]; dsimp only [B]; omega
    rw [twice,List.range_add,List.map_append,List.sum_append]
    change (ns.map (weight visits (p+1))).sum+((ns.map (B+·)).map (weight visits (p+1))).sum=_
    rw [old,newer,scale]
    change total visits p*2^(visits p)+total visits p=_
    rw [ih,Nat.mul_add,Nat.mul_one]

private def visits (m r i : Nat) := if i<r then m+1 else m

private theorem weighted (m r p z : Nat) : weight (visits m r) p z=
    2^(m*whites z.testBit p+whites z.testBit (min p r)) := by
  induction p with
  | zero => simp only [weight,Nat.zero_min,whites,Nat.mul_zero,Nat.zero_add,Nat.pow_zero]
  | succ p ih =>
    rw [weight,ih]
    by_cases early : p<r
    · rw [Nat.min_eq_left (by omega : p≤r),Nat.min_eq_left (by omega : p+1≤r)]
      cases e : z.testBit p with
      | false =>
        simp only [e,Bool.false_eq_true,if_false,whites,visits,if_pos early,←Nat.pow_add,Nat.mul_add,Nat.mul_one]
        congr 1 <;> omega
      | true => simp only [e,if_true,whites,Nat.mul_one]
    · rw [Nat.min_eq_right (by omega : r≤p),Nat.min_eq_right (by omega : r≤p+1)]
      cases e : z.testBit p with
      | false =>
        simp only [e,Bool.false_eq_true,if_false,whites,visits,if_neg early,←Nat.pow_add,Nat.mul_add,Nat.mul_one]
        congr 1 <;> omega
      | true => simp only [e,if_true,whites,Nat.mul_one]

private theorem product (m r p : Nat) : alphabet (visits m r) p=
    (2^(m+1)+1)^(min p r)*(2^m+1)^(p-r) := by
  induction p with
  | zero => simp only [alphabet,Nat.zero_min,Nat.zero_sub,Nat.pow_zero,Nat.one_mul]
  | succ p ih =>
    rw [alphabet,ih]
    by_cases early : p<r
    · rw [Nat.min_eq_left (by omega : p≤r),Nat.min_eq_left (by omega : p+1≤r),
        show p-r=0 by omega,show p+1-r=0 by omega,visits,if_pos early]
      simp only [Nat.pow_zero,Nat.mul_one,Nat.pow_succ]
    · rw [Nat.min_eq_right (by omega : r≤p),Nat.min_eq_right (by omega : r≤p+1),
        show p+1-r=p-r+1 by omega,visits,if_neg early,Nat.pow_succ,Nat.mul_assoc]

private theorem white_agreement (v w : Nat → Bool) (n : Nat) (same : ∀ i, i<n → v i=w i) :
    whites v n=whites w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if v n then whites v n else whites v n+1)=(if w n then whites w n else whites w n+1)
    rw [same n (by omega),ih (fun i hi => same i (by omega))]

/-- Number of actual legal finite west rows for the fixed p-bit driver
z, by the inverse western-prefix and phase-rank maps. -/
def rowCount (p z K : Nat) := (2:Nat)^(whites (digit p z) K)

private theorem count_for_word (m r p z : Nat) (small : r<p) :
    rowCount p z (m*p+r)=weight (visits m r) p z := by
  have positive : 0<p := by omega
  have periodic (t : Nat) : digit p z (t+p)=digit p z t := by simp only [digit,Nat.add_mod_right]
  have whole : (m*p+r)/p=m := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ positive,Nat.div_eq_of_lt small,Nat.zero_add]
  have rem : (m*p+r)%p=r := by rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt small]
  have localEq (n : Nat) (fit : n≤p) : whites (digit p z) n=whites z.testBit n :=
    white_agreement _ _ _ (fun i hi => by unfold digit; rw [Nat.mod_eq_of_lt (by omega)])
  rw [rowCount,W51.ForcedDensity.exact_periodic_count (digit p z) p periodic,whole,rem,
      localEq p (Nat.le_refl _),localEq r (by omega),weighted,Nat.min_eq_right (by omega)]

/-- Includes the all-white word, which contributes all 2^K finite
western rows. Two copies of the same periodic driver with different
coded periods are counted separately whenever the period is varied. -/
theorem all_pairs (m r p : Nat) (small : r<p) :
    ((List.range (2^p)).map (fun z => rowCount p z (m*p+r))).sum=
      (2^(m+1)+1)^r*(2^m+1)^(p-r) := by
  have same : (List.range (2^p)).map (fun z => rowCount p z (m*p+r))=
      (List.range (2^p)).map (weight (visits m r) p) :=
    List.map_congr_left (fun z _ => count_for_word m r p z small)
  rw [same]
  change total (visits m r) p=_
  rw [count,product,Nat.min_eq_right (by omega)]

private theorem zero_word (p K : Nat) : rowCount p 0 K=2^K := by
  have totalWhite (n : Nat) : whites (digit p 0) n=n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have off : digit p 0 n=false := Nat.zero_testBit _
      simp only [whites,off,Bool.false_eq_true,if_false,ih]
  exact congrArg (fun n => (2:Nat)^n) (totalWhite K)

/-- Exact number of nonzero-word/seed pairs avoiding an R2 witness
at every time t<K. All 2^p−1 words occur, including imprimitive words. -/
theorem nonwhite_pairs (m r p : Nat) (small : r<p) :
    (((List.range (2^p-1)).map Nat.succ).map (fun z => rowCount p z (m*p+r))).sum=
      (2^(m+1)+1)^r*(2^m+1)^(p-r)-2^(m*p+r) := by
  have positive : 0<2^p := Nat.two_pow_pos _
  have words : List.range (2^p)=0::(List.range (2^p-1)).map Nat.succ := by
    conv => lhs; rw [show 2^p=(2^p-1)+1 by omega]
    exact List.range_succ_eq_map
  have eq := all_pairs m r p small
  rw [words,List.map_cons,List.sum_cons,zero_word] at eq
  omega

/-- List all legal initial western rows for one nonzero p-bit word.
The same row may reappear with a different word in the combined list. -/
private def rowsFor (p z K : Nat) : List (Fin K → Bool) :=
  (List.finRange (rowCount p z K)).map (row (digit p z) K)

private def drivers (p : Nat) := (List.range (2^p-1)).map Nat.succ

def candidates (p K : Nat) : List (Fin K → Bool) :=
  (drivers p).flatMap (fun z => rowsFor p z K)

private theorem in_drivers (p z : Nat) : z∈drivers p ↔ 0<z ∧ z<2^p := by
  constructor
  · intro hz
    obtain ⟨v,small,eq⟩ := List.mem_map.mp hz
    have bound := List.mem_range.mp small
    omega
  · rintro ⟨pos,small⟩
    apply List.mem_map.mpr
    exact ⟨z-1,List.mem_range.mpr (by omega),by omega⟩

theorem listed (p K : Nat) (a : Fin K → Bool) : a∈candidates p K ↔
    ∃ z, 0<z ∧ z<2^p ∧ ∀ i : Fin K, digit p z i.val=true →
      W51.ForcedPrefixes.encode (digit p z) K a i≠digit p z (i.val+1) := by
  constructor
  · intro hit
    obtain ⟨z,hz,inside⟩ := List.mem_flatMap.mp hit
    obtain ⟨c,_,eq⟩ := List.mem_map.mp inside
    obtain ⟨pos,small⟩ := (in_drivers p z).mp hz
    exact ⟨z,pos,small,fun i on => by rw [←eq]; exact row_obeys _ K c i on⟩
  · rintro ⟨z,pos,small,law⟩
    apply List.mem_flatMap.mpr
    refine ⟨z,(in_drivers p z).mpr ⟨pos,small⟩,?_⟩
    exact List.mem_map.mpr ⟨code (digit p z) K a,List.mem_finRange _,row_code _ K a law⟩

def budget (p K : Nat) :=
  (2^(K/p+1)+1)^(K%p)*(2^(K/p)+1)^(p-K%p)-2^K

theorem candidate_length (p K : Nat) (positive : 0<p) :
    (candidates p K).length=budget p K := by
  have eq := nonwhite_pairs (K/p) (K%p) p (Nat.mod_lt _ positive)
  have restore : (K/p)*p+K%p=K := by
    rw [Nat.add_comm]
    exact Nat.mod_add_div' K p
  rw [restore] at eq
  simpa only [candidates,drivers,List.length_flatMap,rowsFor,List.length_map,List.length_finRange,budget] using eq

def bounded (P K : Nat) : List (Fin K → Bool) :=
  (List.range P).flatMap (fun v => candidates (v+1) K)

theorem bounded_length (P K : Nat) :
    (bounded P K).length=((List.range P).map (fun v => budget (v+1) K)).sum := by
  rw [bounded,List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro v _
  exact candidate_length (v+1) K (by omega)

/-- Every western row outside the explicit list yields a genuine
R2 witness before K under every nonzero word of period at most P. -/
theorem simultaneous (P K : Nat) (a : Fin K → Bool) (outside : a∉bounded P K)
    (p z : Nat) (positive : 0<p) (bound : p≤P) (nonzero : 0<z) (fit : z<2^p) :
    ∃ i : Fin K, digit p z i.val=true ∧
      W51.ForcedPrefixes.encode (digit p z) K a i=digit p z (i.val+1) := by
  apply Classical.byContradiction
  intro none
  apply outside
  apply List.mem_flatMap.mpr
  refine ⟨p-1,List.mem_range.mpr (by omega),?_⟩
  rw [show p-1+1=p by omega]
  apply (listed p K a).mpr
  exact ⟨z,nonzero,fit,fun i on eq => none ⟨i,on,eq⟩⟩

/-- The same witness is a reading of the actual packed Rule 30 western
half. This covers every extension of an unlisted low-K-bit row. -/
theorem integer_witness (P K n : Nat) (outside : (fun i : Fin K => n.testBit i.val)∉bounded P K)
    (p z : Nat) (positive : 0<p) (bound : p≤P) (nonzero : 0<z) (fit : z<2^p) :
    ∃ t, t<K ∧ digit p z t=true ∧ W51.ForcedPacked.cells (digit p z) n t 0=digit p z (t+1) := by
  let a : Fin K → Bool := fun i => n.testBit i.val
  obtain ⟨i,on,eq⟩ := simultaneous P K a outside p z positive bound nonzero fit
  have agree := W51.ForcedPrefixes.prefix_local
    (W51.ForcedHalf.simulate_evolves (digit p z) (W51.ForcedPrefixes.pad a))
    (W51.ForcedPacked.physical (digit p z) n) K
    (fun j hj => by
      change (if h : j<K then a ⟨j,h⟩ else false)=n.testBit j
      rw [dif_pos hj]
      rfl)
    i.val 0 (by have small := i.isLt; omega)
  exact ⟨i.val,i.isLt,on,agree.symm.trans eq⟩

/-- At most 1424 rows per million can fail this simultaneous
512-tick test over all nonzero words of all 32 permitted periods. -/
theorem bound_512 : 1000000*(bounded 32 512).length<1424*2^512 := by
  rw [bounded_length]
  decide +kernel

/-- Each phase multiplies the number of surviving pairs by x+1
and the number of rows for a white driver by x. This elementary
product estimate avoids a loss of 2^p in the uniform union bound. -/
private theorem product_bound (v : Nat → Nat) (B p : Nat) (room : p≤B)
    (lower : ∀ i, i<p → B≤2^(v i)) :
    (B-p)*alphabet v p≤B*weight v p 0 := by
  induction p with
  | zero => simp only [Nat.sub_zero,alphabet,weight,Nat.mul_one,Nat.le_refl]
  | succ p ih =>
    have old := ih (by omega) (fun i small => lower i (by omega))
    let x := 2^(v p)
    have xlarge : B≤x := lower p (by omega)
    have micro : (B-(p+1))*(x+1)≤(B-p)*x := by
      have splitB : B-p=B-(p+1)+1 := by omega
      rw [splitB,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      omega
    change (B-(p+1))*(alphabet v p*(x+1))≤
      B*(weight v p 0*(if (0:Nat).testBit p then 1 else x))
    rw [Nat.zero_testBit] <;> change _≤B*(weight v p 0*x)
    calc
      _ = ((B-(p+1))*(x+1))*alphabet v p := by ac_rfl
      _ ≤ ((B-p)*x)*alphabet v p := Nat.mul_le_mul_right _ micro
      _ = ((B-p)*alphabet v p)*x := by ac_rfl
      _ ≤ (B*weight v p 0)*x := Nat.mul_le_mul_right x old
      _ = _ := Nat.mul_assoc _ _ _

theorem budget_bound (p m K : Nat) (positive : 0<p) (width : m*p≤K) (enough : p≤2^m) :
    (2^m-p)*budget p K≤p*2^K := by
  let v := visits (K/p) (K%p)
  have rem := Nat.mod_lt K positive
  have restore : (K/p)*p+K%p=K := by rw [Nat.add_comm]; exact Nat.mod_add_div' K p
  have volume : weight v p 0=2^K := by
    have eq := count_for_word (K/p) (K%p) p 0 rem
    rw [restore,zero_word] at eq
    exact eq.symm
  have area : alphabet v p=(2^(K/p+1)+1)^(K%p)*(2^(K/p)+1)^(p-K%p) := by
    simpa only [v,Nat.min_eq_right (by omega : K%p≤p)] using product (K/p) (K%p) p
  have positiveArea := product_bound v (2^m) p enough (fun i _ => by
    apply Nat.pow_le_pow_of_le (by decide)
    have minVisits : m≤K/p := (Nat.le_div_iff_mul_le positive).mpr width
    dsimp [v,visits]
    split <;> omega)
  rw [volume,area] at positiveArea
  have subtract := Nat.sub_le_sub_right positiveArea ((2^m-p)*2^K)
  rw [←Nat.mul_sub_left_distrib,←Nat.sub_mul,show 2^m-(2^m-p)=p by omega] at subtract
  exact subtract

/-- Uniform bound on the explicit simultaneous exception list. The
horizon condition is m visits per phase at the largest possible period. -/
theorem simultaneous_budget (P m K : Nat) (width : m*P≤K) (enough : P≤2^m) :
    (2^m-P)*(bounded P K).length≤P*P*2^K := by
  have one (v : Nat) (small : v<P) : (2^m-P)*budget (v+1) K≤P*2^K := by
    have valid := budget_bound (v+1) m K (by omega)
      (Nat.le_trans (Nat.mul_le_mul_left m (by omega)) width) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (show 2^m-P≤2^m-(v+1) by omega))
      (Nat.le_trans valid (Nat.mul_le_mul_right _ (by omega)))
  have partialSum (n : Nat) (small : n≤P) :
      (2^m-P)*((List.range n).map (fun v => budget (v+1) K)).sum≤n*(P*2^K) := by
    induction n with
    | zero => simp only [List.range_zero,List.map_nil,List.sum_nil,Nat.mul_zero,Nat.zero_mul,Nat.le_refl]
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.sum_append]
      change (2^m-P)*(((List.range n).map (fun v => budget (v+1) K)).sum+(budget (n+1) K+0))≤_
      rw [Nat.add_zero,Nat.mul_add,Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (one n (by omega))
  rw [bounded_length,Nat.mul_assoc]
  exact partialSum P (Nat.le_refl _)

/-- For periods through 2^s, every horizon K≥2^s(2s+c+1) leaves
at most a 2^(-c) fraction of possible low rows in the explicit
exception list. The estimate holds at all later horizons as well. -/
theorem dyadic_density (s c K : Nat) (width : (2*s+c+1)*2^s≤K) :
    2^c*(bounded (2^s) K).length≤2^K := by
  let P := 2^s
  let V := 2^(2*s+c)
  have big : P≤V := Nat.pow_le_pow_of_le (by decide) (show s≤2*s+c by omega)
  have twice : 2^(2*s+c+1)=V+V := by rw [Nat.pow_succ]; dsimp only [V]; omega
  have factor : V=P*P*2^c := by
    change 2^(2*s+c)=2^s*2^s*2^c
    rw [Nat.pow_add,show 2*s=s+s by omega,Nat.pow_add]
  have common := simultaneous_budget P (2*s+c+1) K width (by rw [twice]; omega)
  have base : V≤2^(2*s+c+1)-P := by rw [twice]; omega
  have small := Nat.le_trans (Nat.mul_le_mul_right (bounded P K).length base) common
  rw [factor,Nat.mul_assoc (P*P)] at small
  exact Nat.le_of_mul_le_mul_left small (Nat.mul_pos (Nat.two_pow_pos s) (Nat.two_pow_pos s))

#print axioms budget_bound
#print axioms simultaneous_budget
#print axioms dyadic_density
#print axioms listed
#print axioms candidate_length
#print axioms bounded_length
#print axioms simultaneous
#print axioms integer_witness
#print axioms bound_512
#print axioms all_pairs
#print axioms nonwhite_pairs
end W51.ForcedPairCensus
