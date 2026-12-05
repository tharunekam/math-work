module
prelude
public import FrontierForbiddenCount
public import FrontierApproximation
public import FrontierMinimax

@[expose] public section
namespace Erdos41.FrontierGreedyGrowth
open FrontierForbiddenCount

def allowed (r : List Nat) (x : Nat) : Bool := decide (x∉r ∧
  (FrontierBitset.blocked r).testBit x=false ∧
  (FrontierExactBitset.twiceMask r).testBit (2*x)=false ∧
  (FrontierBitset.old3 r).testBit (3*x)=false)

theorem allowed_iff {r : List Nat} {s : Nat} (hs : s∈r)
    (valid : PrefixTransplant.B3 (fun a => a∈r)) (x : Nat) :
    allowed r x=true ↔ x∉r ∧ PrefixTransplant.B3 (fun a => a∈x::r) := by
  simp only [allowed,decide_eq_true_eq]
  constructor
  · rintro ⟨fresh,masks⟩
    exact ⟨fresh,(FrontierInsertionIff.insert_any_iff r x s hs valid fresh).mpr masks⟩
  · rintro ⟨fresh,extended⟩
    exact ⟨fresh,(FrontierInsertionIff.insert_any_iff r x s hs valid fresh).mp extended⟩

private theorem scan (p : Nat → Bool) (fuel lo w : Nat) (lower : lo≤w)
    (upper : w<lo+fuel) (yes : p w=true) :
    p (FrontierApproximation.firstFrom p fuel lo)=true ∧
    ∀x,lo≤x → p x=true → FrontierApproximation.firstFrom p fuel lo≤x := by
  induction fuel generalizing lo with
  | zero => omega
  | succ k ih =>
    cases atLo : p lo with
    | true =>
      simp only [FrontierApproximation.firstFrom,atLo,↓reduceIte]
      exact ⟨trivial,fun _ hx _ => hx⟩
    | false =>
      have earlier : lo<w := by
        apply Nat.lt_of_le_of_ne lower
        intro e
        simp [e,yes] at atLo
      obtain ⟨hit,minimal⟩ := ih (lo+1) (by omega) (by omega)
      simp only [FrontierApproximation.firstFrom,atLo,Bool.false_eq_true,↓reduceIte]
      refine ⟨hit,fun x hx px => minimal x ?_ px⟩
      apply Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hx ?_)
      intro e
      simp [←e,atLo] at px

/-- Least natural that can be added to an unordered row while keeping B₃. -/
def pick (r : List Nat) : Nat :=
  FrontierApproximation.firstFrom (allowed r) (polynomial r.length+1) 0

theorem pick_spec {r : List Nat} {s : Nat} (hs : s∈r)
    (valid : PrefixTransplant.B3 (fun a => a∈r)) :
    (pick r∉r ∧ PrefixTransplant.B3 (fun a => a∈pick r::r)) ∧
    pick r≤polynomial r.length ∧
    ∀x,x∉r → PrefixTransplant.B3 (fun a => a∈x::r) → pick r≤x := by
  obtain ⟨w,hw,fresh,extended⟩ := fresh_le hs valid
  have yes := (allowed_iff hs valid w).mpr ⟨fresh,extended⟩
  obtain ⟨hit,minimal⟩ := scan (allowed r) (polynomial r.length+1) 0 w
    (Nat.zero_le _) (by omega) yes
  exact ⟨(allowed_iff hs valid _).mp hit,Nat.le_trans (minimal w (Nat.zero_le _) yes) hw,
    fun x fx vx => minimal x (Nat.zero_le _) ((allowed_iff hs valid x).mpr ⟨fx,vx⟩)⟩

def row : Nat → List Nat
  | 0 => [0]
  | n+1 => pick (row n)::row n

def value : Nat → Nat
  | 0 => 0
  | n+1 => pick (row n)

private theorem seed (n : Nat) : 0∈row n := by
  induction n with
  | zero => simp [row]
  | succ n ih => exact List.mem_cons_of_mem _ ih

private theorem length (n : Nat) : (row n).length=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [row,ih]

theorem valid (n : Nat) : PrefixTransplant.B3 (fun a => a∈row n) := by
  induction n with
  | zero => exact FrontierFeasible.valid 1
  | succ n ih => exact (pick_spec (seed n) ih).1.2

private theorem step (n : Nat) : value n<value (n+1) := by
  cases n with
  | zero =>
    have new := (pick_spec (seed 0) (valid 0)).1.1
    change 0<pick (row 0)
    exact Nat.pos_of_ne_zero (by intro he; rw [he] at new; exact new (seed 0))
  | succ n =>
    let x := pick (row (n+1))
    have ok := (pick_spec (seed (n+1)) (valid (n+1))).1
    have fresh : x∉row n := fun h => ok.1 (List.mem_cons_of_mem _ h)
    have sub (a : Nat) (h : a∈x::row n) : a∈x::row (n+1) := by
      rcases List.mem_cons.mp h with rfl|h
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    have small : PrefixTransplant.B3 (fun a => a∈x::row n) :=
      fun a b ha hb => ok.2 a b (fun z h => sub z (ha z h)) (fun z h => sub z (hb z h))
    have le := (pick_spec (seed n) (valid n)).2.2 x fresh small
    have ne : x≠pick (row n) := by
      intro eq
      apply ok.1
      change x∈pick (row n)::row n
      rw [eq]
      exact List.mem_cons_self
    exact Nat.lt_of_le_of_ne le (Ne.symm ne)

theorem strict (i j : Nat) (lt : i<j) : value i<value j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i=j
    · exact e ▸ step j
    · exact Nat.lt_trans (ih (by omega)) (step j)

theorem value_bound (n : Nat) : value n≤polynomial n := by
  cases n with
  | zero => decide
  | succ n => simpa only [value,length] using (pick_spec (seed n) (valid n)).2.1

private theorem poly (n : Nat) : polynomial n≤(n+1)^5 := by
  simp only [polynomial,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

private theorem present (i n : Nat) (h : i≤n) : value i∈row n := by
  induction n with
  | zero =>
    have e : i=0 := by omega
    simp [e,row,value]
  | succ n ih =>
    by_cases hi : i=n+1
    · simp [hi,row,value]
    · exact List.mem_cons_of_mem _ (ih (by omega))

private theorem cover (l : List Nat) (h : ∀a∈l,∃i,value i=a) :
    ∃n,∀a∈l,∃i,i≤n ∧ value i=a := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨i,hi⟩ := h a (by simp)
    obtain ⟨n,hn⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨max i n,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨i,Nat.le_max_left _ _,hi⟩
    · obtain ⟨j,hj,eq⟩ := hn x hx
      exact ⟨j,Nat.le_trans hj (Nat.le_max_right _ _),eq⟩

theorem infinite_b3 : PrefixTransplant.B3 (fun x => ∃i,value i=x) := by
  intro a b ha hb
  obtain ⟨n,hn⟩ := cover (a++b) (fun z h => (List.mem_append.mp h).elim (ha z) (hb z))
  have sub (z : Nat) (hz : z∈a++b) : z∈row n := by
    obtain ⟨i,le,rfl⟩ := hn z hz
    exact present i n le
  exact valid n a b (fun z hz => sub z (List.mem_append_left _ hz))
    (fun z hz => sub z (List.mem_append_right _ hz))

/-- Under one-based indexing the finite cubic minimax is at most n² at
every rank, proved using the same single infinite greedy B₃ sequence. -/
theorem quadratic (q n : Nat) (hq : 0<q) : FrontierMinimax.numerator q n≤q*n^2 := by
  apply (FrontierMinimax.numerator_iff q n (q*n^2) hq).mpr
  have cap (i : Fin n) : value i.val≤FrontierMinimax.deadline q (q*n^2) (i.val+1) := by
    unfold FrontierMinimax.deadline
    apply (Nat.le_div_iff_mul_le hq).mpr
    have small := Nat.le_trans (value_bound i.val) (poly i.val)
    have le : (i.val+1)^2≤n^2 := Nat.pow_le_pow_left (Nat.succ_le_of_lt i.isLt) _
    have fac : (i.val+1)^5=(i.val+1)^2*(i.val+1)^3 := by rw [←Nat.pow_add]
    rw [fac] at small
    have result := Nat.mul_le_mul_right q (Nat.le_trans small (Nat.mul_le_mul_right ((i.val+1)^3) le))
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using result
  let f : (i : Fin n) → Fin (FrontierMinimax.deadline q (q*n^2) (i.val+1)+1) :=
    fun i => ⟨value i.val,Nat.lt_succ_of_le (cap i)⟩
  refine ⟨f,fun i j h => strict _ _ h,?_⟩
  have sub (a : Nat) (h : ∃i,(f i).val=a) : ∃i,value i=a := by
    obtain ⟨i,he⟩ := h
    exact ⟨i.val,he⟩
  exact fun a b ha hb => infinite_b3 a b (fun z h => sub z (ha z h)) (fun z h => sub z (hb z h))

end Erdos41.FrontierGreedyGrowth
#print axioms Erdos41.FrontierGreedyGrowth.pick_spec
#print axioms Erdos41.FrontierGreedyGrowth.strict
#print axioms Erdos41.FrontierGreedyGrowth.infinite_b3
#print axioms Erdos41.FrontierGreedyGrowth.value_bound
#print axioms Erdos41.FrontierGreedyGrowth.quadratic
