import W51PhaseDegree

namespace W51.DrivenBlock
open W51.BooleanDegree (Signal)
open W51.PhaseDegree (Bounded weaken disjunction integral of_period to_period)

variable (stride : Nat)

def Evolves (X : Nat → Signal) : Prop := ∀ j t,
  X (j+2) (t+1)=xor (X (j+2) t) (X (j+1) t || X j t)

def Repeats (x : Signal) (r : Nat) := W51.PhaseDegree.Repeats stride r x

def Common (X : Nat → Signal) (width r : Nat) := ∀ j, j<width → Repeats stride (X j) r

theorem later {x : Signal} {a b : Nat} (clock : Repeats stride x a) (ab : a≤b) : Repeats stride x b := by
  have pos : 0<2^a := Nat.two_pow_pos _
  have le : (2:Nat)^a≤2^b := Nat.pow_le_pow_right (by decide) ab
  exact to_period b (of_period (b:=stride) (r:=a) clock) (by omega)

private theorem integrated_clock (x a b : Signal) (r : Nat)
    (step : ∀ t, x (t+1)=xor (x t) (a t || b t)) (ha : Repeats stride a r) (hb : Repeats stride b r) :
    Bounded stride (2^r) x := by
  have combined : Repeats stride (fun t => a t || b t) r := fun t => by rw [ha t,hb t]
  have d := integral step (of_period (b:=stride) (r:=r) combined)
  have pos : 0<2^r := Nat.two_pow_pos _
  simpa only [show 2^r-1+1=2^r by omega] using d

/-- The odd-column degree is recorded without truncated subtraction:
d+P ≤ 2·(2^k P)+k. -/
private def Level (X : Nat → Signal) (r k : Nat) : Prop :=
  Bounded stride (2^(r+k)) (X (2*k+1)) ∧ ∃ d,
    Bounded stride d (X (2*k+2)) ∧ d+2^r≤2*2^(r+k)+k

private theorem levels (X : Nat → Signal) (ev : Evolves X) (r : Nat)
    (ha : Repeats stride (X 0) r) (hb : Repeats stride (X 1) r) :
    ∀ k, k≤2^r → Level stride X r k := by
  intro k
  induction k with
  | zero =>
    intro _
    have h := integrated_clock stride (X 2) (X 1) (X 0) r (ev 0) hb ha
    exact ⟨weaken (of_period (b:=stride) (r:=r) hb) (by omega),2^r,h,by omega⟩
  | succ k ih =>
    intro range
    obtain ⟨even,d,odd,hd⟩ := ih (by omega)
    let s := r+k+1
    have twice : 2^s=2*2^(r+k) := by dsimp [s]; rw [Nat.pow_succ,Nat.mul_comm]
    have pos : 0<2^(r+k) := Nat.two_pow_pos _
    have eclock := to_period s even (by rw [twice]; omega)
    have oclock := to_period s odd (by rw [twice]; omega)
    have next := integrated_clock stride (X (2*k+3)) (X (2*k+2)) (X (2*k+1)) s
      (ev (2*k+1)) oclock eclock
    have following := integral (ev (2*k+2)) (disjunction next odd)
    have left : 2*(k+1)+1=2*k+3 := by omega
    have right : 2*(k+1)+2=2*k+4 := by omega
    have idx : r+(k+1)=s := by dsimp [s]; omega
    refine ⟨?_,2^s+d+1,?_,?_⟩
    · simpa only [left,idx] using next
    · simpa only [right] using following
    · rw [idx,twice]
      omega

/-- For every k<2^r, two inputs of period stride·2^r control the next
2k+1 columns at period stride·2^(r+k+1), with any odd or even stride. -/
theorem local_block (X : Nat → Signal) (ev : Evolves X) (r k : Nat) (small : k<2^r)
    (ha : Repeats stride (X 0) r) (hb : Repeats stride (X 1) r) : Common stride X (2*k+3) (r+k+1) := by
  intro j inside
  by_cases zero : j=0
  · subst j
    exact later stride ha (by omega)
  let m := (j-1)/2
  have mm : m≤k := by dsimp [m]; omega
  obtain ⟨even,d,odd,hd⟩ := levels stride X ev r ha hb m (by omega)
  have twice : 2^(r+m+1)=2*2^(r+m) := by rw [Nat.pow_succ,Nat.mul_comm]
  have pos : 0<2^(r+m) := Nat.two_pow_pos _
  have bound : r+m+1≤r+k+1 := by omega
  rcases (show j=2*m+1 ∨ j=2*m+2 by dsimp [m]; omega) with e | e
  · rw [e]
    exact later stride (to_period (r+m+1) even (by rw [twice]; omega)) bound
  · rw [e]
    exact later stride (to_period (r+m+1) odd (by rw [twice]; omega)) bound

theorem extend_block (X : Nat → Signal) (ev : Evolves X) (width r k : Nat)
    (two : 2≤width) (small : k<2^r) (old : Common stride X width r) :
    Common stride X (width+(2*k+1)) (r+(k+1)) := by
  let start := width-2
  let Y (j : Nat) := X (start+j)
  have dynamics : Evolves Y := by
    intro j t
    simpa only [Y,Nat.add_assoc] using ev (start+j) t
  have first : Repeats stride (Y 0) r := by
    apply old
    dsimp [start]
    omega
  have second : Repeats stride (Y 1) r := by
    apply old
    dsimp [start]
    omega
  have full := local_block stride Y dynamics r k small first second
  intro j hj
  by_cases prev : j<width
  · exact later stride (old j prev) (by omega)
  · have index : start+(j-start)=j := by dsimp [start]; omega
    have hit := full (j-start) (by dsimp [start]; omega)
    simpa only [Y,index,Nat.add_assoc] using hit

/-- Repeating the same block advances 2k+1 columns per k+1 clock doublings.
Every subsequent clock still satisfies the block's size hypothesis. -/
theorem blocks (X : Nat → Signal) (ev : Evolves X) (r k : Nat)
    (small : k<2^r) (initial : Common stride X 2 r) (m : Nat) :
    Common stride X (2+m*(2*k+1)) (r+m*(k+1)) := by
  induction m with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero] using initial
  | succ m ih =>
    have up : (2:Nat)^r≤2^(r+m*(k+1)) := Nat.pow_le_pow_right (by decide) (by omega)
    have step := extend_block stride X ev (2+m*(2*k+1)) (r+m*(k+1)) k (by omega)
      (Nat.lt_of_lt_of_le small up) ih
    simpa only [Nat.succ_mul,Nat.add_assoc] using step

theorem quantitative (X : Nat → Signal) (ev : Evolves X) (r k n : Nat)
    (small : k<2^r) (initial : Common stride X 2 r) (rn : r≤n) :
    Common stride X (2+((n-r)/(k+1))*(2*k+1)) n := by
  intro j hj
  have div := Nat.div_mul_le_self (n-r) (k+1)
  exact later stride (blocks stride X ev r k small initial ((n-r)/(k+1)) j hj) (by omega)

/-- Exponent reached after s expansions from the base exponent r. -/
def capacity (r : Nat) : Nat → Nat
  | 0 => r
  | s+1 => capacity r s + 2^(capacity r s)

private theorem capacity_ge (r : Nat) : ∀ s, r+s≤capacity r s
  | 0 => Nat.le_refl _
  | s+1 => by
    have old := capacity_ge r s
    have pos : 0<2^(capacity r s) := Nat.two_pow_pos _
    rw [capacity]
    omega

/-- Every block costs one site relative to two sites per additional clock
exponent. The number of blocks grows on an iterated-exponential scale. -/
theorem adaptive (X : Nat → Signal) (ev : Evolves X) (r width : Nat)
    (two : 2≤width) (base : Common stride X width r) (s n : Nat)
    (lo : r≤n) (hi : n≤capacity r s) :
    Common stride X (width+2*(n-r)-s) n := by
  induction s generalizing n with
  | zero =>
    have eq : n=r := by change n≤r at hi; omega
    subst n
    simpa only [Nat.sub_self,Nat.mul_zero,Nat.add_zero,Nat.sub_zero] using base
  | succ s ih =>
    by_cases earlier : n≤capacity r s
    · intro j hj
      exact ih n lo earlier j (by omega)
    · let a := capacity r s
      let k := n-a-1
      let w := width+2*(a-r)-s
      have big : r+s≤a := capacity_ge r s
      have grow : a<n := by dsimp [a]; omega
      have limit : n≤a+2^a := hi
      have valid : k<2^a := by dsimp [k]; omega
      have enough : 2≤w := by dsimp [w]; omega
      have previous : Common stride X w a := ih a (by omega) (Nat.le_refl _)
      have more := extend_block stride X ev w a k enough valid previous
      have clock : a+(k+1)=n := by dsimp [k]; omega
      have span : w+(2*k+1)=width+2*(n-r)-(s+1) := by dsimp [w,k]; omega
      simpa only [clock,span] using more

#print axioms adaptive
#print axioms local_block
#print axioms extend_block
#print axioms blocks
#print axioms quantitative
end W51.DrivenBlock
