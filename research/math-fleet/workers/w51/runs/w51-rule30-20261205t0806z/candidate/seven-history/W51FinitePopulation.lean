import Init

/-! A uniform failure horizon at fixed binary population follows from
pointwise mortality for any closed prefix language. The construction
takes finite maxima, avoiding an appeal to infinite trees. -/
namespace W51.FinitePopulation

def Closed (P : Nat → Nat → Prop) := ∀ n a b, a≤b → P n b → P n a
def Local (P : Nat → Nat → Prop) :=
  ∀ n y m, (∀ j, j<2*m → n.testBit j=y.testBit j) → P n m → P y m
def NoSeed (P : Nat → Nat → Prop) := ∀ n, ¬∀ m, P n m

structure Counts (w : Nat → Nat → Nat) : Prop where
  zero : ∀ n, w n 0=0
  succ : ∀ n h, w n (h+1)=w n h+(n.testBit h).toNat

def peak (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => max (peak f k) (f k)

theorem peak_covers (f : Nat → Nat) (n j : Nat) (hj : j<n) : f j≤peak f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases last : j=n
    · rw [last,peak]; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

def deadline (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | a+1 =>
    let h := deadline f a
    max h (peak f (2^(2*h)))

theorem monotone {w} (c : Counts w) (n a b : Nat) (le : a≤b) : w n a≤w n b := by
  induction b with
  | zero =>
    have eq : a=0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases top : a=b+1
    · exact top ▸ Nat.le_refl _
    · have less := ih (by omega)
      rw [c.succ]
      omega

private theorem positive_digit {w} (c : Counts w) (n a b j : Nat) (lo : a≤j)
    (hi : j<b) (on : n.testBit j=true) : w n a<w n b := by
  have before := monotone c n a j lo
  have after := monotone c n (j+1) b (by omega)
  rw [c.succ,on] at after
  change w n j+1≤w n b at after
  omega

private theorem count_le_width {w} (c : Counts w) (n H : Nat) : w n H≤H := by
  induction H with
  | zero => rw [c.zero]; exact Nat.le_refl _
  | succ h ih =>
    rw [c.succ]
    cases n.testBit h with
    | false => change w n h+0≤h+1; omega
    | true => change w n h+1≤h+1; omega

theorem count_le_seed {w} (c : Counts w) (n H : Nat) : w n H≤n := by
  induction H with
  | zero => rw [c.zero]; omega
  | succ h ih =>
    by_cases small : h<n
    · exact Nat.le_trans (count_le_width c n (h+1)) (by omega)
    · have big : 2^n≤2^h := Nat.pow_le_pow_of_le (by decide) (by omega)
      have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=n)) big)
      rw [c.succ,off]
      exact ih

/-- Given individual failure times, all survivors through deadline a
already have more than a black cells in that very same initial prefix. -/
theorem uniform {P w} (c : Counts w) (closed : Closed P) (locality : Local P)
    (f : Nat → Nat) (fails : ∀ n, ¬P n (f n)) (a n : Nat) (pass : P n (deadline f a)) :
    a<w n (2*deadline f a) := by
  induction a generalizing n with
  | zero =>
    apply Classical.byContradiction
    intro none
    apply fails 0
    refine locality n 0 (f 0) ?_ pass
    intro j hj
    cases h : n.testBit j with
    | false => simp
    | true =>
      have strict := positive_digit c n 0 (2*f 0) j (by omega) hj h
      rw [c.zero] at strict
      exact False.elim (none strict)
  | succ a ih =>
    let d := deadline f a
    let D := deadline f (a+1)
    have grows : d≤D := Nat.le_max_left _ _
    have lower : a<w n (2*d) := ih n (closed n d D grows pass)
    apply Classical.byContradiction
    intro small
    let y := n%(2^(2*d))
    have size : y<2^(2*d) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have fy : f y≤D := Nat.le_trans (peak_covers f _ _ size) (Nat.le_max_right _ _)
    apply fails y
    apply closed y (f y) D fy
    refine locality n y D ?_ pass
    intro j hj
    change n.testBit j=(n%(2^(2*d))).testBit j
    rw [Nat.testBit_mod_two_pow]
    by_cases low : j<2*d
    · simp [low]
    · cases bit : n.testBit j with
      | false => simp
      | true =>
        have strict := positive_digit c n (2*d) (2*D) j (by omega) hj bit
        change ¬a+1<w n (2*D) at small
        omega

/-- This bound controls the whole accepted horizon, and hence also
any count of distinguished phases among the first m pairs. -/
theorem horizon_of_no_seed {P w} (c : Counts w) (closed : Closed P) (locality : Local P)
    (empty : NoSeed P) : ∃ g : Nat → Nat, ∀ n m, P n m → m<g (w n (2*m)) := by
  classical
  have bad (n : Nat) : ∃ m, ¬P n m := by
    apply Classical.byContradiction
    intro no
    exact empty n (fun m => Classical.byContradiction (fun absent => no ⟨m,absent⟩))
  let f := fun n => Classical.choose (bad n)
  have fails (n : Nat) : ¬P n (f n) := Classical.choose_spec (bad n)
  refine ⟨deadline f,?_⟩
  intro n m pass
  apply Classical.byContradiction
  intro tooLate
  let a := w n (2*m)
  have early : deadline f a≤m := by dsimp only [a]; omega
  have strict := uniform c closed locality f fails a n (closed n _ m early pass)
  have upper := monotone c n (2*deadline f a) (2*m) (by omega)
  change w n (2*m)<w n (2*deadline f a) at strict
  omega

theorem no_seed_iff_horizon {P w} (c : Counts w) (closed : Closed P) (locality : Local P) :
    NoSeed P ↔ ∃ g : Nat → Nat, ∀ n m, P n m → m<g (w n (2*m)) := by
  refine ⟨horizon_of_no_seed c closed locality,?_⟩
  rintro ⟨g,bounded⟩ n forever
  let m := peak g (n+1)
  have ht := bounded n m (forever m)
  have cost := count_le_seed c n (2*m)
  have over := peak_covers g (n+1) (w n (2*m)) (by omega)
  change g (w n (2*m))≤m at over
  omega

theorem distinguished_bound {P w} (c : Counts w) (closed : Closed P) (locality : Local P)
    (empty : NoSeed P) (z : Nat → Nat → Nat) (small : ∀ n m, z n m≤m) :
    ∃ g : Nat → Nat, ∀ n m, P n m → z n m≤g (w n (2*m)) := by
  obtain ⟨g,all⟩ := horizon_of_no_seed c closed locality empty
  exact ⟨g,fun n m h => Nat.le_of_lt (Nat.lt_of_le_of_lt (small n m) (all n m h))⟩

#print axioms peak_covers
#print axioms monotone
#print axioms count_le_seed
#print axioms uniform
#print axioms horizon_of_no_seed
#print axioms no_seed_iff_horizon
#print axioms distinguished_bound
end W51.FinitePopulation
