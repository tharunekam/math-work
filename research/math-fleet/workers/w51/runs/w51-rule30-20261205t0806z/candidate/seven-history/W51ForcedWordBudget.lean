import W51ForcedUniversalWord

/-! All nonwhite driving words of all orders p up to L, in a single
physical time window. For x=2^k, the proportion of bad incidences
contributed by order p is at most p/(x-p). Summing this over orders
gives a simultaneous witness when x exceeds L+L(L+1)/2. -/
namespace W51.ForcedWordBudget

open W51.ForcedArithmeticLines W51.ForcedWordCensus W51.ForcedWordReduction
open W51.ForcedPacked W51.ForcedUniversalWord

private theorem total_mono (f g : Nat → Nat) (n : Nat)
    (le : ∀ i, i<n → f i≤g i) : total f n≤total g n := by
  induction n with
  | zero => rfl
  | succ n ih => exact Nat.add_le_add (ih (fun i h => le i (by omega))) (le n (by omega))

private theorem scale (b : Nat) (f : Nat → Nat) (n : Nat) :
    total (fun i => b*f i) n=b*total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total (fun i => b*f i) n+b*f n=b*(total f n+f n)
    rw [ih,Nat.mul_add]

private theorem zeros_all (n : Nat) : total (fun _ => 0) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih]

private theorem extra (w : Nat → Bool) (e h d : Nat) :
    whitesOn w e (h+d)≤whitesOn w e h+d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (if w (e+(h+d)) then whitesOn w e (h+d) else whitesOn w e (h+d)+1)≤_
    cases w (e+(h+d)) <;> simp_all <;> omega

def wordMass (p z e h : Nat) :=
  if z=0 then 0 else 2^(whitesOn (digit p z) e h)

def levelMass (p e h : Nat) := total (fun z => wordMass p z e h) (2^p)

private theorem expand_level (p e h d : Nat) :
    levelMass p e (h+d)≤2^d*levelMass p e h := by
  rw [levelMass,levelMass,←scale]
  apply total_mono
  intro z _
  by_cases empty : z=0
  · simp [wordMass,empty]
  · have bits := Nat.pow_le_pow_of_le (by decide : 0<2) (extra (digit p z) e h d)
    rw [Nat.pow_add,Nat.mul_comm] at bits
    simpa only [wordMass,if_neg empty] using bits

private theorem one_level (p e k : Nat) :
    levelMass p e (k*p)+2^(k*p)=(2^k+1)^p := by
  have base := nonwhite_census p 0 e 1 k (by decide)
  have single (z : Nat) : survivors p z 0 e 1 k=2^(whitesOn (digit p z) e (k*p)) :=
    exact_interval (digit p z) 0 e 1 (k*p) (by decide)
  simpa only [levelMass,wordMass,single] using base

/-- An integer bound for each order at every common horizon k*L. -/
theorem order_bound (p e k L : Nat) (fit : p≤L) (room : L≤2^k) :
    (2^k-L)*levelMass p e (k*L)≤p*2^(k*L) := by
  let x := 2^k
  let B := 2^(k*p)
  let M := levelMass p e (k*p)
  have pfit : p≤x := Nat.le_trans fit room
  have base : (x-p)*M≤p*B := by
    have cert := product_bound x p pfit
    have census : M+B=(x+1)^p := one_level p e k
    have pow : x^p=B := by simp only [x,B,Nat.pow_mul]
    rw [Nat.pow_succ,←census,Nat.mul_add,pow] at cert
    have split : B*x=(x-p)*B+p*B := by
      rw [←Nat.add_mul,Nat.sub_add_cancel pfit,Nat.mul_comm]
    rw [split] at cert
    omega
  let d := k*(L-p)
  have horizon : k*L=k*p+d := by
    dsimp only [d]
    rw [←Nat.mul_add,show p+(L-p)=L by omega]
  have full := expand_level p e (k*p) d
  have smaller : x-L≤x-p := by omega
  have aligned := Nat.le_trans (Nat.mul_le_mul_right M smaller) base
  rw [horizon,Nat.pow_add]
  calc
    (x-L)*levelMass p e (k*p+d)≤(x-L)*(2^d*M) := Nat.mul_le_mul_left _ full
    _ = 2^d*((x-L)*M) := Nat.mul_left_comm _ _ _
    _ ≤ 2^d*(p*B) := Nat.mul_le_mul_left _ aligned
    _ = p*(2^(k*p)*2^d) := by
      rw [Nat.mul_left_comm,Nat.mul_comm (2^d) B]

def triangle : Nat → Nat
  | 0 => 0
  | L+1 => triangle L+(L+1)

theorem triangle_exact (L : Nat) : 2*triangle L=L*(L+1) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [triangle,Nat.mul_add,ih,Nat.mul_succ (L+1) (L+1),Nat.succ_mul L (L+1)]
    omega

def mass (L e h : Nat) := total (fun j => levelMass (j+1) e h) L

/-- Uniform bound for all encoded words of periods 1 through L.
The total counts a seed once for each surviving encoded word. -/
theorem interval_bound (L e k : Nat) (room : L≤2^k) :
    (2^k-L)*mass L e (k*L)≤triangle L*2^(k*L) := by
  have bound (n : Nat) (within : n≤L) :
      (2^k-L)*mass n e (k*L)≤triangle n*2^(k*L) := by
    induction n with
    | zero => simp [mass,total,triangle]
    | succ n ih =>
      change (2^k-L)*(mass n e (k*L)+levelMass (n+1) e (k*L))≤
        (triangle n+(n+1))*2^(k*L)
      rw [Nat.mul_add,Nat.add_mul]
      exact Nat.add_le_add (ih (by omega)) (order_bound (n+1) e k L within room)
  exact bound L (Nat.le_refl _)

private def indicator (p z a e m h i : Nat) :=
  if z=0 then 0 else (keep (digit p z) (a+(2^e*m)*i) e h).toNat

private def badOrder (p a e m h i : Nat) :=
  total (fun z => indicator p z a e m h i) (2^p)

private def bad (L a e m h i : Nat) := total (fun j => badOrder (j+1) a e m h i) L

private theorem census (L a e m h : Nat) (odd : m%2=1) :
    total (bad L a e m h) (2^h)=mass L e h := by
  have byWord (p z : Nat) : total (indicator p z a e m h) (2^h)=wordMass p z e h := by
    by_cases empty : z=0
    · simpa only [indicator,wordMass,empty,if_true] using zeros_all (2^h)
    · simpa only [indicator,wordMass,if_neg empty] using exact_interval (digit p z) a e m h odd
  have byOrder (p : Nat) : total (badOrder p a e m h) (2^h)=levelMass p e h := by
    have eq := exchange (fun z => indicator p z a e m h) (2^p) (2^h)
    simp only [byWord] at eq
    exact eq.symm
  have eq := exchange (fun j => badOrder (j+1) a e m h) L (2^h)
  simp only [byOrder] at eq
  exact eq.symm

/-- A single seed tests every nonwhite periodic driver whose period
is at most L, all by age e+k*L-1. The sufficient condition on k is
2^k > L + L(L+1)/2. -/
theorem common (L a e m k : Nat) (odd : m%2=1) (enough : L+triangle L<2^k) :
    ∃ i, i<2^(k*L) ∧ ∀ p, 0<p → p≤L → ∀ w : Nat → Bool,
      (∀ t, w (t+p)=w t) → (∃ t, w t=true) → ∃ t, e≤t ∧ t<e+k*L ∧
      w t=true ∧ cells w (a+(2^e*m)*i) t 0=w (t+1) := by
  classical
  let h := k*L
  have few : total (bad L a e m h) (2^h)<2^h := by
    rw [census _ _ _ _ _ odd]
    have bound := interval_bound L e k (by omega)
    change (2^k-L)*mass L e h≤triangle L*2^h at bound
    by_cases large : 2^h≤mass L e h
    · have low := Nat.mul_le_mul_left (2^k-L) large
      have strict := Nat.mul_lt_mul_of_pos_right (show triangle L<2^k-L by omega) (Nat.two_pow_pos h)
      omega
    · omega
  obtain ⟨i,inside,zero⟩ := zero_of_sparse _ _ few
  refine ⟨i,inside,?_⟩
  intro p pos fit w periodic black
  obtain ⟨z,on,small,repr⟩ := encoded_nonwhite w p pos periodic black
  have rank := member_bound (fun j => badOrder (j+1) a e m h i) L (p-1) (by omega)
  change badOrder (p-1+1) a e m h i≤bad L a e m h i at rank
  rw [show p-1+1=p by omega,zero] at rank
  have bound := member_bound (fun u => indicator p u a e m h i) (2^p) z small
  change indicator p z a e m h i≤badOrder p a e m h i at bound
  have none := Nat.le_trans bound rank
  rw [indicator,if_neg (Nat.ne_of_gt on),repr] at none
  apply Classical.byContradiction
  intro no
  have survives := (keep_true_iff w (a+(2^e*m)*i) e h).mpr
    (fun t lo hi active equal => no ⟨t,lo,hi,active,equal⟩)
  rw [survives] at none
  exact (by decide : ¬(true.toNat≤0)) none

#print axioms order_bound
#print axioms triangle_exact
#print axioms interval_bound
#print axioms common
end W51.ForcedWordBudget
