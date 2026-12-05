import Cuts92

/-! An exact 23-cell quota search for crossing extremal pairs on 92 positions. -/
namespace Green17Upper.Quota92

def Behind (f : Nat → Bool) (i left : Nat) : Prop :=
  ∀ j, left.testBit j = true → 0 < j ∧ j ≤ i ∧ f (i-j) = true

def Blocked (f : Nat → Bool) (w i blocked : Nat) : Prop :=
  ∀ j, i+j < w → blocked.testBit j = true → f (i+j) = false

theorem behind_shift {f i left} (old : Behind f i left) :
    Behind f (i+1) (left <<< 1) := by
  intro j h
  rw [Nat.testBit_shiftLeft] at h
  cases j with
  | zero => simp at h
  | succ j =>
    simp only [Nat.le_add_left, decide_true, Bool.true_and, Nat.add_sub_cancel] at h
    have ⟨hp, hl, red⟩ := old j h
    exact ⟨by omega,by omega,by rwa [show i+1-(j+1)=i-j by omega]⟩

theorem behind_select {f i left} (old : Behind f i left) (red : f i = true) :
    Behind f (i+1) ((left <<< 1) ||| 2) := by
  intro j h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with before | now
  · exact behind_shift old _ before
  · change (2^1 : Nat).testBit j = true at now
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at now
    subst j
    exact ⟨by decide,by omega,by simpa using red⟩

theorem blocked_shift {f w i blocked} (old : Blocked f w i blocked) :
    Blocked f w (i+1) (blocked >>> 1) := by
  intro j limit h
  rw [Nat.testBit_shiftRight] at h
  rw [Nat.add_assoc] at limit ⊢
  exact old _ limit h

theorem blocked_select {f w i left blocked} (free : NoAP f w)
    (old : Blocked f w i blocked) (behind : Behind f i left) (red : f i = true) :
    Blocked f w (i+1) ((blocked ||| left) >>> 1) := by
  intro j limit h
  rw [Nat.testBit_shiftRight,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with ban | previous
  · rw [Nat.add_assoc] at limit ⊢
    exact old _ limit ban
  · have ⟨dp,le,first⟩ := behind (1+j) previous
    cases last : f (i+1+j) with
    | false => rfl
    | true =>
      apply False.elim
      apply free (i-(1+j)) (1+j) dp (by omega) first
      · rwa [show i-(1+j)+(1+j)=i by omega]
      · rwa [show i-(1+j)+2*(1+j)=i+1+j by omega]


def available : Nat → Nat → Nat
  | 0, _ => 0
  | n+1,b => (if b.testBit 0 then 0 else 1) + available n (b >>> 1)

theorem available_bound {f w i blocked} (n : Nat) (limit : i+n≤w)
    (ban : Blocked f w i blocked) : tally f i n ≤ available n blocked := by
  induction n generalizing i blocked with
  | zero => simp [tally,available]
  | succ n ih =>
    have tail := ih (i:=i+1) (blocked:=blocked >>> 1) (by omega) (blocked_shift ban)
    cases bit : blocked.testBit 0 with
    | false => cases val : f i <;> simp [available,tally,bit,val] <;> omega
    | true =>
      have blue : f i=false := by simpa using ban 0 (by omega) bit
      simpa [available,tally,bit,blue] using tail

def walk (next : Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool
  | 0,l,b,k => if k=0 then next l b else false
  | n+1,l,b,0 => walk next n (l<<<1) (b>>>1) 0
  | n+1,l,b,k+1 => if available (n+1) b < k+1 then false else
      walk next n (l<<<1) (b>>>1) (k+1) ||
      (!b.testBit 0 && walk next n ((l<<<1)|||2) ((b|||l)>>>1) k)

theorem walk_complete {f w} (free : NoAP f w) (next : Nat → Nat → Bool)
    (n i l b k : Nat) (room : i+n≤w) (behind : Behind f i l) (ban : Blocked f w i b)
    (tgt : k≤tally f i n)
    (done : ∀ x y, Behind f (i+n) x → Blocked f w (i+n) y → next x y=true) :
    walk next n l b k=true := by
  induction n generalizing i l b k with
  | zero =>
    simp only [tally] at tgt
    have eq : k=0 := by omega
    simpa [eq,walk] using done l b behind ban
  | succ n ih =>
    have ep : i+1+n = i+(n+1) := by omega
    have cont : ∀ x y, Behind f (i+1+n) x → Blocked f w (i+1+n) y → next x y=true := by
      simpa only [ep] using done
    cases k with
    | zero =>
      rw [walk]
      exact ih (i+1) _ _ 0 (by omega) (behind_shift behind) (blocked_shift ban) (by omega) cont
    | succ k =>
      have cap := available_bound (n+1) room ban
      have space : ¬ available (n+1) b < k+1 := by omega
      rw [walk,if_neg space,Bool.or_eq_true]
      cases col : f i with
      | false =>
        left
        apply ih (i+1) _ _ _ (by omega) (behind_shift behind) (blocked_shift ban) _ cont
        simpa [tally,col] using tgt
      | true =>
        right
        rw [Bool.and_eq_true]
        constructor
        · cases z : b.testBit 0 with
          | false => rfl
          | true => have blue := ban 0 (by omega) z;simp [col] at blue
        · apply ih (i+1) _ _ _ (by omega) (behind_select behind col) (blocked_select free ban behind col) _ cont
          simp [tally,col] at tgt
          omega

def chain : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | k::ks,l,b => walk (chain ks) 23 l b k

def fits (f : Nat → Bool) (i : Nat) : List Nat → Prop
  | [] => True
  | k::ks => k≤tally f i 23 ∧ fits f (i+23) ks

theorem chain_complete {f w} (free : NoAP f w) (ks : List Nat) (i l b : Nat)
    (room : i+23*ks.length≤w) (behind : Behind f i l) (ban : Blocked f w i b)
    (targets : fits f i ks) : chain ks l b=true := by
  induction ks generalizing i l b with
  | nil => rfl
  | cons k ks ih =>
    have info : k≤tally f i 23 ∧ fits f (i+23) ks := targets
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at room
    apply walk_complete free (chain ks) 23 i l b k (by omega) behind ban info.1
    intro x y h b'
    exact ih (i+23) x y (by omega) h b' info.2

def Rejects (a b : Nat) := ∀ p q : Nat, p≤9 → a-p≤9 → q≤9 → b-q≤9 →
  chain [p,a-p,q,b-q] 0 0=false

theorem crossing (nine : ShortBound) (a b : Nat) (reject : Rejects a b) :
    Segments.Excludes a b := by
  intro f free left right
  have short (i : Nat) (hi : i+23≤92) : tally f i 23≤9 := by
    have h := nine _ (Pair.shift free i 23 hi)
    rwa [shift_tally,Nat.add_zero] at h
  let p := tally f 0 23
  let q := tally f 46 23
  have p9 : p≤9 := short 0 (by decide)
  have q9 : q≤9 := short 46 (by decide)
  have p29 := short 23 (by decide)
  have q29 := short 69 (by decide)
  have eqL : tally f 0 46=p+tally f 23 23 := join_tally f 0 23 23
  have eqR : tally f 46 46=q+tally f 69 23 := join_tally f 46 23 23
  have targets : fits f 0 [p,a-p,q,b-q] := by
    change p≤p ∧ a-p≤tally f 23 23 ∧ q≤q ∧ b-q≤tally f 69 23 ∧ True
    exact ⟨Nat.le_refl _, by omega, Nat.le_refl _, by omega, trivial⟩
  have yes := chain_complete free [p,a-p,q,b-q] 0 0 0 (by change 0+23*4≤92;decide)
    (by intro j h;simp at h) (by intro j _ h;simp at h) targets
  have no := reject p q p9 (by omega) q9 (by omega)
  exact Bool.noConfusion (no.symm.trans yes)

#print axioms walk_complete
#print axioms chain_complete
#print axioms crossing
end Green17Upper.Quota92
