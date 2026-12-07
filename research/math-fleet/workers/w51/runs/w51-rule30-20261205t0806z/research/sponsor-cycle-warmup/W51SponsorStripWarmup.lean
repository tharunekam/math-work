import Ruliology.CellularAutomata.Rule30LongRunTails

/-! At width K the original cyclic strip checker saturates after at most
2^K - 1 complete periods. Its reachable masks start with all 2^K states,
decrease by inclusion and remain nonempty. The finite bound is uniform
in the input word and its period length. -/
namespace W51.SponsorStripWarmup

open Ruliology.CellularAutomata
open Rule30StripCertificates Rule30RunEnvelopes
open Rule30LongRunTails (tailOK tailOK_append)

private def orbit (K : Nat) (w : List Bool) (n : Nat) := iterW K w n (fullSet K)

private theorem back_step (K : Nat) (w : List Bool) (n A : Nat) :
    iterW K w (n+1) A = applyWord K w (iterW K w n A) := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih => exact ih (applyWord K w A)

private theorem next (K : Nat) (w : List Bool) (n : Nat) :
    orbit K w (n+1) = applyWord K w (orbit K w n) := back_step K w n _

private theorem descends (K : Nat) (w : List Bool) (n : Nat) :
    Sub (orbit K w (n+1)) (orbit K w n) := by
  induction n with
  | zero => exact word_full K w
  | succ n ih =>
    have projected := word_mono K ih w
    simpa only [←next K w (n+1),←next K w n] using projected

private theorem later (K : Nat) (w : List Bool) (n a : Nat) :
    Sub (orbit K w (n+a)) (orbit K w n) := by
  induction a with
  | zero => exact sub_refl _
  | succ a ih => exact fun x hx => ih x (descends K w (n+a) x hx)

private theorem bounded (K : Nat) (w : List Bool) (n : Nat) :
    Sub (orbit K w n) (fullSet K) := by
  have bound := later K w 0 n
  rw [Nat.zero_add] at bound
  exact bound

private theorem stationary (K : Nat) (w : List Bool) (n a : Nat)
    (same : orbit K w (n+1) = orbit K w n) : orbit K w (n+a) = orbit K w n := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show n+(a+1)=(n+a)+1 by omega,next,ih,←next,same]

private def count (A : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count A n + (A.testBit n).toNat

private theorem bit_facts : ∀ a b : Bool, (a=true → b=true) →
    a.toNat≤b.toNat ∧ (a.toNat=b.toNat → a=b) := by decide

private theorem count_le (A n : Nat) : count A n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [count]
    have bound : (A.testBit n).toNat≤1 := by cases A.testBit n <;> decide
    omega

private theorem count_mono {A B : Nat} (sub : Sub A B) (n : Nat) : count A n≤count B n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (bit_facts _ _ (sub n)).1

private theorem same_bits {A B : Nat} (sub : Sub A B) (n : Nat) (equal : count A n=count B n) :
    ∀ i, i<n → A.testBit i = B.testBit i := by
  induction n with
  | zero => intro i small; omega
  | succ n ih =>
    change count A n+(A.testBit n).toNat = count B n+(B.testBit n).toNat at equal
    have earlier := count_mono sub n
    have last := bit_facts _ _ (sub n)
    intro i hi
    by_cases top : i=n
    · subst i
      exact last.2 (by omega)
    · exact ih (by omega) i (by omega)

private theorem positive_count {A i : Nat} (yes : A.testBit i=true) (n : Nat) (inside : i<n) :
    0 < count A n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count]
    by_cases top : i=n
    · subst i
      rw [yes]
      exact Nat.zero_lt_succ _
    · have old := ih (by omega)
      omega

private theorem nonempty_word (K : Nat) (w : List Bool) {A : Nat}
    (someState : ∃ x, x<2^K ∧ A.testBit x=true) :
    ∃ y, y<2^K ∧ (applyWord K w A).testBit y=true := by
  induction w generalizing A with
  | nil => exact someState
  | cons a w ih =>
    obtain ⟨x,hx,present⟩ := someState
    exact ih ⟨stripStep K a false x,stripStep_lt _ _ _ _,mem_imageAux present false (2^K) hx⟩

private theorem nonempty_orbit (K : Nat) (w : List Bool) (n : Nat) :
    ∃ x, x<2^K ∧ (orbit K w n).testBit x=true := by
  induction n with
  | zero =>
    refine ⟨0,Nat.two_pow_pos K,?_⟩
    change (fullSet K).testBit 0=true
    rw [fullSet,Nat.testBit_two_pow_sub_one,decide_eq_true (Nat.two_pow_pos K)]
  | succ n ih =>
    rw [next]
    exact nonempty_word K w ih

private theorem outside (K : Nat) (w : List Bool) (n i : Nat) (far : 2^K≤i) :
    (orbit K w n).testBit i=false := by
  cases e : (orbit K w n).testBit i with
  | false => rfl
  | true =>
    have high := bounded K w n i e
    rw [fullSet,Nat.testBit_two_pow_sub_one,decide_eq_false (show ¬i<2^K by omega)] at high
    contradiction

private theorem strict_loss (K : Nat) (w : List Bool) (n : Nat)
    (different : orbit K w (n+1) ≠ orbit K w n) :
    count (orbit K w (n+1)) (2^K) < count (orbit K w n) (2^K) := by
  have sub := descends K w n
  have smaller := count_mono sub (2^K)
  apply Classical.byContradiction
  intro weak
  apply different
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i<2^K
  · exact same_bits sub (2^K) (by omega) i inside
  · rw [outside K w (n+1) i (by omega), outside K w n i (by omega)]

/-- The descending nonempty strip masks reach a fixed point after at most
the number of potential states minus one period iterations. -/
theorem saturated (K : Nat) (w : List Bool) :
    iterW K w ((2^K-1)+1) (fullSet K) = iterW K w (2^K-1) (fullSet K) := by
  let B := 2^K-1
  change orbit K w (B+1)=orbit K w B
  apply Classical.byContradiction
  intro changed
  have each (i : Nat) (hi : i≤B) : orbit K w (i+1)≠orbit K w i := by
    intro same
    have one := stationary K w i (B-i+1) same
    have previous := stationary K w i (B-i) same
    rw [show i+(B-i+1)=B+1 by omega] at one
    rw [show i+(B-i)=B by omega] at previous
    exact changed (one.trans previous.symm)
  have drops (n : Nat) (hi : n≤B+1) : count (orbit K w n) (2^K)+n ≤ 2^K := by
    induction n with
    | zero => exact count_le _ _
    | succ n ih =>
      have old := ih (by omega)
      have loss := strict_loss K w n (each n (by omega))
      omega
  obtain ⟨x,hx,hit⟩ := nonempty_orbit K w (B+1)
  have positive := positive_count hit (2^K) hx
  have last := drops (B+1) (Nat.le_refl _)
  have len : B+1=2^K := by have := Nat.two_pow_pos K; dsimp [B]; omega
  omega

private def forced (K A : Nat) (w : List Bool) :=
  (List.range w.length).all fun i => w.getD i false ||
    colConst K (applyWord K (w.take i) A) false || colConst K (applyWord K (w.take i) A) true

private theorem cert_forced (K m : Nat) (w : List Bool) :
    stripCert w K m = forced K (orbit K w m) w := by
  have invariant : Sub (applyWord K w (orbit K w m)) (orbit K w m) := by
    rw [←next K w m]
    exact descends K w m
  change (subsetB K (applyWord K w (orbit K w m)) (orbit K w m) && forced K (orbit K w m) w) = _
  rw [subsetB_of_sub invariant,Bool.true_and]

private theorem forced_subset (K : Nat) (w : List Bool) {A B : Nat} (sub : Sub A B)
    (yes : forced K B w=true) : forced K A w=true := by
  simp only [forced,List.all_eq_true,List.mem_range] at yes ⊢
  intro i inside
  have gate := yes i inside
  cases letter : w.getD i false with
  | true => rfl
  | false =>
    rw [letter] at gate
    simp only [Bool.false_or,Bool.or_eq_true] at gate ⊢
    have narrow (bit : Bool) (ok : colConst K (applyWord K (w.take i) B) bit=true) :
        colConst K (applyWord K (w.take i) A) bit=true := by
      apply colConst_of_forall
      apply const_sub (word_mono K sub (w.take i))
      exact (sub_antisymm_and_const_iff_colConst K 0 0 _ bit).2.mpr ok
    exact gate.imp (narrow false) (narrow true)

/-- Existential search over all warmup counts at one width is exactly one
test at the explicit saturation bound. -/
theorem some_warmup_iff (K : Nat) (w : List Bool) :
    (∃ m, stripCert w K m=true) ↔ stripCert w K (2^K-1)=true := by
  constructor
  · rintro ⟨m,accepted⟩
    rw [cert_forced] at accepted ⊢
    have current := accepted
    let B := 2^K-1
    change forced K (orbit K w B) w=true
    change forced K (orbit K w m) w=true at current
    by_cases early : m≤B
    · have sub := later K w m (B-m)
      rw [show m+(B-m)=B by omega] at sub
      exact forced_subset K w sub current
    · have eq := stationary K w B (m-B) (saturated K w)
      rw [show B+(m-B)=m by omega] at eq
      exact eq ▸ current
  · exact fun yes => ⟨2^K-1,yes⟩

private theorem bool_ext {a b : Bool} (h : a=true ↔ b=true) : a=b := by
  cases a <;> cases b <;> simp_all

private theorem forced_cons (K A : Nat) (a : Bool) (u : List Bool) :
    forced K A (a::u) = ((a || colConst K A false || colConst K A true) &&
      forced K (image K a A) u) := by
  apply bool_ext
  simp only [forced,List.all_eq_true,List.mem_range,Bool.and_eq_true_iff]
  constructor
  · intro h
    constructor
    · simpa [applyWord] using h 0 (by simp)
    · intro j hj
      simpa [List.take_succ_cons,applyWord] using h (j+1) (by simpa using hj)
  · rintro ⟨first,rest⟩ j hj
    cases j with
    | zero => simpa [applyWord] using first
    | succ j =>
      have small : j<u.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hj
      simpa [List.take_succ_cons,applyWord] using rest j small

private theorem forced_tail (K A : Nat) (w : List Bool) : forced K A w=tailOK K A w := by
  induction w generalizing A with
  | nil => rfl
  | cons a w ih => rw [forced_cons,tailOK,ih]

private theorem monotone_tail (K : Nat) {A B : Nat} (h : Sub A B) (w : List Bool)
    (pass : tailOK K B w=true) : tailOK K A w=true := by
  rw [←forced_tail] at pass ⊢
  exact forced_subset K w h pass

/-- The two published checks agree when the reachable set is the complete
word orbit from all strip states. -/
theorem cert_eq_tail (w : List Bool) (K m : Nat) :
    stripCert w K m=tailOK K (iterW K w m (fullSet K)) w :=
  (cert_forced K m w).trans (forced_tail K _ w)

private theorem word_append (K : Nat) : ∀ (u v : List Bool) (A : Nat),
    applyWord K (u++v) A=applyWord K v (applyWord K u A)
  | [],_,_ => rfl
  | a::u,v,A => word_append K u v (image K a A)

def replicated (w : List Bool) (r : Nat) := (List.replicate r w).flatten

private theorem rep_succ (w : List Bool) (r : Nat) :
    replicated w (r+1)=w++replicated w r := by simp [replicated,List.replicate_succ]

private theorem rep_image (K : Nat) (w : List Bool) (r A : Nat) :
    applyWord K (replicated w r) A=iterW K w r A := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih => rw [rep_succ,word_append,ih] <;> rfl

private theorem iter_add (K : Nat) (w : List Bool) (a b A : Nat) :
    iterW K w (a+b) A=iterW K w b (iterW K w a A) := by
  induction a generalizing A with
  | zero => simp [iterW]
  | succ a ih => rw [Nat.succ_add,iterW,ih] <;> rfl

private theorem rep_iter (K : Nat) (w : List Bool) (r m A : Nat) :
    iterW K (replicated w r) m A=iterW K w (m*r) A := by
  induction m generalizing A with
  | zero => simp [iterW]
  | succ m ih =>
    rw [iterW,rep_image,ih,Nat.succ_mul,Nat.add_comm (m*r) r,iter_add]

private theorem rep_tail (K : Nat) (w : List Bool) (r A : Nat)
    (closed : Sub (applyWord K w A) A) :
    tailOK K A (replicated w (r+1))=tailOK K A w := by
  apply bool_ext
  constructor
  · rw [rep_succ,tailOK_append]
    exact fun ok => (Bool.and_eq_true_iff.mp ok).1
  · intro ok
    have all (n : Nat) (B : Nat) (sub : Sub B A) : tailOK K B (replicated w n)=true := by
      induction n generalizing B with
      | zero => rfl
      | succ n ih =>
        rw [rep_succ,tailOK_append]
        exact Bool.and_eq_true_iff.mpr ⟨monotone_tail K sub w ok,
          ih _ (sub_trans (word_mono K sub w) closed)⟩
    exact all (r+1) A (sub_refl _)

/-- Checking a positive power of a wall at a given warmup is exactly the
same Boolean test as checking the shorter wall at the scaled warmup. -/
theorem power_eq (w : List Bool) (r K m : Nat) :
    stripCert (replicated w (r+1)) K m=stripCert w K (m*(r+1)) := by
  rw [cert_eq_tail,cert_eq_tail,rep_iter]
  apply rep_tail
  change Sub (applyWord K w (orbit K w (m*(r+1)))) _
  rw [←next]
  exact descends K w _

theorem power_search_iff (w : List Bool) (r K : Nat) :
    (∃ m, stripCert (replicated w (r+1)) K m=true) ↔ ∃ m, stripCert w K m=true := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m*(r+1), by rwa [power_eq] at h⟩
  · rintro ⟨m,h⟩
    refine ⟨m,?_⟩
    rw [power_eq,cert_forced]
    rw [cert_forced] at h
    have sub := later K w m (m*r)
    rw [Nat.mul_succ,Nat.add_comm (m*r) m]
    exact forced_subset K w sub h

private theorem iter_mono (K : Nat) (w : List Bool) (m A B : Nat) (sub : Sub A B) :
    Sub (iterW K w m A) (iterW K w m B) := by
  induction m generalizing A B with
  | zero => exact sub
  | succ m ih => exact ih _ _ (word_mono K sub w)

private theorem cut_exchange (K : Nat) (u v : List Bool) (m A : Nat) :
    applyWord K u (iterW K (u++v) m A)=iterW K (v++u) m (applyWord K u A) := by
  induction m generalizing A with
  | zero => rfl
  | succ m ih =>
    change applyWord K u (iterW K (u++v) m (applyWord K (u++v) A)) =
      iterW K (v++u) m (applyWord K (v++u) (applyWord K u A))
    rw [ih,word_append,word_append]

/-- Moving a prefix across the periodic cut costs at most one extra
complete warmup. Both words have the same length and width. -/
theorem rotate_one_more (u v : List Bool) (K m : Nat)
    (old : stripCert (u++v) K m=true) : stripCert (v++u) K (m+1)=true := by
  have first : Sub (orbit K (v++u) (m+1)) (applyWord K u (orbit K (u++v) m)) := by
    change Sub (iterW K (v++u) m (applyWord K (v++u) (fullSet K))) _
    rw [word_append,←cut_exchange]
    exact word_mono K (iter_mono K (u++v) m _ _ (word_full K v)) u
  have stable := descends K (u++v) m
  rw [next,word_append] at stable
  have second := sub_trans (word_mono K first v) stable
  rw [cert_eq_tail,tailOK_append] at old ⊢
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp old
  exact Bool.and_eq_true_iff.mpr ⟨monotone_tail K first v hv,monotone_tail K second u hu⟩

/-- At the common finite saturation bound the checker is invariant under
cyclic rotation. The statement also covers an empty prefix or suffix. -/
theorem rotate_saturated (u v : List Bool) (K : Nat) :
    stripCert (u++v) K (2^K-1)=stripCert (v++u) K (2^K-1) := by
  apply bool_ext
  rw [←some_warmup_iff,←some_warmup_iff]
  exact ⟨fun ⟨m,h⟩ => ⟨m+1,rotate_one_more u v K m h⟩,
    fun ⟨m,h⟩ => ⟨m+1,rotate_one_more v u K m h⟩⟩

/-- Rotating after four black cells can require the one additional warmup. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem extra_round_needed :
    stripCert [true,true,true,true,true,true,true,false] 5 1=true ∧
    stripCert [true,true,true,false,true,true,true,true] 5 1=false ∧
    stripCert [true,true,true,false,true,true,true,true] 5 2=true := by decide +kernel

#print axioms extra_round_needed
#print axioms cert_eq_tail
#print axioms power_eq
#print axioms power_search_iff
#print axioms rotate_one_more
#print axioms rotate_saturated
#print axioms saturated
#print axioms some_warmup_iff
end W51.SponsorStripWarmup
