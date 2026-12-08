import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1

/-!
Finite cofactor mask and coset-cover soundness for the width-36 sieve.
The original modular reduction is by @parton69. The original dead-pivot closure
and its coverage argument are from @adammcarter's accepted width-22 proof.
-/

namespace Owner36Mask

def union (masks : List Nat) : Nat := masks.foldr (· ||| ·) 0

private theorem member_of_bit (i : Nat) : ∀ masks : List Nat,
    (union masks).testBit i = true → ∃ m ∈ masks, m.testBit i = true
  | [], h => by simp [union] at h
  | m :: ms, h => by
      cases hm : m.testBit i with
      | true => exact ⟨m,List.mem_cons_self ..,hm⟩
      | false =>
        have hr : (union ms).testBit i = true := by
          simpa [union, Nat.testBit_or, hm] using h
        obtain ⟨n,hn,hb⟩ := member_of_bit i ms hr
        exact ⟨n,List.mem_cons_of_mem _ hn,hb⟩

/-- A checked cover transfers a per-bit reason to every cofactor in its actual list. -/
theorem covers {α : Type} (choices : List α) (masks : List Nat) (P : α → Prop)
    (sound : ∀ m ∈ masks, ∀ i (hi : i < choices.length),
      m.testBit i = true → P choices[i])
    (allBits : union masks = 2^choices.length-1) : ∀ u ∈ choices, P u := by
  intro u hu
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hu
  have has : (union masks).testBit i = true := by
    rw [allBits,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  obtain ⟨m,hm,hbit⟩ := member_of_bit i masks has
  exact eq ▸ sound m hm i hi hbit

/-- The canonical rank uses a missing-value marker for nonmembers of the power orbit. -/
def rankClass (period word residue : Nat) : Option Nat :=
  let raw := (word >>> (11*residue)) % 2048
  if raw < period then some ((period-raw)%period) else none

def bump (period : Nat) : Option Nat → Option Nat :=
  Option.map (fun e => (e+1)%period)

def iterate {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n+1,x => f (iterate f n x)

/-- A single finite row check establishes equivariance for every number of steps.
    Use the inverse of the original prime as multiplier to increment the canonical rank. -/
theorem coset_shift (mult modulus period word : Nat) (positive : 0 < modulus)
    (stepLaw : ∀ r < modulus, rankClass period word (mult*r%modulus) =
      bump period (rankClass period word r)) (z x : Nat) :
    rankClass period word (mult^z * x % modulus) =
      iterate (bump period) z (rankClass period word (x%modulus)) := by
  induction z with
  | zero => simp [iterate]
  | succ z ih =>
    rw [show mult^(z+1)*x % modulus = mult*(mult^z*x%modulus)%modulus by
      rw [Nat.mul_mod_mod, Nat.pow_succ]
      ac_rfl]
    rw [stepLaw _ (Nat.mod_lt _ positive),ih]
    rfl

/-- Multiplying a normalized coset representative by a certified power shifts every cofactor at once. -/
theorem coset_shift_cofactor (mult modulus period word representative z B u : Nat)
    (positive : 0 < modulus)
    (stepLaw : ∀ r < modulus, rankClass period word (mult*r%modulus) =
      bump period (rankClass period word r))
    (witness : B = mult^z * representative % modulus) :
    rankClass period word (B*u%modulus) =
      iterate (bump period) z (rankClass period word (representative*u%modulus)) := by
  rw [witness,Nat.mod_mul_mod,Nat.mul_assoc]
  exact coset_shift mult modulus period word positive stepLaw z (representative*u)

def rowOK (mult modulus period word : Nat) : Bool :=
  (List.range modulus).all fun r =>
    rankClass period word (mult*r%modulus) == bump period (rankClass period word r)

theorem rowOK_sound {mult modulus period word : Nat}
    (h : rowOK mult modulus period word = true) :
    ∀ r < modulus, rankClass period word (mult*r%modulus) =
      bump period (rankClass period word r) := by
  intro r hr
  exact beq_iff_eq.mp (List.all_eq_true.mp h r (List.mem_range.mpr hr))

abbrev Rank := Nat × Nat

def Agrees (a b : Rank) : Prop :=
  a.2 % (a.1.gcd b.1) = b.2 % (a.1.gcd b.1)

private theorem agrees_symm {a b : Rank} (h : Agrees a b) : Agrees b a := by
  unfold Agrees at *
  simpa only [Nat.gcd_comm b.1 a.1] using h.symm

def mergeRanks : List Rank → List Rank → Option (List Rank)
  | prior, [] => some prior
  | prior, a :: rest =>
    if decide (a.2 < a.1) && prior.all (fun b =>
        a.2 % a.1.gcd b.1 == b.2 % a.1.gcd b.1) then mergeRanks (a::prior) rest
    else none

/-- Every successful canonical rank check has in-range ranks, compatible with
    earlier constraints as well as with each other. -/
theorem mergeRanks_sound (prior ranks out : List Rank)
    (ok : mergeRanks prior ranks = some out) :
    (∀ a ∈ ranks, a.2 < a.1) ∧
    (∀ a ∈ ranks, ∀ b ∈ prior, Agrees a b) ∧
    (∀ a ∈ ranks, ∀ b ∈ ranks, Agrees a b) := by
  induction ranks generalizing prior out with
  | nil => simp
  | cons a rest ih =>
    unfold mergeRanks at ok
    split at ok
    · rename_i h
      obtain ⟨ha, hp⟩ := Bool.and_eq_true_iff.mp h
      have hself : a.2 < a.1 := of_decide_eq_true ha
      have hprev : ∀ b ∈ prior, Agrees a b := by
        intro b hb
        exact beq_iff_eq.mp (List.all_eq_true.mp hp b hb)
      obtain ⟨less,prev,pairs⟩ := ih (a::prior) out ok
      refine ⟨?_,?_,?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hself
        · exact less _ he
      · intro e he b hb
        rcases List.mem_cons.mp he with rfl | he
        · exact hprev b hb
        · exact prev e he b (List.mem_cons_of_mem _ hb)
      · intro e he b hb
        rcases List.mem_cons.mp he with headE | tailE
        · rw [headE]
          rcases List.mem_cons.mp hb with headB | tailB
          · rw [headB]
            rfl
          · exact agrees_symm (prev b tailB a (List.mem_cons_self ..))
        · rcases List.mem_cons.mp hb with headB | tailB
          · rw [headB]
            exact prev e tailE a (List.mem_cons_self ..)
          · exact pairs e tailE b tailB
    · cases ok

def Bad (ranks : List Rank) : Prop :=
  (∃ a ∈ ranks, a.1 ≤ a.2) ∨ (∃ a ∈ ranks, ∃ b ∈ ranks, ¬ Agrees a b)

theorem bad_rejects (ranks : List Rank) (bad : Bad ranks) :
    (mergeRanks [] ranks).isNone = true := by
  cases h : mergeRanks [] ranks with
  | none => rfl
  | some out =>
    obtain ⟨ltRank, _, compat⟩ := mergeRanks_sound [] ranks out h
    exfalso
    rcases bad with ⟨a,ha,hle⟩ | ⟨a,ha,b,hb,no⟩
    · exact Nat.not_lt.mpr hle (ltRank _ ha)
    · exact no (compat _ ha _ hb)

theorem cover_rejects_all {α : Type} (choices : List α) (masks : List Nat)
    (ranks : α → List Rank)
    (h : ∀ m ∈ masks, ∀ i (hi : i < choices.length),
      m.testBit i = true → Bad (ranks choices[i]))
    (hc : union masks = 2^choices.length-1) :
    choices.all (fun u => (mergeRanks [] (ranks u)).isNone) = true := by
  apply List.all_eq_true.mpr
  intro u hu
  exact bad_rejects _ (covers choices masks (fun c => Bad (ranks c)) h hc u hu)

end Owner36Mask

namespace Owner36Mask

theorem iterate_bump_some (t e z : Nat) (within : e < t) :
    iterate (bump t) z (some e) = some ((e + z) % t) := by
  induction z with
  | zero => simp [iterate,Nat.mod_eq_of_lt within]
  | succ z ih =>
    rw [iterate,ih]
    change some (((e + z) % t + 1) % t) = some ((e + (z+1)) % t)
    rw [Nat.mod_add_mod,Nat.add_assoc]

theorem iterate_bump_none (t z : Nat) :
    iterate (bump t) z none = none := by
  induction z with
  | zero => rfl
  | succ z ih => rw [iterate,ih]; rfl

private theorem same_add (x y d g : Nat) (h : x%g=y%g) :
    (x+d)%g = (y+d)%g := by
  rw [← Nat.mod_add_mod x g d, ← Nat.mod_add_mod y g d,h]

private theorem inverse_mod (b g : Nat) (hg : 0 < g) :
    (b + (g-b%g))%g = 0 := by
  rw [← Nat.mod_add_mod b g (g-b%g)]
  have h := Nat.mod_lt b hg
  rw [show b%g+(g-b%g)=g by omega, Nat.mod_self]

def relativePhase (a b g : Nat) : Nat := (a+(g-b%g))%g

private theorem relative_add (a b g : Nat) (hg : 0 < g) :
    (relativePhase a b g + b)%g = a%g := by
  unfold relativePhase
  rw [Nat.mod_add_mod]
  calc
    (a + (g-b%g) + b) % g = (a+(b+(g-b%g)))%g := by ac_rfl
    _ = (a+((b+(g-b%g))%g))%g := (Nat.add_mod_mod ..).symm
    _ = a%g := by rw [inverse_mod b g hg,Nat.add_zero]

/-- The mask for two nonmissing ranks depends only on the difference of their
    phases modulo the gcd of the original two periods. -/
theorem compare_relative (x y a b g : Nat) (hg : 0 < g) :
    (x+a)%g = (y+b)%g ↔ (x+relativePhase a b g)%g=y%g := by
  constructor
  · intro h
    have eq := same_add (x+a) (y+b) (g-b%g) g h
    calc
      (x+relativePhase a b g)%g = (x+a+(g-b%g))%g := by
        unfold relativePhase
        rw [Nat.add_mod_mod, Nat.add_assoc]
      _ = (y+b+(g-b%g))%g := eq
      _ = y%g := by
        rw [Nat.add_assoc, ← Nat.add_mod_mod y (b+(g-b%g)) g,
            inverse_mod b g hg, Nat.add_zero]
  · intro h
    have eq := same_add (x+relativePhase a b g) y b g h
    calc
      (x+a)%g = (x+(a%g))%g := (Nat.add_mod_mod ..).symm
      _ = (x+((relativePhase a b g+b)%g))%g := by rw [relative_add a b g hg]
      _ = (x+relativePhase a b g+b)%g := by rw [Nat.add_mod_mod, Nat.add_assoc]
      _ = (y+b)%g := eq

theorem normalized_compatibility (t₁ t₂ x y a b : Nat)
    (g : Nat) (hg : 0 < g) (h₁ : g ∣ t₁) (h₂ : g ∣ t₂) :
    ((x+a)%t₁)%g = ((y+b)%t₂)%g ↔ (x+relativePhase a b g)%g=y%g := by
  rw [Nat.mod_mod_of_dvd _ h₁, Nat.mod_mod_of_dvd _ h₂]
  exact compare_relative x y a b g hg

end Owner36Mask

namespace Owner36Mask

def rowBits {α : Type} (fails : α → Bool) : List α → Nat
  | [] => 0
  | x::xs => 2*rowBits fails xs + (if fails x then 1 else 0)

theorem rowBits_test {α : Type} (fails : α → Bool) (us : List α) (i : Nat) (hi : i<us.length) :
    (rowBits fails us).testBit i = fails us[i] := by
  induction us generalizing i with
  | nil => simp at hi
  | cons u rest ih =>
    cases i with
    | zero =>
      cases v : fails u <;> simp [rowBits, v, Nat.testBit_zero, Nat.add_mod]
    | succ j =>
      have hj : j<rest.length := by simpa using hi
      have half : (2*rowBits fails rest + (if fails u then 1 else 0))/2 = rowBits fails rest := by
        cases v : fails u <;> simp
        omega
      rw [rowBits,Nat.testBit_succ,half]
      exact ih j hj

theorem stored_row_sound {α : Type} (us : List α) (fails : α → Bool) (m : Nat)
    (verified : m = rowBits fails us) (P : α → Prop)
    (sound : ∀ u ∈ us, fails u = true → P u)
    (i : Nat) (hi : i<us.length) (hit : m.testBit i=true) : P us[i] := by
  rw [verified,rowBits_test fails us i hi] at hit
  exact sound us[i] (List.getElem_mem hi) hit

theorem missing_rank_bad (rs : List Rank) (period : Nat) (h : (period,period) ∈ rs) :
    Bad rs :=
  Or.inl ⟨(period,period),h,Nat.le_refl _⟩

theorem normalized_pair_bad (rs : List Rank) (t₁ t₂ x y a b : Nat)
    (left : (t₁,(x+a)%t₁) ∈ rs) (right : (t₂,(y+b)%t₂) ∈ rs)
    (positive : 0 < t₁.gcd t₂)
    (conflict : (x+relativePhase a b (t₁.gcd t₂))%(t₁.gcd t₂) ≠ y%(t₁.gcd t₂)) :
    Bad rs := by
  refine Or.inr ⟨_,left,_,right,?_⟩
  intro agreement
  apply conflict
  exact (normalized_compatibility t₁ t₂ x y a b (t₁.gcd t₂) positive
    (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)).mp agreement

end Owner36Mask

namespace Owner36Mask

/-- The fields of one normalized original rank test at one pivot. -/
structure NormalTest where
  modulus : Nat
  period : Nat
  word : Nat
  representative : Nat
  phase : Nat

def representativeRank (a : NormalTest) (u : Nat) : Option Nat :=
  rankClass a.period a.word (a.representative*u%a.modulus)

def originalValue (a : NormalTest) (u : Nat) : Rank :=
  (a.period,(iterate (bump a.period) a.phase (representativeRank a u)).getD a.period)

/-- The canonical test rank is present in the original state's scalar-rank list. -/
def Represents (a : NormalTest) (rs : Nat → List Rank) : Prop :=
  ∀ u, originalValue a u ∈ rs u

def rejectOne (a : NormalTest) (u : Nat) : Bool := (representativeRank a u).isNone

def rejectPair (a b : NormalTest) (u : Nat) : Bool :=
  let g := a.period.gcd b.period
  match representativeRank a u, representativeRank b u with
  | some x,some y => (x+relativePhase a.phase b.phase g)%g != y%g
  | _,_ => false

private theorem representativeRank_lt {a : NormalTest} {u e : Nat} (ht : 0<a.period)
    (h : representativeRank a u = some e) : e < a.period := by
  unfold representativeRank rankClass at h
  dsimp only at h
  split at h
  · cases h
    exact Nat.mod_lt _ ht
  · cases h

theorem rejectOne_sound {a : NormalTest} {rs : Nat → List Rank} (rep : Represents a rs)
    (u : Nat) (h : rejectOne a u = true) : Bad (rs u) := by
  have mem := rep u
  cases he : representativeRank a u with
  | none =>
    rw [originalValue,he,iterate_bump_none] at mem
    exact missing_rank_bad _ _ mem
  | some e => simp [rejectOne,he] at h

theorem rejectPair_sound {a b : NormalTest} {rs : Nat → List Rank}
    (repA : Represents a rs) (repB : Represents b rs)
    (ha : 0<a.period) (hb : 0<b.period)
    (u : Nat) (h : rejectPair a b u = true) : Bad (rs u) := by
  cases ax : representativeRank a u with
  | none => simp [rejectPair,ax] at h
  | some x =>
    cases byy : representativeRank b u with
    | none => simp [rejectPair,ax,byy] at h
    | some y =>
      have ma := repA u
      have mb := repB u
      rw [originalValue,ax,iterate_bump_some _ _ _ (representativeRank_lt ha ax)] at ma
      rw [originalValue,byy,iterate_bump_some _ _ _ (representativeRank_lt hb byy)] at mb
      apply normalized_pair_bad (rs u) a.period b.period x y a.phase b.phase ma mb
        (Nat.gcd_pos_of_pos_left b.period ha)
      simpa [rejectPair,ax,byy] using h

/-- Cancel the certified prime-power part of a cofactor before applying its
    canonical modular inverse. -/
theorem scaled_residue (known factor inverse modulus u : Nat) (h : factor ∣ known)
    (positive : 0<factor) :
    (inverse * ((known*u/factor)%modulus))%modulus =
    ((inverse*(known/factor)%modulus)*u)%modulus := by
  obtain ⟨w,rfl⟩ := h
  rw [Nat.mul_mod_mod,Nat.mod_mul_mod,Nat.mul_assoc]
  simp only [Nat.mul_div_cancel_left _ positive]
  ac_rfl

/-- Transport one concrete prepared test, with its actual coefficient and inverse,
    to its checked normalized representation for all candidate divisors. -/
theorem normalized_scalar (known factor inverse modulus mult period word representative z : Nat)
    (positive : 0 < modulus) (factor_positive : 0 < factor) (factor_divides : factor ∣ known)
    (stepLaw : rowOK mult modulus period word = true)
    (normal : inverse*(known/factor)%modulus = mult^z * representative % modulus)
    (u : Nat) :
    rankClass period word ((inverse*((known*u/factor)%modulus))%modulus) =
      iterate (bump period) z (rankClass period word (representative*u%modulus)) := by
  rw [scaled_residue _ _ _ _ _ factor_divides factor_positive]
  exact coset_shift_cofactor _ _ _ _ _ _ _ _ positive (rowOK_sound stepLaw) normal

theorem singleton_row_hit {a : NormalTest} {rs : Nat → List Rank} (rep : Represents a rs)
    (us : List Nat) (m : Nat) (verified : m=rowBits (rejectOne a) us)
    (i : Nat) (hi : i<us.length) (hit : m.testBit i=true) : Bad (rs us[i]) :=
  stored_row_sound us (rejectOne a) m verified (fun u => Bad (rs u))
    (fun u _ h => rejectOne_sound rep u h) i hi hit

theorem pair_row_hit {a b : NormalTest} {rs : Nat → List Rank} (ra : Represents a rs)
    (rb : Represents b rs) (ha : 0<a.period) (hb : 0<b.period)
    (us : List Nat) (m : Nat) (verified : m=rowBits (rejectPair a b) us)
    (i : Nat) (hi : i<us.length) (hit : m.testBit i=true) : Bad (rs us[i]) :=
  stored_row_sound us (rejectPair a b) m verified (fun u => Bad (rs u))
    (fun u _ h => rejectPair_sound ra rb ha hb u h) i hi hit

end Owner36Mask

namespace Owner36Mask

/-- A mask carries a proof that every bit it claims is truly forbidden. -/
structure Rejection (rs : Nat → List Rank) (us : List Nat) where
  mask : Nat
  sound : ∀ i (hi : i<us.length), mask.testBit i = true → Bad (rs us[i])

def singletonRejection {rs : Nat → List Rank} (us : List Nat) (a : NormalTest)
    (rep : Represents a rs) (mask : Nat) (verified : mask=rowBits (rejectOne a) us) :
    Rejection rs us :=
  ⟨mask, singleton_row_hit rep us mask verified⟩

def pairRejection {rs : Nat → List Rank} (us : List Nat) (a b : NormalTest)
    (ha : 0<a.period) (hb : 0<b.period) (ra : Represents a rs) (rb : Represents b rs)
    (mask : Nat) (verified : mask=rowBits (rejectPair a b) us) : Rejection rs us :=
  ⟨mask,pair_row_hit ra rb ha hb us mask verified⟩

theorem certified_or_closes (rs : Nat → List Rank) (us : List Nat) (rows : List (Rejection rs us))
    (covered : union (rows.map Rejection.mask)=2^us.length-1) :
    us.all (fun u => (mergeRanks [] (rs u)).isNone) = true := by
  apply cover_rejects_all us (rows.map Rejection.mask) rs _ covered
  intro mask h i hi hit
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
  exact r.sound i hi hit

end Owner36Mask

namespace Owner36Mask

/-- A partial dictionary can omit arbitrary rows. Semantics is required only for a hit. -/
structure Oracle where
  shape : Nat → Nat → List Nat
  rankFields : Nat → Nat → Nat × Nat
  multiplier : Nat → Nat → Nat
  normalize : Nat → Nat → Nat → Option (Nat × Nat)
  failure : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat

def singleSpec (o : Oracle) (p m r u : Nat) : Bool :=
  let f := o.rankFields p m
  (rankClass f.1 f.2 (r*u%m)).isNone

def pairSpec (o : Oracle) (p m r m' r' phase u : Nat) : Bool :=
  let f := o.rankFields p m
  let f' := o.rankFields p m'
  match rankClass f.1 f.2 (r*u%m),rankClass f'.1 f'.2 (r'*u%m') with
  | some x,some y => (x + phase) % (f.1.gcd f'.1) != y % (f.1.gcd f'.1)
  | _,_ => false

structure Authentic (o : Oracle) : Prop where
  normal : ∀ p m B r z, o.normalize p m B = some (r,z) →
    rowOK (o.multiplier p m) m (o.rankFields p m).1 (o.rankFields p m).2 = true ∧
    B = (o.multiplier p m)^z*r%m
  single : ∀ stage n p m r mask, o.failure stage n p m r 0 0 0 = some mask →
    mask = rowBits (singleSpec o p m r) (o.shape stage n)
  pair : ∀ stage n p m r m' r' phase mask, 0 < m' →
    o.failure stage n p m r m' r' phase = some mask →
    mask = rowBits (pairSpec o p m r m' r' phase) (o.shape stage n)

/-- Canonical membership, rank-word identity and positivity for one looked-up input. -/
structure Member (o : Oracle) (p : Nat) (ranks : Nat → List Rank) where
  test : NormalTest
  member : Represents test ranks
  fromOracle : (test.period,test.word) = o.rankFields p test.modulus
  positive : 0 < test.period
  positiveModulus : 0 < test.modulus

private theorem singleSpec_eq {o : Oracle} {p : Nat} {rs : Nat → List Rank}
    (a : Member o p rs) :
    singleSpec o p a.test.modulus a.test.representative = rejectOne a.test := by
  funext u
  unfold singleSpec rejectOne representativeRank
  rw [← a.fromOracle]

private theorem pairSpec_eq {o : Oracle} {p : Nat} {rs : Nat → List Rank}
    (a b : Member o p rs) :
    pairSpec o p a.test.modulus a.test.representative b.test.modulus b.test.representative
      (relativePhase a.test.phase b.test.phase (a.test.period.gcd b.test.period)) =
      rejectPair a.test b.test := by
  funext u
  unfold pairSpec rejectPair representativeRank
  rw [← a.fromOracle, ← b.fromOracle]

def certifiedSingleton (o : Oracle) (verified : Authentic o) (stage n p : Nat)
    {rs : Nat → List Rank} (a : Member o p rs) : Option (Rejection rs (o.shape stage n)) :=
  match hit : o.failure stage n p a.test.modulus a.test.representative 0 0 0 with
  | none => none
  | some mask =>
    some (singletonRejection (o.shape stage n) a.test a.member mask (by
      rw [verified.single _ _ _ _ _ _ hit, singleSpec_eq a]))

def certifiedPair (o : Oracle) (verified : Authentic o) (stage n p : Nat)
    {rs : Nat → List Rank} (a b : Member o p rs) : Option (Rejection rs (o.shape stage n)) :=
  if a.test.modulus < b.test.modulus then
    let phase := relativePhase a.test.phase b.test.phase (a.test.period.gcd b.test.period)
    match hit : o.failure stage n p a.test.modulus a.test.representative
        b.test.modulus b.test.representative phase with
    | none => none
    | some mask => some (pairRejection (o.shape stage n) a.test b.test a.positive
        b.positive a.member b.member mask (by
          rw [verified.pair _ _ _ _ _ _ _ _ _ b.positiveModulus hit]
          exact congrArg (fun f => rowBits f (o.shape stage n)) (pairSpec_eq a b)))
  else none

def allRejections (o : Oracle) (verified : Authentic o) (stage n p : Nat)
    {rs : Nat → List Rank} (tests : List (Member o p rs)) : List (Rejection rs (o.shape stage n)) :=
  tests.filterMap (certifiedSingleton o verified stage n p) ++
    tests.flatMap (fun a => tests.filterMap (certifiedPair o verified stage n p a))

def coversMembers (o : Oracle) (verified : Authentic o) (stage n p : Nat)
    {rs : Nat → List Rank} (tests : List (Member o p rs)) : Bool :=
  let rows := allRejections o verified stage n p tests
  union (rows.map Rejection.mask) == 2^(o.shape stage n).length-1

theorem coversMembers_rejects (o : Oracle) (verified : Authentic o) (stage n p : Nat)
    {rs : Nat → List Rank} (tests : List (Member o p rs))
    (h : coversMembers o verified stage n p tests = true) :
    (o.shape stage n).all (fun u => (mergeRanks [] (rs u)).isNone) = true :=
  certified_or_closes rs (o.shape stage n) (allRejections o verified stage n p tests)
    (beq_iff_eq.mp h)

end Owner36Mask

namespace A325480Modular
open private remainingChoices checkedRanks prepareTest PreparedTest calculateRank compatibleWith readRank
  PreparedTest.period PreparedTest.table PreparedTest.factor PreparedTest.modulus PreparedTest.deltaInverse
  stateMask siftMask nextMaskStates candidateMask ownerRemainder checkOwnerSeed ownerSeed
  from OMAReductions.R_oeis_a325480_R1_H3_R2
namespace Cert

def deadAt (N : ℕ) (state : List (ℕ × ℤ)) (unsel : List ℕ) (pivot : ℕ × ℤ) : Bool :=
  (remainingChoices N state pivot.2 unsel).all fun u =>
    (checkedRanks
      (((state.filter (fun a => a.1 != pivot.1)).map
        fun (q,y) => q^(pivot.2-y).natAbs.factorization q).prod*u) []
      ((state.filter (fun a => a.1 != pivot.1)).filterMap
        fun (q,y) => prepareTest N pivot.1 q (pivot.2-y))).isNone

/-- The list routine in the published reduction is exactly the scalar merge on
    its calculated ranks, including the order of the previous constraints. -/
private theorem originalRanks_eq_merge (c : Nat) (tests : List PreparedTest) (known : List (Nat × Nat)) :
    checkedRanks c known tests = Owner36Mask.mergeRanks known (tests.map (calculateRank c)) := by
  induction tests generalizing known with
  | nil => rfl
  | cons h ts ih =>
    simp only [checkedRanks, List.map_cons, Owner36Mask.mergeRanks, compatibleWith]
    rw [ih (calculateRank c h :: known)]
    all_goals rfl

private def pivotRankList (N : Nat) (state : List (Nat × Int)) (pivot : Nat × Int) (u : Nat) :
    List Owner36Mask.Rank :=
  let others := state.filter (fun a => a.1 != pivot.1)
  let c := ((others.map fun (q,y) => q^(pivot.2-y).natAbs.factorization q).prod)*u
  (others.filterMap (fun (q,y) => prepareTest N pivot.1 q (pivot.2-y))).map (calculateRank c)

/-- A worker may supply any finite collection of sound rejection masks. Acceptance
    implies the published deadAt predicate, even if the lookup missed other masks. -/
theorem maskCover_implies_deadAt (N : Nat) (state : List (Nat × Int))
    (remaining : List Nat) (pivot : Nat × Int) (masks : List Nat)
    (sound : ∀ m ∈ masks, ∀ i (hi : i < (remainingChoices N state pivot.2 remaining).length),
      m.testBit i = true → Owner36Mask.Bad
        (pivotRankList N state pivot (remainingChoices N state pivot.2 remaining)[i]))
    (allBits : Owner36Mask.union masks = 2^(remainingChoices N state pivot.2 remaining).length-1) :
    deadAt N state remaining pivot = true := by
  have h := Owner36Mask.cover_rejects_all (remainingChoices N state pivot.2 remaining)
    masks (pivotRankList N state pivot) sound allBits
  unfold deadAt
  simp only [originalRanks_eq_merge]
  exact h


private theorem calculateRank_as_class (value : Nat) (test : PreparedTest) :
    calculateRank value test =
      ((PreparedTest.period test),(Owner36Mask.rankClass (PreparedTest.period test) (PreparedTest.table test)
        (((PreparedTest.deltaInverse test)*((value/(PreparedTest.factor test))%(PreparedTest.modulus test)))%(PreparedTest.modulus test))).getD (PreparedTest.period test)) := by
  unfold calculateRank readRank Owner36Mask.rankClass
  dsimp only
  split <;> simp_all

/-- A coset row belongs to the canonical scalar context whenever its underlying
    prepared test belongs to that context and the finite arithmetic guards pass. -/
private theorem original_test_represents (known : Nat) (tests : List PreparedTest)
    (test : PreparedTest) (selected : test ∈ tests)
    (mult representative z : Nat) (modulus_positive : 0<(PreparedTest.modulus test))
    (factor_positive : 0<(PreparedTest.factor test)) (factor_divides : (PreparedTest.factor test) ∣ known)
    (law : Owner36Mask.rowOK mult (PreparedTest.modulus test) (PreparedTest.period test) (PreparedTest.table test) = true)
    (normal : (PreparedTest.deltaInverse test)*(known/(PreparedTest.factor test))%(PreparedTest.modulus test) =
      mult^z*representative%(PreparedTest.modulus test)) :
    Owner36Mask.Represents
      ⟨(PreparedTest.modulus test),(PreparedTest.period test),(PreparedTest.table test),representative,z⟩
      (fun u => tests.map (calculateRank (known*u))) := by
  intro u
  apply List.mem_map.mpr
  refine ⟨test,selected,?_⟩
  rw [calculateRank_as_class]
  have h := Owner36Mask.normalized_scalar known (PreparedTest.factor test) (PreparedTest.deltaInverse test)
    (PreparedTest.modulus test) mult (PreparedTest.period test) (PreparedTest.table test) representative z modulus_positive
    factor_positive factor_divides law normal u
  rw [h]
  rfl


/-- Any successfully normalized original test carries its original-list membership. -/
private def originalMember (o : Owner36Mask.Oracle) (proofs : Owner36Mask.Authentic o)
    (p known : Nat) (tests : List PreparedTest) (input : {t // t ∈ tests}) :
    Option (Owner36Mask.Member o p (fun u => tests.map (calculateRank (known*u)))) :=
  let t := input.val
  if guard : 0<(PreparedTest.factor t) ∧ (PreparedTest.factor t) ∣ known ∧ 0<(PreparedTest.modulus t) ∧ 0<(PreparedTest.period t) ∧
      ((PreparedTest.period t),(PreparedTest.table t)) = o.rankFields p (PreparedTest.modulus t) then
    let b := (PreparedTest.deltaInverse t)*(known/(PreparedTest.factor t))%(PreparedTest.modulus t)
    match hit : o.normalize p (PreparedTest.modulus t) b with
    | none => none
    | some (r,z) =>
      have norm := proofs.normal p (PreparedTest.modulus t) b r z hit
      have fields := guard.2.2.2.2
      have law : Owner36Mask.rowOK (o.multiplier p (PreparedTest.modulus t)) (PreparedTest.modulus t) (PreparedTest.period t) (PreparedTest.table t) = true := by
        simpa only [← fields] using norm.1
      some ⟨⟨(PreparedTest.modulus t),(PreparedTest.period t),(PreparedTest.table t),r,z⟩,
        original_test_represents known tests t input.property _ _ _ guard.2.2.1
          guard.1 guard.2.1 law norm.2, fields, guard.2.2.2.1, guard.2.2.1⟩
  else none

/-- Compare the exact cofactor list, then OR all looked-up singleton/pair rejections. -/
private def oracleCheck (o : Owner36Mask.Oracle) (proofs : Owner36Mask.Authentic o)
    (stage p known : Nat) (tests : List PreparedTest) (choices : List Nat) : Bool :=
  let n := choices.length
  choices == o.shape stage n &&
    Owner36Mask.coversMembers o proofs stage n p
      (tests.attach.filterMap (originalMember o proofs p known tests))

private theorem oracleCheck_sound (o : Owner36Mask.Oracle) (proofs : Owner36Mask.Authentic o)
    (stage p known : Nat) (tests : List PreparedTest) (choices : List Nat)
    (h : oracleCheck o proofs stage p known tests choices = true) :
    choices.all (fun u => (checkedRanks (known*u) [] tests).isNone) = true := by
  obtain ⟨same, full⟩ := Bool.and_eq_true_iff.mp h
  have shape : choices = o.shape stage choices.length := beq_iff_eq.mp same
  have deny := Owner36Mask.coversMembers_rejects o proofs stage choices.length p
    (tests.attach.filterMap (originalMember o proofs p known tests)) full
  rw [← shape] at deny
  simpa only [originalRanks_eq_merge] using deny

/-- Direct implementation over the published state's original prepared tests and cofactor list. -/
def oracleDeadAt (o : Owner36Mask.Oracle) (proofs : Owner36Mask.Authentic o) (stage N : Nat)
    (state : List (Nat × Int)) (remaining : List Nat) (pivot : Nat × Int) : Bool :=
  let others := state.filter (fun a => a.1 != pivot.1)
  let known := (others.map fun (q,y) => q^(pivot.2-y).natAbs.factorization q).prod
  let tests := others.filterMap (fun (q,y) => prepareTest N pivot.1 q (pivot.2-y))
  oracleCheck o proofs stage pivot.1 known tests (remainingChoices N state pivot.2 remaining)

/-- A positive result of the normalized dictionary verifier closes the exact canonical pivot. -/
theorem oracleDeadAt_sound (o : Owner36Mask.Oracle) (proofs : Owner36Mask.Authentic o)
    (stage N : Nat) (state : List (Nat × Int)) (remaining : List Nat) (pivot : Nat × Int)
    (h : oracleDeadAt o proofs stage N state remaining pivot = true) :
    deadAt N state remaining pivot = true :=
  oracleCheck_sound o proofs stage pivot.1 _ _ _ h

#print axioms oracleDeadAt_sound
theorem foldl_zero {α : Type} (f : ℕ → α → ℕ) (l : List α) (h : ∀ u ∈ l, f 0 u = 0) :
    l.foldl f 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, h a (List.mem_cons_self ..)]
    exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem candidateMask_dead {N : ℕ} {state : List (ℕ × ℤ)} {unsel : List ℕ} {pivot : ℕ × ℤ}
    (h : deadAt N state unsel pivot = true) (allowed : ℕ) :
    candidateMask N state pivot (remainingChoices N state pivot.2 unsel) allowed = 0 := by
  unfold candidateMask
  apply foldl_zero
  intro u hu
  have hu' := List.all_eq_true.mp h u hu
  simp only [Option.isNone_iff_eq_none] at hu'
  simp only [hu']
  split <;> simp_all

theorem foldl_kill {α : Type} (g : ℕ → α → ℕ) (hz : ∀ x, g 0 x = 0) (l : List α) (x : α)
    (hx : x ∈ l) (hk : ∀ m, g m x = 0) (a : ℕ) : l.foldl g a = 0 := by
  induction l generalizing a with
  | nil => cases hx
  | cons y l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hk]
      exact foldl_zero g l (fun u _ => hz u)
    · exact ih hx _

theorem stateMask_dead {N : ℕ} {state : List (ℕ × ℤ)} {unsel : List ℕ} {pivot : ℕ × ℤ}
    (hp : pivot ∈ state) (h : deadAt N state unsel pivot = true) (allowed : ℕ) :
    stateMask N state unsel allowed = 0 := by
  unfold stateMask
  refine foldl_kill _ (fun x => by simp) state pivot hp (fun m => ?_) allowed
  split
  · rfl
  · exact candidateMask_dead h m

theorem siftMask_nil (N : ℕ) (rem : List ℕ) : siftMask N rem [] = [] := by
  induction rem with
  | nil => rfl
  | cons p rem ih => simp [siftMask, nextMaskStates]

theorem siftMask_cons (N p : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    siftMask N (p :: rem) states = siftMask N rem (nextMaskStates N p rem states) := by
  rw [siftMask]
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h, siftMask_nil]
  · rfl

theorem nextMaskStates_flat (N p : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    nextMaskStates N p rem states = states.flatMap fun s => nextMaskStates N p rem [s] := by
  simp [nextMaskStates]

theorem siftMask_split (N : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    siftMask N rem states = [] ↔ ∀ s ∈ states, siftMask N rem [s] = [] := by
  induction rem generalizing states with
  | nil =>
    cases states with
    | nil => simp [siftMask]
    | cons s t =>
      simp only [siftMask]
      constructor
      · intro h; cases h
      · intro h; exact absurd (h s (List.mem_cons_self ..)) (by simp)
  | cons p rem ih =>
    simp only [siftMask_cons]
    rw [ih, nextMaskStates_flat]
    constructor
    · intro h s hs
      rw [ih]
      intro t ht
      exact h t (List.mem_flatMap.mpr ⟨s,hs,ht⟩)
    · intro h t ht
      obtain ⟨s,hs,ht⟩ := List.mem_flatMap.mp ht
      exact (ih _).mp (h s hs) t ht

/-- A state is finished: its mask dies, or everything below it dies. -/
def Done (N : ℕ) (rem : List ℕ) (state : List (ℕ × ℤ)) : Prop :=
  ∀ a, stateMask N state rem a = 0 ∨ siftMask N rem [(state,stateMask N state rem a)] = []

def offsets (N : ℕ) : List ℤ := (List.range (2*N-1)).map fun (j : ℕ) => (j : ℤ)-((N-1 : ℕ) : ℤ)

def valid (N : ℕ) (state : List (ℕ × ℤ)) (x : ℤ) : Bool :=
  state.all (fun (_,y) => x != y && (x-y).natAbs < N)

theorem expand_sound {N p : ℕ} {rem : List ℕ} {state : List (ℕ × ℤ)}
    (h : ∀ x ∈ offsets N, valid N state x = true → Done N rem ((p,x) :: state)) (b : ℕ) :
    siftMask N (p :: rem) [(state,b)] = [] := by
  rw [siftMask_cons, siftMask_split]
  intro t ht
  simp only [nextMaskStates, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_filterMap] at ht
  obtain ⟨x,hx,hx2⟩ := ht
  split at hx2
  · rename_i hv
    split at hx2
    · cases hx2
    · rename_i hne
      cases hx2
      rcases h x hx hv b with h0 | h0
      · exact absurd h0 hne
      · exact h0
  · cases hx2


def seedSt (N i : ℕ) : List (ℕ × ℤ) := [(3,(i : ℤ)-((N-1 : ℕ) : ℤ)),(2,0)]

/-- Every first-level offset with index in the range leads to a finished state. -/
def Cov (N p : ℕ) (rem : List ℕ) (i lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < hi → valid N (seedSt N i) ((j : ℤ)-((N-1 : ℕ) : ℤ)) = true →
    Done N rem ((p,(j : ℤ)-((N-1 : ℕ) : ℤ)) :: seedSt N i)


/-- Try each admissible pivot in the state, then expand exactly the registered legal offsets. -/
def oracleTree (o : Owner36Mask.Oracle) (v : Owner36Mask.Authentic o) (N : Nat) :
    List Nat → List (Nat × Int) → Bool
  | [],s => s.any (oracleDeadAt o v s.length N s [])
  | p::ps,s =>
    s.any (oracleDeadAt o v s.length N s (p::ps)) ||
      (offsets N).all (fun z =>
        !(valid N s z) || oracleTree o v N ps ((p,z)::s))

private theorem anyOracleDone (o : Owner36Mask.Oracle) (v : Owner36Mask.Authentic o)
    {N : Nat} {s : List (Nat × Int)} {rem : List Nat}
    (hit : s.any (oracleDeadAt o v s.length N s rem) = true) : Done N rem s := by
  obtain ⟨pivot,mem,mask⟩ := List.any_eq_true.mp hit
  exact fun a => Or.inl (stateMask_dead mem (oracleDeadAt_sound o v _ _ _ _ _ mask) a)

theorem oracleTree_sound (o : Owner36Mask.Oracle) (v : Owner36Mask.Authentic o) (N : Nat) :
    ∀ rem s, oracleTree o v N rem s = true → Done N rem s
  | [],s,h => anyOracleDone o v h
  | p::ps,s,h => by
    rcases Bool.or_eq_true_iff.mp h with kill | expand
    · exact anyOracleDone o v kill
    · intro a
      apply Or.inr
      apply expand_sound
      intro x hx good
      have r := List.all_eq_true.mp expand x hx
      have next : oracleTree o v N ps ((p,x)::s) = true := by simpa [good] using r
      exact oracleTree_sound o v N ps _ next

def oracleRange (o : Owner36Mask.Oracle) (v : Owner36Mask.Authentic o)
    (N p : Nat) (rem : List Nat) (i lo hi : Nat) : Bool :=
  (List.range' lo (hi-lo)).all fun j =>
    let x := (j : Int) - ((N-1 : Nat) : Int)
    !(valid N (seedSt N i) x) || oracleTree o v N rem ((p,x)::seedSt N i)

theorem oracleRange_sound (o : Owner36Mask.Oracle) (v : Owner36Mask.Authentic o)
    {N p i lo hi : Nat} {rem : List Nat} (ok : oracleRange o v N p rem i lo hi = true) :
    Cov N p rem i lo hi := by
  intro j hj hj' validj
  have h := List.all_eq_true.mp ok j (List.mem_range'_1.mpr ⟨hj,by omega⟩)
  apply oracleTree_sound o v
  simpa [validj] using h

#print axioms oracleRange_sound
end Cert
end A325480Modular
