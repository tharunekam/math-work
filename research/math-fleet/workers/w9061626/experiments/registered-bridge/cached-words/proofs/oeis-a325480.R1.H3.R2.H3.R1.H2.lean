import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1

-- Width-36 owner seeds 25 through 34. The modular arithmetic comes from
-- @parton69. The offset and child-coverage lemmas adapt @adammcarter's
-- accepted width-22 proof. Each token selects a subset of the current
-- pivots. Every branch carries an upper bound for its possible residues.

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

namespace Owner36Mask
private def emptyRejection (rs : Nat → List Rank) (us : List Nat) : Rejection rs us :=
  ⟨0, by intro i _ hit; simp at hit⟩

private def joinRejection {rs : Nat → List Rank} {us : List Nat}
    (a b : Rejection rs us) : Rejection rs us :=
  ⟨a.mask ||| b.mask, by
    intro i hi atBit
    rw [Nat.testBit_or] at atBit
    rcases Bool.or_eq_true_iff.mp atBit with l|r
    · exact a.sound i hi l
    · exact b.sound i hi r⟩

/-- Stop generating masks as soon as the certified union already covers the cofactor list. -/
private def accumulate {α : Type} {rs : Nat → List Rank} {us : List Nat}
    (full : Nat) (test : α → Option (Rejection rs us)) :
    List α → Rejection rs us → Rejection rs us
  | [],acc => acc
  | a::others,acc =>
    if acc.mask=full then acc else
      match test a with
      | none => accumulate full test others acc
      | some r => accumulate full test others (joinRejection acc r)

def earlyUnion (o : Oracle) (valid : Authentic o) (stage n p : Nat)
    {rs : Nat → List Rank} (xs : List (Member o p rs)) : Rejection rs (o.shape stage n) :=
  let us := o.shape stage n
  let full := 2^us.length-1
  let singles := accumulate full (certifiedSingleton o valid stage n p) xs (emptyRejection rs us)
  if singles.mask = full then singles else
    let pairs := xs.flatMap (fun a => xs.map fun b => (a,b))
    accumulate full (fun (a,b) =>
      if 1 < a.test.period.gcd b.test.period then certifiedPair o valid stage n p a b else none)
      pairs singles

def earlyCovers (o : Oracle) (valid : Authentic o) (stage n p : Nat)
    {rs : Nat → List Rank} (xs : List (Member o p rs)) : Bool :=
  (earlyUnion o valid stage n p xs).mask == 2^(o.shape stage n).length-1

theorem earlyCovers_rejects (o : Oracle) (valid : Authentic o) (stage n p : Nat)
    {rs : Nat → List Rank} (xs : List (Member o p rs)) (h : earlyCovers o valid stage n p xs=true) :
    (o.shape stage n).all (fun u => (mergeRanks [] (rs u)).isNone) = true := by
  let r := earlyUnion o valid stage n p xs
  have full : r.mask = 2^(o.shape stage n).length-1 := beq_iff_eq.mp h
  apply certified_or_closes rs (o.shape stage n) [r]
  simpa [union] using full

end Owner36Mask
namespace A325480Modular
open private remainingChoices checkedRanks prepareTest PreparedTest PreparedTest.factor PreparedTest.modulus PreparedTest.deltaInverse PreparedTest.period PreparedTest.table PreparedTest.mk calculateRank compatibleWith readRank
  stateMask siftMask nextMaskStates candidateMask ownerRemainder checkOwnerSeed ownerSeed
  from OMAReductions.R_oeis_a325480_R1_H3_R2
namespace Cert

private theorem originalRanks_eq_merge (c : Nat) (tests : List PreparedTest) (known : List (Nat × Nat)) :
    checkedRanks c known tests = Owner36Mask.mergeRanks known (tests.map (calculateRank c)) := by
  induction tests generalizing known with
  | nil => rfl
  | cons h ts ih =>
    simp only [checkedRanks, List.map_cons, Owner36Mask.mergeRanks, compatibleWith]
    rw [ih (calculateRank c h :: known)]
    all_goals rfl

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


/-- Each set bit certifies that the original prepared rank checks reject the corresponding cofactor. -/
def rejectedChoices (o : Owner36Mask.Oracle) (v : Owner36Mask.Authentic o)
    (stage n p known : Nat) (tests : List PreparedTest) (us : List Nat) : Nat :=
  if us = o.shape stage n then
    (Owner36Mask.earlyUnion o v stage n p
      (tests.attach.filterMap (originalMember o v p known tests))).mask
  else 0

theorem rejectedChoices_sound (o : Owner36Mask.Oracle) (v : Owner36Mask.Authentic o)
    (stage n p known : Nat) (tests : List PreparedTest) (us : List Nat)
    (i : Nat) (hi : i < us.length)
    (hit : (rejectedChoices o v stage n p known tests us).testBit i = true) :
    checkedRanks (known*us[i]) [] tests = none := by
  unfold rejectedChoices at hit
  split at hit
  · rename_i same
    subst us
    rw [originalRanks_eq_merge]
    apply Option.isNone_iff_eq_none.mp
    apply Owner36Mask.bad_rejects
    exact (Owner36Mask.earlyUnion o v stage n p
      (tests.attach.filterMap (originalMember o v p known tests))).sound i hi hit
  · simp at hit

end Cert
end A325480Modular
namespace Owner36OrbitWords

def owners : List Nat := [2,3,23,11,13]
def divisors : List Nat := [1,2,23,46]
def period47 (p : Nat) : Nat := if p=2 || p=3 then 23 else 46
def discreteLog (x : Nat) : Nat := (0x17a6b3583c97d1a9e8626ec0e78d639d09c1591a5b4c41a5442ca1d3a08826064512000 >>> (6*x))%64

private def packedCosets : Nat → Nat
  | 1 => 0x7ffffffffffe
  | 2 => 0x3de5726c561004351b2753de
  | 23 => 0x402000000008000400010000000000800400000080080000000001002000000100000040020000040000000080000020400000400000000080000200400000008000040000020000040000800000004000800000010000200000100000001080000000000c0000000020000400000010002000000000900000020000000010400000000002
  | 46 => 0x400000001000000002000000000000080000000010000000000000000000020000008000000000000000010000000080000000000000010000040000000001000000000004000000000000000000800100000000000040000000000000200000000000100000000040000000000000004000000000200000040000000000800000000000000040000000000000040000000000000080000000008000000000000100200000000000000002000004000000000000002000000040000000000000000040000000000004000000000004000080000000000000000001000000000010000000008000000000040000000000000400000010000000000000800000000000000010000000000002
  | _ => 0

def word (p c g r : Nat) : Nat :=
  if c=0 then 1 else
    let m := 46/period47 p*g
    if m ∈ divisors then
      let k := (discreteLog c + discreteLog p*r)%m
      (packedCosets m >>> (47*k))%2^47
    else 2^47-1

def checked (p : Nat) : Bool :=
  (List.range 47).all fun c => divisors.all fun g =>
    (List.range (period47 p)).all fun e =>
      (word p c g (e%g)).testBit (((p^e%47)*c)%47)

set_option maxHeartbeats 0 in
private theorem checked2 : checked 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem checked3 : checked 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem checked23 : checked 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem checked11 : checked 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem checked13 : checked 13 = true := by decide +kernel

theorem word_mem {p c g e : Nat} (owner : p ∈ owners) (hc : c<47)
    (gg : g ∈ divisors) (he : e < period47 p) :
    (word p c g (e%g)).testBit (((p^e%47)*c)%47) = true := by
  have cert : checked p = true := by
    simp [owners] at owner
    rcases owner with rfl|rfl|rfl|rfl|rfl
    · exact checked2
    · exact checked3
    · exact checked23
    · exact checked11
    · exact checked13
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert
    c (List.mem_range.mpr hc)) g gg) e (List.mem_range.mpr he)

end Owner36OrbitWords

namespace Owner36OrbitWords

/-- The ordinary exponent congruences intersect cosets of the subgroup generated by the pivot. -/
def intersectRanks (p c T : Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (t,r)::rest, acc =>
    let g := T.gcd t
    let next := if g=1 then acc else if g ∈ divisors then acc &&& word p c g (r%g) else acc
    intersectRanks p c T rest next

theorem intersect_contains {p c e acc : Nat} (rs : List (Nat × Nat)) (owner : p ∈ owners)
    (hc : c<47) (he : e<period47 p) (hit : acc.testBit (((p^e%47)*c)%47)=true)
    (fit : ∀ t r, (t,r) ∈ rs → e%(period47 p).gcd t = r%(period47 p).gcd t) :
    (intersectRanks p c (period47 p) rs acc).testBit (((p^e%47)*c)%47)=true := by
  induction rs generalizing acc with
  | nil => exact hit
  | cons a rs ih =>
    obtain ⟨t,r⟩ := a
    apply ih
    · split
      · exact hit
      · split
        · rename_i gg
          rw [Nat.testBit_and,Bool.and_eq_true]
          refine ⟨hit,?_⟩
          rw [← fit t r (List.mem_cons_self ..)]
          exact word_mem owner hc gg he
        · exact hit
    · exact fun t' r' h => fit t' r' (List.mem_cons_of_mem _ h)

def rotate47 (bits shift : Nat) : Nat :=
  (bits >>> shift) ||| (bits <<< (47-shift))

theorem rotate_contains (bits s i : Nat) (hs : s<47) (hi : i<47) (hit : bits.testBit i=true) :
    (rotate47 bits s).testBit ((i+47-s)%47)=true := by
  unfold rotate47
  rw [Nat.testBit_or,Bool.or_eq_true_iff]
  by_cases small : s≤i
  · left
    rw [Nat.testBit_shiftRight]
    have h : s+(i+47-s)%47=i := by omega
    have alt : (i+47-s)%47+s=i := by omega
    simpa only [h,alt] using hit
  · right
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true_iff]
    constructor
    · apply decide_eq_true
      omega
    · have pos : (i+47-s)%47-(47-s)=i := by omega
      rw [pos]
      exact hit

theorem translated_index (v : Nat) (x : Int) :
    (((v : Int)-x)%47).toNat = (v%47+47-(x%47).toNat)%47 := by
  omega

/-- Each surviving cofactor contributes its resulting residue word. -/
def joinWords {α : Type} (allowed : Nat) (f : α → Nat) : List α → Nat → Nat
  | [], acc => acc
  | a::rest, acc => if acc=allowed then acc else
      joinWords allowed f rest (acc ||| (f a &&& allowed))

private theorem retain {α : Type} (allowed : Nat) (f : α → Nat) (xs : List α)
    (acc j : Nat) (h : acc.testBit j=true) : (joinWords allowed f xs acc).testBit j=true := by
  induction xs generalizing acc with
  | nil => exact h
  | cons a xs ih =>
    rw [joinWords]
    split
    · exact h
    · apply ih
      simp [Nat.testBit_or,h]

theorem join_contains {α : Type} {allowed j : Nat} (f : α → Nat) (xs : List α)
    (u : α) (mem : u ∈ xs) (live : allowed.testBit j=true) (hit : (f u).testBit j=true)
    (acc : Nat) : (joinWords allowed f xs acc).testBit j=true := by
  induction xs generalizing acc with
  | nil => cases mem
  | cons a xs ih =>
    rw [joinWords]
    split
    · rename_i eq
      simpa [eq] using live
    · rcases List.mem_cons.mp mem with e|m
      · subst a
        apply retain
        simp [Nat.testBit_or,Nat.testBit_and,hit,live]
      · exact ih m _

end Owner36OrbitWords
namespace Owner36PerfectInherited
structure Dictionary where
  count : Nat
  width : Nat
  valueBits : Nat
  buckets : Nat
  bucketMultiplier : Nat
  slotMultiplier : Nat
  displacementWidth : Nat
  displacements : Array Nat
  blocks : Array Nat

def blockValue (a : Array Nat) (width i : Nat) : Nat :=
  let block := a[i/16]?.getD 0
  (block >>> ((i%16)*width)) % 2^width

def record (t : Dictionary) (i : Nat) : Nat := blockValue t.blocks t.width i

def address (t : Dictionary) (key : Nat) : Nat :=
  let bucket := (key*t.bucketMultiplier%2305843009213693951)%t.buckets
  let d := blockValue t.displacements t.displacementWidth bucket
  if d ≥ t.count then d-t.count else
    ((key*t.slotMultiplier%2305843009213693951)%t.count+d)%t.count

def lookup (t : Dictionary) (key : Nat) : Option Nat :=
  let i := address t key
  let row := record t i
  if i<t.count && (row >>> t.valueBits) == key
  then some (row % 2^t.valueBits) else none

theorem lookup_sound {table : Dictionary} {key value : Nat}
    (h : lookup table key = some value) :
    ∃ i < table.count, record table i >>> table.valueBits = key ∧
      record table i % 2^table.valueBits = value := by
  unfold lookup at h
  dsimp only at h
  split at h
  · rename_i guard
    obtain ⟨bounds,tag⟩ := Bool.and_eq_true_iff.mp guard
    exact ⟨_,of_decide_eq_true bounds,beq_iff_eq.mp tag,Option.some.inj h⟩
  · cases h

def cofactorKey (stage length p m rep m' rep' phase : Nat) : Nat :=
  let shape := (stage*512+length)*32+p
  let first := (shape*1024+m)*1024+rep
  let second := (first*1024+m')*1024+rep'
  second*32+phase

def normalKey (p m b : Nat) : Nat := (p*1024+m)*1024+b

def normalDictionary : Dictionary := ⟨3214,45,20,1607,99654889030386917,947192107796941653,13,#[
0x4800195e0000000000016000004000001200d00132b4000c97,
0x65b000c002000008800000a000002803800000a65a8000000002,
0x3324000000001800c00001066400000000020040000002cb8,
0x4002000000000000001b006b38c000ce00000000000004,
0x233c0000cee00033b000000000000000100020030050008ce9,
0xa001800000d00000000000000098000090000002800c000cf5,
0xa00033e800200c67cb3d8002001000000c000000,
0x806c000019000343400800100000019f60000000004000000,
0x3501a7400b00d000000000000b8010000001000800c000000,
0x1000000ad68000000000200e00000000000000008019a98000,
0x4008005000000c00a0000000005af0000004000000a011,
0x100000020006d78024014d9d00000900000000000008000000,
0x230000009bfadfc00000040000006e18000000000,
0x726801000a0007240029c8a0000130000036010005b8fc002e36,
0x4012000001800c000000000800c000002000393c016000,
0x72d80040000000018008000013000b9400000000030000006000,
0x1c0020000050001db6005003800000a0007693a04000017,
0x13bf9dfaefa005803000000477b8009dd60000000001dc4000,
0x53d51e900000023d11e780227903c6de1a000000001800af02,
0xabd6802600100000000020080000000000006000000c000009,
0x10071ecef6200000a80020290000000018000000003000cf61,
0x2000000000400e000000000000b0021ee00000000010000f6b,
0x1be900000057d1be78026f8b7c200100000040010004000000,
0x9fc6fc47dc0020004fb70000018014fa97d40000010015,
0x70070000ff5005000000800000080000000000000020000014,
0x80f800000c00680e001800002980dc064000000809bfdc000001,
0x206000000000140240000000002051022001000000000a,
0xb004400304000040f400000000440e802200f81ac0c8000005,
0xc00001a834419e0c200000100020b4003001410e084000,
0x20dc0110000000066002002000000000200041b404400c,
0x12107079007800000107400000100200010000000003071,
0x18004000000854000214c011001c28400e00000f4230004000,
0x100000ac00b00142d400000000042bc00d0ae0088022154008,
0x12809a1cf0e5000000800a000865800000401f861005217b0b7,
0x100021fc00687c00440010f5000003c00c0000000000000000,
0x8978000004001000c49800000088180180000010064400000000,
0x8001d15e000000000c0008a18000014009005800000a008,
0x1945f800800002e45f62e917300045c00000008b6457c050015,
0x46280020170060000000004001461e30a007000c61002f17f,
0x2e3320008cac65231e00c004462c00600a00a8000000001,
0xec6ba35600000000000040080000000012007000000c00004a,
0x5c7263900308dd46e40000008da00023651b0019801c010000,
0x47a63ce004002000000400c000477000001000047523a31cc,
0x8005000121b90a00a800803b000006a41f2048ff002c0071f9,
0x7800000000692400000692389178064006000002c870026000,
0x5800001d27f92b8000002007001001e4a202f003800c000011,
0x4ac804a01a957002a5512a6000000253600001780000cc000,
0x2caf403200095e00b800a000004cadc0012b30000048000043,
0x961000000a000000000000000700e8010000012960000257c000,
0x3400e013000000e596000000000000002d0014b1800d2c5,
0x96a805400a0000134b400000000000010026000000000002200a,
0x2c00000800900125ae01e028001c00000000c8000024000,
0x1a01797300025c800e008000000000c971cb74006009,
0x60018058000011cc180012f700001c4018034000003a5e6000,
0x20008000005004806268e007996000002a0000004c6800b312,
0x6000000e01a0030000015360000000000135f000cd24000000,
0x2ce5400001e0004e4802c00400b801000b38200000066e4000,
0x60014e6c0580000338064024000003800c001398,
0x2000001c000a1580000233ba00000080013ac0050008000004,
0x51240120250000034008000000001e87a000002000286e015,
0x30800000600000a006400200000051f000000000051d40a600b,
0x52c800d4b0a5752b00014aa014803294400000f5214000004,
0xc01e00000000580094b4000000001801b0090000016000,
0xa6652ec030000000008696c0000000008000022a5a800800a006,
0xa74d38a9ba02400c00000000010018000050001002d36c0014da,
0xa7800140334eb00253a8058013000800000a006000000000e01f,
0x7000156e009553aa4e038a8653d8070003a79000c008000,
0x1800c000000ac75628000002003561403757eabd004c08e000,
0x35856c1601eb048000000000afe57400335cbadc0016b20024,
0x13005ac5a019b1080780520000000012c3600000a000c004000,
0x592ec92002011d91c041643b21005800c000000d8eec6a000,
0x6800000a00d000593c01e016b27005ec9a0000008022c98004,
0xb3f80900420040000000002000b3e802400767a001599402b653,
0x5a680196920360070028000000801000168c00c5a2404c044,
0x5ab8002002b518096d400f0b4e8000000000004000000000b,
0xb60001801a000000000ad7c02f0185aeed700100000000000014,
0x95b2803e000001802c00000000180aad916c7b63005c008009,
0xd0042da600802180140000000060002da2016b6800a00056cf,
0xb82000006d7000065bf80276db00680000000010005b580016d5,
0x7818c00172800d82c400a004b915c72e2a0070000004066000,
0xb6e8600c00a0000000005ba0800000172e005007c016000,
0x5d5400375000280000000090005d2c000071ba5000ae8e033,
0x380000ec027bad8018004004000000eeb40000000012eb2023,
0xbb98002ede023bb4dd88041761bb0000000b75f0000000000000,
0x1300000000030000000002000bbf00340b801802a0024000000,
0xbd1019400000fbcf000002a000bcd001af32015bcbde30004015,
0xbe5015000c0d200e00c6f900000008008000000be05eaaf4e02d,
0x5f900037e2009008000000900d00000000010148002fba021,
0x16000bf8801c02401f00600000bb7f001a000000a003,
0x88018000000001e0200018040065ff808a000bfa8000044080,
0x10297048020000607302e000c088000084005000006c01780a,
0xc1e60e306e169c15002400e007000000000200b00000e304a06d,
0x1001c001876018617b086009000000b084028000001802c000,
0x9ae1fc00000100700030f000002a0048006000001e1dc042000,
0x16e28f1458990070000005897000623c00188cc4180271020e0,
0xc6b800000e03ac640043170000c5b0018038000c59e2bc00000c,
0x510000000000c73820000800800de37400000000000100018d9,
0xc77000000202f00063b001c00e01180071d6012c7484f8000003,
0xc7b806f1ea000000000000000000000000e40230000000000000,
0x1081780ac105003047f1f200000001b000006fc7c0014050000,
0x645721e000005800000f902
],#[
0x5c224f0029888510e00108c508aa80091232a42f01c175952480023008790f4010057088f200bf0b84555004ff18f211846000e117c4053b860b81a0080cd1002100408595246802298e113d005335b08bb60283031e42609800,
0x68100280200b611490010305089b40299ab2a4530042d14226b802305c0800401002e1000e00802d845a10044f10a21d80206aca904c01035a1003a008063845b7004bf14228b8025f361158401100708be80290ab8441b00486,
0x1152090021f88790180105445489e00908305c16014091c22600025888a9298011b9b08954008b8d8440c0046b6c2303002722e11760011e2e548060180028449d014ca10f221802050c1704c0501970889e00aa228445d00463,
0x1422cb8026c0e111180102d708a3c009162845d4004d910a20b80215ae111e801145b088da028c37144320042318f234846025ca920c090086548e402002d1440b0080cb8f21e80c030a110680109161002e0280e21e4460041c,
0x59524b0022d8c4000c0103c508ab40086eb844e1004745c2253802832c5102001086e080160580028459a014d5b9524304601dca91240b011a3c8a6008ca21e4090042c5c22af0028cae112900133ae5488c0980428446000456,
0x1422518021b2e1153801398708b000084cb2a41c004055952448020f8e116f4010b57088d40088ed8456a014e55c22150029588511040105c40681400804d845e4004796c22d3802022e11140014cc65486a0084372a40902400,
0x10f2260020cb451050020617088f800980b06c05004015952450023188a92540110da0b80c0080a28441b004146810038060088a915401005a288220102f71443b0040b14227000a6cae111ec01249b08a5a0090eb1002b00407,
0x5c22fc002378e11230011f463c8e413008d1e45c00408b8f20300c00347907001006e3c88c020043844c90149b1422148026b087903c010e84548b000864b845a10044a6c227800a0c88a90600107470891202930d844b3004c2,
0x1952008020008a906c01181708b4800988d845ea014c0b8800e816018e11048011c160b8060081032a47b0081a6c221b0020a0c790d426006e5489e15008d844760042e68f20f802110a1177405232e3c8120480022a49200468,
0x6c22b9802118a114980111d6548c40080eb2a45f004161c22c300a6236116c001258708b8c0289c38440f014fc6c221c80a6eb6110c00106465487c02032d1003300c0c58a20700203b41b01402011b08b5a0294e3845c301475,
0x6c227c80a3c36112e401059a0d81c0100e28441c014dc682e060020436113d80110c708a9802910b844330055b6c229b00a1108a926c011f962005a0280421440d0042e6c2299802575c511040101ee1003204804384549014a8,
0xb8f207808022c4000c010244548bc008b8b2a42200493b8a2020021634791880112c7089240093621e45500461b8f22601401b6111f0013d8454842008aa38450f004de188004802072ca922c010105088de029ec21444a0040b,
0x1422d480a45aca929401071b08be60092038441800458b9520d8360034400e401029a2883401034b05c09004105c22ef0022f36110fc051dc40580400812d1e4250044e18f21d82801ae114c0015c463c8f014008b00c0200401,
0x6c22bc8024f341703c0500ae548300a8042844ef004535c22f080200ae111f40149443c8300082772a458010045c225b0022cac5105c010c5b08b6c009e432a4840080c1422f300264dc4008c0301065488e0101c3846090140a,
0x1c228a802162e115b40172db089fe0088ad05c1501407182004802012e11498013e1a0d8280100c3845520041b595212802178a113c801139708878009ee205c0800408595215802235c2007c090056288280082e32a40701c00,
0xb8f22a81001dca917823011b0890a0082422a42a00450b9524d81c01887916c010084549480088a21e41e004391c226c0022b345108c02009b08984028e2b8447000547b8a22500200dca904812002e2881a0081cb0240500401,
0x583603802072e112f00100865489a02034b8457300434b95210842000c7911007009a3c85c0088ab05c0f004035c227c80211dc7906002016e5493c058062845ec004325c229b0024c8e1126c05191708be000900d1e46b00407,
0x1c22ea8021aae11108015756548e20091031001b0040d103606802050c1003c0500d7088fe0091cd100050040158a20e80217b611120010084058100080e28446c004121422b9002628c7901c070017089f80091e32a48a01c1d,
0xb8a2098020f361102c053a1708bec00b0621441c00424b81a018020136117f0012cdb08b04009c77144500041b19524680e0b5c1b01c0102960b8240080c205c0e014011422d780a2a8e1117801095b08820008b220340c00406,
0x6840008020034791c401170708a360296771e45b00c066c224580247b4510b00201443c8c80088d714416004265c22dc8024e0e11478052a57088fc0095e38455b0040f5c2212002610c2005c05005a288520100ed845bf01487,
0x6c228400a168a117d4011cd708a0400b9222a4300041c1c22708024e0c791283d009a3c8e800866384464004856c224700208b4790d001186e3c8bc0300771e41e0200411523680231887909c0107db089960293370340600802,
0x58360d002048ca924c04078708bb602840b2a477004955c229f802f0b6117140131c63c8200800172a4400c40419522b00e0a0c790340d002e548ce0180372a42a0a80058a21300208880901001010708948008f0d8444e00493,
0x583604002078e110ec011d0708ac200802b8444b004f05c22bb002db2ca90e80124570898a00ab9706c0d0040e59523d002468a114f8050c0708bbc0081ad845880046e5c2244002bbb44002c03008508b700087431002100408,
0x11523b0023c2e117fc0177c508908028d63844e7004796c22a58021d8a1111c0120c70884e008a4d144320080119520c8080a08791a80100c708a4800821706c10004106c228700a0a0a11310013a061003a02804d0800700c07,
0x19524c8080b34790f4010f561000200800b845080051db8f21380c045ca91c02900443c8da0089621e430004121c225500267b6117200518842884a00818b8458500443b8f23200200b6112500532560d8040081771441c00412,
0x1422e0802482c510bc010a470886000994284487014141422fd802528a1160405079b08c16029302845fe004e56c220d00269dc400ec0b01863c8a603802d844570045f58a216002018ca907c0206443c85a008a02845be004ab,
0x5c2265802d788510ac01080708b4e0095c284507014c55c220a002b9880d00c01022e0d82c00804b844d3004c85c2248802cdaca9200010ec508a88008dad0400b00c021c22f200226ae11238011c2e548da0e00832a45c00409,
0x58800280a0008791cc01132e2884a0080cb040050140011523e002428a1107805169b08a2e0099172a433028045c22be002b534510e00204965480c008937144220042e1c22b500a6eb611550010cd62005e028023844550045d,
0x14230200a4708a9108011506548420384371e46d0280a1952510041188a91fc0100ae3c85a0081228448d0040e10f21b00220dca91d80a0046068080200022a43f004715c22e580231b409004010007088cc02860d1443b00816,
0x58a21a802048c7907c1f000708966008b4d1e4090042c5c226a00213ac0801c05005a3c80c0088f71e430010056c224e80a5d0c791702200463c83805004d1e4460043a1c225800a57b611368050e2e548721480822a40500493,
0x5c224b802980a1153405151b08bae028f4b2a4490043318801980205ae1182001014708b5a0286d72a495050036c22cb80200b611750010a9a2003a00816b84605004411c221b00237b611180013b47088ec009cc3844f0014ca,
0x181a05008008a11628012a1a2888201006d0801900402b8a2158021a361147401354708a66009d0d8455d0042710a21a0021636116680520d654898008eeb8441d005e214220f802040e116c001321654818008fcd8455a004e7,
0xb880038020288790fc010944548160086ab0400b004031c227b00202b611480012b47089720098d71e4730140a6c22518025f0e117a80500da2880800828b845d10043d115242802462ca903c0107460b8180080e2845c700431,
0xb82000802000a11740012e470887e029e6284459014a368f207802095ca9008020016100260080a21e4020046d6c2214802560c791882300ae548fe15006b10017014076c227000a1534791300117c7088f80089771e43602802,
0x1c22f9802600a1124c01121708b84008a8b845940042858a200802005ca901405002e2001a0580a284590004271422c980216b611774052b9a200460181032a4310101f58a21f00207ae114680168063c84a0f80622a4480043d,
0x6c2293002405c0800c0300170884c00ba22845190146e59520a80225b42007c0301442887400821708009024005c225000289b61158c050e9b08b400085e384402004725c2288802fb8a1134c01310708b6c00934284553014e4,
0x68a2068020d5ca921411005b08824008a822a4510048014222f8023e0e115e4010a9a288940101e3844ff0045c182e0a80a0136113a40127065485c0383d70240100400595229002115c510d0010105088ac0286832a46e00817,
0xb8f201004005c4004c030086549400201e31e46b130045c2290002310879020011ada3c8aa008ae3844c2014ebb8f21f810055ca91202201045482800922b844ff0051414226c80a732e11768012d443c88a0087c22a4110040a,
0x68120100400361179801244708816029c228444a0149a58a203802102e115800156560d81400818b844e30041318f217022008ca91d00402c708890008aeb845230048768f20c0021d8e1102001165b0886400998b0801900406,
0x14223a0025dae111a401410708b7e02968d8452c004635c2216002dc885110c010296548360087828451f014b7b8400781201b6111bc0536db08b520290ab100310040c5c22530023f8e117f00111962888800856b844d500414,
0x1c228400a1e34170200102465484403816308001004006c229780203345104c01056e2887a00814b2a41e0045219521b8020bb45114002045a200520081cd844ef0047259524c002085c510e801069b089580288638458200486,
0x68f20f00221dc7912006016e3c81004000d844380147c14221580a1ab47916c0103063c8e20d0063844c8004f76c227900251341b01c0101ee3c88a0181572a44200c0411524a00201ae115f80106c43c89c0083c22a4970048d,
0x58a208002040a11080013e06548060084cb1444d0041f6c223c00a212e114a4012146548fa038222845df014935c22760024c0e1122c0105960b8040081838448e0046b1c226580a660c791d04c00863c86811802d1e45e0040b,
0x1422b2802638e117200535c5089d000974b2a424004926c22b9002752c4001c0502d7088e400aaa2144490041810f2088021edc0900801005b08b5e02988b2a46100479b9520a0280036111d4011f1a2882c0080ab844af00539,
0x682e0700a0408a9274011b0708a1c028deb06c0b004116c227c002668c2001c05015a0d82000808b844350046714229280a56aca90ec0122c5089d60296021444c00404102e00802000e116200139c7088220297832a44001005,
0x68a20e00209347919001168508842028db71e44e0040214225580a0508a908c010a065484600838b2a49e0044db9522b836025ca92501500c7089a2008082844f401443b95211044005c5110c010c84548c00083621e4540040d,
0x68801d806070e1106801315a3c84e0082b72a45a0a8011952230040e341b03401022e5483a0480831e43d0f40010f20d002042e114c8012fc7089280281f71e4110180a5c22f48022b2ca90f00121c43c8ae0080ab8452f005e6,
0x101600802000ca92180401860680a01002b2a46a00411b9524b82401b6116e001195b08882029f832a4830041858a20b0020e5ca908c230006548920381028456b004aa59525380241b6117d401286e2004a01806d8447e0144e,
0x68a211002085c51130010517089e400bb0384554004446c22bd80a4836114f805314508bca00948b05c0b0041568360b00202880d0140100c70889c0098832a409004256c220200255ae110ec0136160480e00804205c0701402,
0xb9524e81801aca9218012384548d20089021e42000469195212008128a113d4053a843c8ba0085cd144250040f14223b802362c400cc01035a048080080438451700462b8a2248020608a9198010a5b089820081e28444c0144f,
0x18f223032010c7901802011a3c860008d83844600043fb88015816022c400240100ae0480800804202c0a00405b8f20b802052c5106401099a3c8da00882d1e42d00428b8f22b814048a112d0052d2e548c00580222a42c00433,
0x58a20f802140e11750010e1b08bfc00838284574004611c22118024b0c790240100d6548e0008de32a48c0101c6c222500a792ca90f401161b08908028acb05c1100409b8f20d008040e1108001101b08bf600976b84538005ca,
0x1c22eb80a7b8a113e8050a840b8200080e38455a004376c22c200a242ca90d8011c5a2000e0180ed84544004a86c22df0025a0ca913c010797089f600b46284537004645c2240802f48e1165c012a9b08b82008aad84581014da,
0x10f233002292e116ec0152160b82800826b10001004001c22cd00a030e11380050e1a2885600808d844ca0041d1c228e8020fb61151c05086e5494403806b844be0058a1c22ae8021a5c0d01402011b08a0e029d4b8444400597,
0x10f2130020d34790d80101463c89826000b845410052919524a80410361114005165a0480a01002b845f2004035836068020808a90c8012244548de0084b71e45d0140868f239802085ca92980300db0891a008883845200043e,
0x6c22e38027734400340103d6288500086832a41b0042458a2128020f0a115e8053c5b088260284031e40f0140419520c00e0cb6113100125c508bee0291ab84504004251422db8022608790a40115c508806008b771e42002801,
0x6c22a680a4d8ca9094070406548f20202b72a4290a4001422e480a0f881705805018508a80029eed8458a004391422400027b5ca90b0020117089b00084d72a4690c4011c22ee80a740a115f4010c16548f20093431002300407,
0x6c226980260ae11040015e8708a4c0080422a4380042e5c23008023eb611058052fc50890c029c0b8440d004ac595219802390ca91600403461003e0280772a4a301803684004802030a112f4053cae0480a0080a284500004f5,
0x5c226c80266ac2000c01005a2886800826b845ac005655c22a3802a28ca926c0408ee3c8cc018082844490044058360700203dca91bc12004454876008f2d8446b0149c5c222500297ae11210014f47089d2009a0d0400100400,
0x188014802035c790a408019a3c8040086231e418020041c221900209b44004c03012e2007a0580eb1442e0041868f21f8021c8e111bc0509c65484c020042844f7014761c225600a02ac400d405031b088b2028d2d84419004f5,
0x1c22b48024fb61164c011297088a60093e284424004b4580800802000c791540d005708920009043845e60046d1422a30021a88791b001101b08c1a0295eb8450a0059e5c2266802638a1170005361b0892c0091972a43208404,
0x14223c80227b611740013e1b089b20288a22a47e0047068a21d002015ca92900500d65487e008be32a45e0040259520400201b611558051d1b08a2c008ccd8441c014a558800580207ae1143401489a1001e01802d84553014f0,
0xb8f217806018ca929007038508a1200802b84416005d914221280a4ddca91e03100db08a32029a2305c0800401181a01802010a113e001015a2887a0080eb845ca0058d68120380200ac1001c0500c43c8ea0086ab845ad0042f,
0x6c224e002355ca92940400d708aa0009963844380145118f22f050008c790780a011a3c890008a231e45b07c01b9521d80a008e113c801362e0480e00808284606004a66c222f8020c0c0d01802009a3c88a0085571e46f00406,
0x1c22d780a58b611764011e045480800934d845990043e5c226b002c2aca922001184508b180298d71e46c024051c22f60023b8a1153005055b08bac028b6d1e40800425b8f21900c03b61121c050f562886e0082421e43800464,
0x58200680a010e114d405068508a24028a4b06c1000408142269002332c510140104c6548ce0203a28447a014441422a780207aca9038011b0708bde00900d8449f014eeb9522880800ae112640137d6548960084cb845130056b,
0x5c22c2002618a111600503ee3c8ea03808b845d3005dd11522500202361147c052986548500081e21e43e0041758801b80a078e113e0012f445490e008aed844e20140a181a0600801345110c010205088a0029f2b845ae00404,
0x68f2088022d8879010011b162001a0281421e4410042db8f21c002018c791902600ee548880c80b72a48108c0568f227002230e111f8051a1708aac009b2284426014501c225d80220dca91f81900570883e00a0021e40100400,
0x1422aa80a0d0ca90cc0405d654922008cad845df014d018801d802028ca90c001012e548080200170400300c006c223400240dc0b0280a002e2001e0480eb144400040c1422e9002172e11840013f463c84e06808b0801501404,
0x14226a8026f0e115ec05302e1001605800b1443d004326c22b28021fdca901c07002e548a40d80232a47001c0510f22b0022a2e1137c016f170884a00a9ed845a2004d76c221580a4a8a1146001025a2004a00812b8449f005e5,
0x1422c900a1f08a9240010f043c88e008203844c1004146c227580a422e116bc011dc4548a00091eb845190059d583608802018a112780512c708a7c028bd70200500c016c229400a502ca905c010696548a800832d1444900403,
0x18f21680a01b47915c0115445482c0086971e40100400682e00802005ca91280c005b089560293b72a4870880310f20500211b451130010386548520103771e43e01c0259520280204aca91b0010284548a6008de2844510046f,
0xb8f220814045c400540301470881a008a6b0801b004031c222500a4d2e11764011aae3c8080200031e430040045c2291002bdb479068010c1a20056018142845cf004036c221a002550c791b40d0086548ec0080c384487014fa,
0x59520e8022e0e1170401076e1002200804d845e5004921c22c080a3d36110c4013a5b08ad6009162844a60141658a2230020d0e117ec01294708988008ea3845fe004ce1c22df0027836117a0052c1b08b5002966d1e41700414,
0x11522c80220b6113c4052c5b08a620084c214408004336c223880a198e116100518065487201002284521004eb11524b00206aca9268011ad654840008dad8452e004de1c22a20027036115b80530965488400890b845dc00564,
0x1422ef002290c791cc43009b088ee008fed1e45d004381c224680257dc7911c0501850885a0296c21e4100046a11520e00217b4170280500c5088f80080c32a46d0081f59522d002332e11788014fdb0896802856b844a8004eb,
0x1c222800a658ca91fc04088654804010002845e1014c01c220980a3fac170100100962889e00804b0340200405b95229842028c790d80200ae548a009808d1e42000419b8f2050140036110e8011d85089c8029542844a700418,
0x18800680a0336117ac013c043c8a000840206c02004111422b380a798e1171c013a47089080298ed845b1014f15c2277002c20ca910801031708962008b83040010040019521f80e12dca904c13001708b600080cb2a4970040f,
0x580801802008c2002401019b08a6e0086821e4130041b5c22f4002088e115340509840b80600806b844340046c195202804052ca91b4010e56200720081cb2a463004271c22c5002265c0d02c0200d65484c00884d84574004b6,
0x5c22d58021f08a90940101560d8260080c28447d0142b1c226980256dc510200109d654886008b2d844bd0143758800780a04880b00c010084548440081222a49f004446c227d00a660e1144005228454916008c832a42a00411,
0x68f2148020ddca90701c00063c87e0380632a48500414b81a0600201dc7904c0800865489003830d84403004bd14222980a0bb6117b00106843c8320089171e45000c0868f2330021a2e114c4010a9708b6200bb772a49604c03,
0x5c227a00218b6117dc0535d65488800858b845eb004d4103604002078c7900802000708c1a0292a38449600412b8801380200ae112dc017bc708838029b8b845710041668801e802018a116a801376e548b209802d8440600494,
0x6c22a000a038e1154c0510db08afa0098ab844360046659524c80243080d01c01004708b260096eb2a42c004696c229e8026c2e114240108040b8120080c28447e01496582e06802090e117b40524d70887a008e2b84460004de,
0x10f22f8021fae116c8012b445485600844d845030041010f217802062c1b05001014708a32028dc202408004036c226180a5e5c510380105c4549500089d703401004005952178021fdc1b00801034708aac029de38451600488,
0x6c22248022f2c400ec0100c508be000808d1e46c0043610f2110021e2e114e801485a3c85e0089171e45900407b8f20c806038a11150050e9b0890c02898d8457a0140e6c22f680a178e11270010e5b0898c0287f72a49f02803,
0x1c220c8024f0a114d80501db08b800280372a425018011152468023e880b02401011708b1000a68b844c0004be195247008070e1127c053a6e2005a0580231e4480200318f2228200134791bc01192e3c8ac0481571e41c01809,
0x102e0900202dc1b02c0101db08a8c0092a2844bc004ae101602802032e115b80173c508b6602836b2a435004781c22cc802538a113e4051c9b08b060282b72a4620a4051c222f802100c7902008001a3c8640085232a45100423,
0x10f2140021088a91c4011f043c8ca008b2b8440900502b81a0380402880901401006e2882e0086ab844060055e1c228f80a44aca9114010b9b08a12008522844fc0149510a210002188a114e4051e96548e4008acb1001100404,
0x68f23a80215ae110dc016c85088fe009a42845f60147d19524a004115c1b0200100d708a80009e63844a500481b8f22f80e008e117b80511d708b7a0081d72a4a80040314222100a362c1704c010357088c200a063845d601425,
0x5c22448021b881b05c0101d708be2008bb72a46b03005b81204002018c7904411002e3c84400808384468004ac6c220a80a5bae113180138465492e0380572a42b0640418f2270340234790e0010c9708b000093c21e42b00455,
0x59521f002250e11688011d8508a040291ed8458c0141659523d80200b6117b8053cc508bf20298232a45a010081c22ef80a608ca915c01029b08b920280c3100250140814229f80a678ca90740102d708b6600a3ed1000f00c01,
0xb95217004028e114a005206e2883a0083ed84512014495c23000026d2e113800149c42884c0080a38456500454595200802002e112300150170881e00a6ed8454f0046d14226280254b41000c03001b088a400907706c110040f,
0x1c22370027a361126005288708956028fb72a4710c405182e008020008a90f40104165488c008ead0800b00c021422dc802518e113ac052c04548f40081f7144200041d1152470020908a90e8011cc70884402862d844d200486,
0x68800a80206dc400fc0901465493a0082a31e45704c0118f20b82001b479104011a5a3c87c008a771e468014096c220d8021eb47900401002e3c8560500eb845490040f58400280a005c790a007029b088b0028da31e45402801,
0x6c22c900a062e1115401640508a90009a63845a8014466c22e900239b6110780525170892400be43845e50041a6c230780a6c0e110c401239b088b6029ecd845cf0047b68f202002310a11614051cc63c8340d00021e43100460,
0x5952050021f0a117fc05086e0d8340081238452e0042b6c22ac00a0d3611460011d050891c0090431002b004015c22c3002e1b42004401010708b56008fe38456b004656c22ca80a7d3611554050d97088c400ae83844340043a,
0x1c22f400a212ca911c011556288160086a32a460008045c220c0028f08a910c011dd654902008b438456e0145a5820048020108791dc010d85089960293cd844db0041e10a21780217dc510980106450899c0289022a48000495,
0x18f210022018e111dc01155a3c8140085ad8449e014271422e400a54ae110e00159c508c1002844b2a49b0041e19523300e050ca929804041a3c88e008c0b2a4840047db8f21880a020e112d00538ae548f40a00a22a4060041f,
0x10160380201ae118240127565480e0086eb8445b004795c224c002c8b6117600136570891a00b8021e43a0045c19521600406b6111840526962007a0280cb845b40058118f22e83e020a1172c051d070887400892b06c160040a,
0x5c228a802c62ca9134010d9708ac2008f8b8445e0042214228880a30aca9040010e1b08abc0298cb06c170040d5c221c802badca90e812011708936009722845fd004921c22d880a76ae1118c01405b08b3602864b1001300405,
0x58801f80a0688a903001079b089c80291771442f0041310f2200023408a9124011a562002a02808284497004881c221080a702e1183c01375b08a420082a2845e7004cf5c22e9002e62e11190014b0508828029f6b84543005ce,
0x1422e880a31ae115600102d708ab600aacd1e4500045211524480224dc790e8030046548de0381e2844ad0043810f2018020b2e1182c011856548e60084622a44c004591c225e80a79361129c01386e54900148063844fa01413,
0x1952348020db44009c0303c63c852010022844d4014d11c222180a4e3451020020504288040086ab144020041d1152078020b8a11168052d57088ca008d0384440004b26c223500a045c791dc09022e5480c0300031e46608804,
0x14228d00206aca9158011eee548860a00238457a014676c22d20022e8ca90c80701d65482c00868b8458d00440b88008802032ca924c01208508aae0299631003d0140a1c22fb80a3b0e112000109da3c826008d6d845e10141d,
0x682e0180201345103802066e288700081b72a4300a80214225000a7c0e11500052c8708a7a00846d84567014606c227500229b41b0080200165483200824b06c1900402b84006816008e115f40117842887c0084370200700401,
0x10f22480224ae11390014d6e548980900a21e40c0041468f22b0022036111c00514ee3c880048083845000049910a200802002c1003c05006e0800a01802d8442d0147d1c22818025f36113b405040708986028a57144350042d,
0x6c221980a268c790c81300ee2002e0080f72a489070051c222480214b4400b40101c63c85e0a002d1e459004501422ed00a5308a90540114463c8de0f80571e40300c0018f2360080134790640119ae3c88600810b845db00563,
0x14227180a780e11700052a8508b280097eb8442d004bb142217802582e111b40170560480200800d844b00144414226e80a42b61179c012286548f00081cb84524005d21422ae80225ac200740501970895400ae03845fd00436,
0x59520f8020a885111c0100da0b81200808d06c080080268360580401dc510f80100c708a8c0083cd845300147910a203802130a1148c05351b08ada028bcd8442a0148e1c22c180a0e0ca90ec0706d708860009fd70801300c02,
0xb8f22480e04ae1169c0151045483c0082cb84567004735c2226002d8b6112d805335a04810010057144010040014230700a62345105c0204c43c89e0088ad844f3004bab9520780e00ae11198014ed708a7200a463845090048b,
0x1422f000a2b0a110b00504043c8a4008ac31e43805002195240808105ca91540b009a3c8440083d71e40c0040519523f0020836110f0051ac454930008b0b8458e005f318f23a81a01b47917c0119c43c82a0081e38448f01437,
0x1c22e480a0436116cc0517ee5482a0a80031000f0140f5c22768026aac0d0040100170896600838384415014f41c230300219ae115a801025b08be000948b2a49f0048c5c2258002bcae114b4010e16288220084eb05c0600414,
0x101200802000a113b0011116068060081172a49200402195202008002c090080101442889a00833714444004295c2272802d6aca90a001031b08aec0088ed84423004ef5952328023d0c1000c0100c40d80800820206c0100400,
0x68f232802138e1109001389b0897e029ac21e4120042b1152120021f0e1134801029b089f80284a22a4a10044b1c228900a068a114a405099b0897800864d05c1200407115230802458e1153c010f445493c00906d84539014c3,
0x19524380403dc790540a01ae2881400854b8458f00542b8f22900a038c790f83d011a3c8d000848d844420147f1c222c00a1eb6112080534da288400101ad1441d00809b8a22380207dc5101c010704548c80091171e44f00801,
0x581a02002052ca91ac012616288340085a28456f014d718f202008000a111c8052aee3c8240380e32a44a00422b88014812020c791043d00d60b8180081431e4010040068f21580207dca90780e005a3c850008422845e900491,
0x68360d004040e11654053e46548880083a21e41b004426c229f80a4536116f005225b08bec0288238441e014711c224a80a5a8e1164805041a0d82e01002d8457c004c318800a80a0634400fc03035a0d8220100a38460f01423,
0x10f23080225361131401189b08b72008d23845d2004451c22ac00a3bb45109802054708aaa02890d8457f01439b8a208002110c2004401010708a30009deb84402005da595254002275c511340104445494e0089a20340900404,
0xb836008020034790c4010687088c2028f371e41b014026c22258025a88510640102043c8480085572a4a101c055c221f80267ae115e401251708b6c00aec3844db004281c22e78025236117e40511845485a0086e22a46a00423,
0x58a211802198ca905801034708930029b032a4500080f6c22ff80a2c2ca90c4011b8508b64029ca31e40a02800b9524c02201ac5108001096e548c21100371002f024031422f900a388a117bc013cd708a7800a2231e44708802,
0x5952370021edc1b028010185089f6028fc38459b01497195248002018e1106c013e843c8bc00816b845ed005bf5c2242802df2e112e4014206548a601020206c1300406b9521202202361170801131708984009c6b8448200445,
0x115219802152e117f001139654940008ec21e4670046259523a002150a1100401000508acc0093cb845f9004215c2204002cd0e115780502c40b828028137034090040410a20f802113611520010c565486e00810d84585014a1,
0x5c22b2802942e11608016a1b0899c02952d844910149fb952320060108a90d80117db088480085772a46a088055c22df802f5dca929c0200c50887c0080e21e42a0040e1c22908020e08a91c0010b6e288320085022a47300411,
0x5c22bf8027aae11320014306548380102432a49601c065c230700240ae116f00124d62885200832d1e4770046818f228086020e111a80517da3c87400804b845450041eb8f21200602dc400d403006e3c8c2048043844a70042f,
0x5c2245802630e1168401055b08b9602994310027014051c22f080a3daca91f40106db08b1600890d100110040c6c220a00a558e110b4053ec508afc02962b2a42e0044f18f20982600081b06401021b08c1002902d1442f00806,
0x19522c80e09b61154405321a1001a0080eb84411005d71c22b380a402c1705401004508b7600991706c130040c1c221500a34b61115005195b088a2009f4b2a44000406b9521682a008a114100508db08a9c00970b844f600472,
0x10f21980229ae111a001132e548e60280a3845a40047c1c227680a5f5c7919c0400db089ae0091b71441f004085c229d8024408a90f001054708ac8028e638452a0142a6c226a00a6e34510d4020217088900094422a4790046a,
0x6c230700a608c7906419001a3c8860087971e46a01c0868f2018020b0ca918807049b088b4028a8b0800701403595250802288e111c00530c63c8ac08002b020010040068f220002250ca927c01082e3c854048123844ad004c2,
0x6c22ca002788e1179c012e170892800a1ed8447f004081422a380a160c0d00401000508c02028cab2a483004905952018020a361125c010297089a200be17100010040068800b806058c79164190056288640081a305c030040a,
0x6c228d0020d8a1136c0126c43c8e0008c6d844250141e684009806022ca9024010a050899a029acd84557014e31422868025b8c0801405001b0881000904b1001900406b9521b00a0136110740127ee0d8320080828458401477,
0x181a0380e003451004010006548be0201821e43900431b9523c85402ae1106801232e2885000840b2a4a200485181600802002c0d01401025a2887c01016b024040040410f23b00226ae1139c01529708a9600bbc32a40a0100a,
0x5c22aa002a83611098053d1b089400286031e45f020021c22798027c3479124010d561001a0280571e43301c066c223180a3408a9114010e84548100093221e43c004385c22c88020eae11544016ec65494a0082d71e47000803,
0xb81600802000a116340100865481603844d02c010040058a21c00205ae1136801685708a2e0081032a42b0102158a21d802008ca92a0040457089ae0084831e42208800b9523e02a02347903001028708878029c621442e0042a,
0x6c22b000a0dae110800156ae5481605800302c0200800581a0300200aca913c01061b08b3a028a23845b3014d3b84001806005ca90f01c0057088ba00909706c04004085c224e802a08a11428011716549180081c3845f000432,
0x1c225e0024bdc791d808025b0894c0291e38453901407115225802070e113e405281b08a46028b4d84427004bc1c22bb00259b45111002041b089c6029c4b1001b0040b682002802008a110d00108ee2885c00860b2a4120045d,
0xb8f21e00a02b40b00801025a3c89e0083a21e405004245c224d002d30c791943d005b088d20095e3844bf014c9b8f21c80403b6112a4013eda2888e0101cd1440a004181152070021808a92200101c7089f8029b4305c1200402,
0x58a202002020a1165805275b08bc0029dad1e41500423b9520400e012e11474014b9628882008462845d30147018f21405000345101c01066e288620080431e468064035c22ea002b7347914801132e5487e11004d1e4120045d,
0x14228e002408e115f00101d708ab4009e4d845660049914226e0021d8e117e4050246548180204c31003f0140b59524a802128c790ac08006e5488a0180a3845f6014abb82003802008ca91c401005654924008d0d8442c01496,
0x682e01002018e114080523c50893202832d844ec00405b8a21b8021208a9244011ac42888000860d845a600498683602002010e114fc052e1b08ad200870d845290142859520c0020b88510f401008708b72009183845bc0140e,
0xb80800802005ca912c230046548ee01006d06c01004001422510023708a905c0106870898a009ae28449f0143110f2258022f0e115fc05131a2889a01014d144100040d11522a002278e1110805155b088d8009d021e44800429,
0x688017806048e1122005061a0b80a0280031e43106801b9524404201dc100340b006e54822088002845d90047268f20d802212c5111c01056e3c80a02800d84435014315c2214802872ca91540119db088e402968b845e70042e,
0x58a205002182ca9178011d170885e00884d845ac0144a58a206802080a11488052f1b08bd2008fcb845dd005695c22d0002060ca91e80204c508b3e00884b844e9005ec14221400a7d2ca916001008508bb8008d571001902406,
0xb8a2200020c36115bc05354708a90009d4384452004066c2217802422e111bc0134d70886400a98b1444a004051c22c280a175ca90380e002e1002a0180238444b0049d1c223f8022fdca922c0e01043c81c008cc28440a014fc,
0x6c227a80a74ae115a4017a1a2883200802d00c010040011520e8023a2e11798015a1a0b816028023845ff01421581a0380203aca90840104c43c8a2008b022a45a0043619521d004058a112a0050e5a0d8140080d702c0200800,
0xb8f22581203b4790900108043c8280084571e40e00c09b9522a016028ca92000707c454934008ca31e47710c0368f2308020236111ec011b0708922029a8b06c04004045c22d4802a48c0b00c010104548400092eb8446b005a5,
0x195203004132c0300401001b08876008aeb2a4640047c11522e80205b6117c80513c508b4a028f6b144500041b5c22d3002545c4007c0900562882600854b05c080040eb9520b80202ae114b0012c1b0895e029de31e43a09802,
0x5c22b60021c8ca910c02019a2006a0080a2844ee0046b1c22a700250dca90300c001b08a7000882384451004f96c22ba80a372ca919c01259b08802008003845cb014b9b8400d816010e111500536c6200220081830400501400,
0x1152130022d341704405025708b2600b5830200701401b8a2230020836112f8013b1a0b8280280c384551014621152318023a8e1105005391b0887c008443845110144a6c229d80237aca90a801201b089f6028d422a4a00048e,
0x19524480e048c791002200da3c8d400892d1e42a00454b9524882a02dc790500900ee3c8a20200c202c04004081c224b8025b5ca926807011a2883e00816d1e4670042619521e802098a110d40534c7089a8029a2d844fe004dc,
0xb9522e824012c1703801015a200020080032a44c01c1c58a20e0021236117e0053e4508adc0293ed84407014f718f221886000c7900c0101070883a009a8b0340c00406b95210038012e114d4011d6e3c8a80380a2845eb004e4,
0x5c22778023f5c03004010017088020080020340b004055c2220802328a114d001071708bd8008a4d8457e014ad1c222d00a3836116ec011a062002e028022845ae0045f1c22e880a31aca92900115d7089f0009402845710048f,
0x1152360022f34510a001045b088500290421e46000411595228002208e114680109040b81402814d84504014aa10f22d002278c2004c0100c40b81a0080971444f00416b81a01004002ca90c00113050896e02940d845410145c,
0xb95233028020a117c40519170892c009a0b8457b005cd68f238002318e1128005102e3c8b401012b84404005ba681601802015ca92800900c508974008c421e4230041d5c22fa802452e115e00177040680400816b8443e004e0,
0x581a0400201ae114040116ae5484c0480a384426014f16836098020188790740117570898200b90b8453e005c56c22268026d34790cc0100c63c8921180772a46304c05b816018060008a90bc01176e3c83a03806d06c1900401,
0x1c22ed00a19ae1128c013497089d600bea28453a014c96c230080a2eaca91d8010906548d600810b844fe0046e680601004000ca9248010686548aa0382b710031004025c2262002aa2c51088010386548a40203631e40c01004,
0x681602002042c400740503ae018040080222a4720047a14221b002098e115800509065487002024b845fb004dc19520a80e133611428013986058080080238442900491b81a0400400b42000c03000708b3a028d8b2a43900421,
0x6c224980254ae11604015fc43c8d200866384523014786c226680a565c7918008015a3c8ec0089a3844a6014166c22680022c0a111180102ee549180480222a435004241c227180a6cb611434012996048100080632a40e00412,
0x6c222b00a362e1141c01285708bfc009e831e4520100168f21e002035c400dc0100db08920009ad71e42601403b81602008002e116f801671a288620082ed1e4390041318f22789801dca91b00a0087089520094d71e42300802,
0x14223080a3cb61163401148508a86009b8b034090040418f20900401aca91f0011fc63c82a038083845e00143f5c2265002240e111a401256e5485e0a004b84544005c41c2217802582c510ac010b0508b7a0099c38442c014c8,
0x5c2302002d48a110dc010f5b08a26029c0b84413005f15c22ca802deaca91fc010c9b08aa002826284503004a71c22b3002660a11024012d850898c0298ed0400700c031c2236002708ca92600101c60580a0080432a41e01009,
0xb9524683801dc791a40600865493c0103c32a40f0080911521f0024308791c8010c043c8640088ed14437004091c22760022d8c1700801011b089ac028e6d02c050040611523d8023388791bc01168508912028a62844c90143f,
0x5c22a68022bae11340010b162886200814b080090040258100180200dca91c81b015a2885c008183844af014961952508040b2ca9008010d56068140080421e43500404115200802005c0b0140500060b80a02800b0400100400,
0x6c220f80225dc4000c0300060580c01008284589004f11422a480a48b61115401215a2003200804b144340041468200680201ae1124c0146070886a029d4d846100140418f20d802010ca919001065a3c80a008d4284462004e9,
0x1c22f4802540e115bc0507d6548160093772a48e06c03595242802220ca90400101443c8d00080cd02c060040159522400215dca90e03100850891800814d84596014701952308040a2c4007c05015b08ba60284cb845960058f,
0x10f23c0021b8c0d024010046548ca0200e22a484004531152408022134511000101ae5486a0880a284439014ac5c22cb802a70e114c8050bc60580e01006d8451c004e514223180a642e11704010dae0580c03000d0801500405,
0x68f225802072e110700161db089be009ba3844f50148e14220c0022c08a9028012487088f0028b0d844a2004d15c220c802b62e1154c01236e3c8e40200ed84462004c0b9523d8040108a901c010c460b8160280ab845d000562,
0x115222002040c400d405011a3c81c0087cd1001f00c05195216804042e114580129863c8480200622a4470041310f21d802272c2003c050056288740082d72a4010040019525380e025c790d40900463c8c20d004d8446500446,
0x14222a80245b42006c0301965491c0091570800500c035952088022f361157c010f070887c009ac3845f2014155c222f802d50a1103c0516db08b38029003845b2014ce6c22ee002168ca904404062e2001204800d02c0700403,
0x6c227280a33b611008013505088b60280c3844fb014396c229280a048a1163c012e1654828008e622a48a004395c2223002b00e115e00103070880200800b2a451004506c22b100275b611488051d8708aea029ced8459f004b0,
0x18f23388600ae1175801756e3c876020123844be004926c2274002120a11190010a5a2888c0082c22a4100049814226c002088c17050050207089fc009a3702c0701c00b8f23c01402b6112a0050f060b8220280222a44d00466,
0x1c224080a0eae11640013b1708c1a0097b72a43e0300258a2218021134791500105c508b2a028de31e46a1300119523980e00b4790500117ae5490803008384444014a3b9522385201087901c0119c6548d401042302c0800801,
0xb95205014000ca90d802090508820009f232a412008255c2214002a98a1146c05271a058100080eb844a500536188000802002ca9250012656200420081031e42a014015c22cc0027d8a11560050c9b08bc40291170400902400,
0x68a227802050e116ec0137c60581200806b84471005095c22e1802868a11178012bd6548ae008e0d845a5014ecb81604010000a11378053d4708bf00289eb8442b0046b1c22bf00a1f5ca92401900db08ad002804d1e45100458,
0x5c22d1002e8087903401024508baa009dad844b1004175c22f700241ae1177c0113c43c89400886d844ee0045611522b002108a11478050d9a0b8080080c32a41300802681604802020e11010013904068020080022a49300482,
0x58a224802030c790cc11011b0886e009c0d1e41d0043fb8f20380e000a1176c051f06548780384772a48a018056c223a002268c791c028009708a3600aded1e45a004595c22b10021e5c791100201050892000964b8459f00458,
0xb9520801c010c0b02802009708a4a00b2ab1444c0042e688018802025c1003c090057089d000b0422a4190048a582e00802002e112ac013e46548f803818384410004cbb8800d816015ca913404009708a50009df72a43d02805,
0x11524c802252e111b8016486100060080e28443c014595c22cd00253dc2005c0100c43c82e00850d845710042c59523000240b6116b80119062000e0281ab84431005941422b0802515c0400c01004708c02028f8b2a49d00430,
0x6c223d00a02dc51014010bc45483e0090eb845ef004ba59521180220087914c0114465482803848d05c0d0040a6c225b80a758a112a80122ae2880400862d02c0a004055c22f28025e0e11528013cdb08a6800910b1002300401,
0x18f23b050018a1179001135b089e8029b231e43904c045c2297002880e1124c01236e3c81a0101172a456084026c221e80a1736113dc0507d708b500080e384490004c96c225d0026fb479180010bc5088da0299d71e44a02001,
0x6c22da00a07dca924c0100442881600852b845c5004b468801b80601aca90b4010c4508b4e008d3710021004045952518024bb479098010b863c8780a008b844f10055f195222808018e118000103ae3c82002802d1e42300409,
0x14223380a24b6114e80524565494c008c4304007014011422180022b8a114b4011056548d2008a970801d02c031c222980a50b6111f4053d5b08be8029463844560149011522f802290ca90200706840d80a0081a28456a01481,
0x682e0b00a02361130001312e549320700a22a46500456b8a205802158e1105805158708a26029042844b00140e101201002028a110f405115a0b82602814b8459b005b51c22c8002360e1163401065b08b6e008a0384550014c2,
0x1422f500a74dc7914c0601040580c0080372a45c0100510f20f8020c34791a40107c70893202974b2a4660040b101a02002052ca90a40122443c8b80084c22a4280049014220980a28ae111d00168843c838008ca21e45900432,
0x1952440040edca917c0c011708974008c83020010040018f20280a002e115c8013a17089f400a0a2845ad014921422f680a100a111a00108ae5483e03004b84537004a4195225808098ca922c0107db0888c0098cb845c6005ed,
0x59521900223aca91640123db08b0000936206c0e004015c22200029d5ca90641900162004a02810d845bd00461688001806002ca91bc0110c708c200295c22a4a20047f58400f80a02881b02c0101470883e008c82845b000410,
0x1c228e0026eae112f40114c508a660091821e4440043b18400a80a020851068010b570887400b857144110043311523b8021db40800401001b08a860094a2844b9004c6581a05802058a113d8010cdb08812008fab844030057e,
0x1952488040a8a111a40119c45485c0083222a4310046210f212802220c1703c05029708b8e00865706c050040b1c226f8023f08a91b8010ac43c8c4008beb845f700589102e06002008e1174c0521ee288280084a22a46b00438,
0x6c224480a392e11400013eae3c8b802014b05c160040b1c223100201b61123001275a3c86a0083171e41f024061422f9802770e11288011bae5482c00808b844210057db81a0200200b611324050d5b0889802996d1e47200444,
0x19520b808020e11770010f1708a7a00a48d84586014935c2261802f18e11094050a1b0889e028a172a465064021c22ec802502e115f40104840d8280081631e40e014026c22e180a4bdca90a02300863c8960c808b8457a00433,
0x688004802030e11588013946548a8010222844c2014785c227b80251b420014010046100360080a2844ff004e6b81a0500202aca90e0010e8708abe008a1706c0e0040559523c00210081705405015b08b8c02972d0100100400,
0x68f23c0021bdc791880a01050889000966284482014246c22490021a8a11250052657088ec009702844be0047b5c22e0002838e114940503050890a008bb71003300c061c221400a2cae11030014f84288460081ed8454c01466,
0x5c22248020c2e1172001456e548dc028097100390240268f21d8020e5c7919402019a020060180031e4510040119524d00e0688790b80109c6548d80204971e42501001101a03002038e112a005140508c20028d222a4370042c,
0xb8a20d00204dca90c431000708bc4028c2d04009004025c2211002dbae11518012c9708ae800888b845f4004e514220580a0908791ac010bc6548400100a22a474004726c230480a430a116f0053d05088d4029a431e41405000,
0x14228400a3508510a401006e058120480038456801457b8360b80208b61154801349b0883000884b84452004ee5c2209002710e116940524860400600802d8445d0040bb8360a00200b61163c0133c6548ba01030b2a47e00494,
0xb9523a022010c0d0080200043c8e8008b63844ee004c76c226c0025fae111dc016904548fa00902b1002701403595202002355c5108c01054508880009ee21e4710043414226400214361145401084454946008dab844150054b,
0xb8f217004052e115300117da3c8880089eb8454f005e019525180e01b40800c03002e548ee1080222a40300420b9521b836010e112c4011cd60800600802b844cc0051bb8f235810038c170100102043c8680080e22a44000496,
0x5c2226802e30e111d0012ed708b1800982d8445e0045b14220b00a08b611084052a0708c0802808b844d2004e418f20e826012e114480105da3c80e0081a38443700482584005802038a117140138d60400a0280031e45a02803,
0x595225002320a111040509560d80200800310031004045c2211802c02e11624011e9708b9200b3eb84458005996c22ea802338ca918c07080508b10009cf71000500c071c22f580221b44006c03019a0801e0180228454b0045e,
0xb84000802003611378052cae2885800842d8451e014be59524380222b611814051bc4068100081230340801c025c222700208361146c0511da1002e01807714429004051c22b8802478e114c40121db08ab600992b2a45c00484,
0x14228700a09b451014020107088f4028b6d844a40045a68f22500208dc791d006006e3c86804010b845cf004601c227b80a6908a90240110045490c008ec22a4a50044c1c225b80a72b611384011d6e3c8e20180430340b01c01,
0x1708a3000a40d1e410004565c22c9002c5ae1136c0165ae200160580022a4830040c59522e80214b45100802001a3c81a008da38443d014e6b9523e804008c791801100962005200814b0801100404
]⟩
theorem normal_landmarks : lookup normalDictionary 2106369 = some 1024 ∧ lookup normalDictionary 11707476 = some 1049 ∧ lookup normalDictionary 24290472 = some 1027 := by decide +kernel
def maskDictionary : Dictionary := ⟨3444,74,11,1722,99654889030386917,947192107796941653,13,#[
0xd78003000000a00b00000000000000000001aee000,
0x6be80000020016bd8004004002000805c0000000000014018004,
0x1000000e00000380080060026c0b60000001a000000800a002,
0x30025b2600e00200280200040000028000002000b614002001,
0xf00040020000000001b52d9400100000660000008000004000,
0x80000060130010001b5c00c01e80640080006d636a800a000,
0xb0009b82dbf6dc80140020060000000032db46d80000000000,
0x37640300006e90015ba2008000000c0080006e20029b86000,
0x20008de26f08001bbc00000c80000420000000001bb6003,
0x4b7d8000df40008000020deb00337a8000de4001004c040de3,
0x70037f800200b00137f00000000030000000000001b7e4000009,
0x138015c2c0000003844006001706b81400e009000380c006000,
0x6000c00200101680040000070008018020002002b86c00a000,
0x71b8000004e340008000000e31001000c0020000008004004002,
0x72d801400200072c0001c9e0007268035c96e4571fb8f4002e39,
0x5ce4e6d00000240000070003990006e63009b978004001,
0x3a8400200474e0001d3200d00400080000000013a14004000,
0x1280000120000000005d66001000001800a0007510000004000,
0x20000002000003800400aebd000006802400075d8005d6a000,
0x2bb68000ed70003b4dda4ecc7648000000ec80040005d88000,
0x7758009dd40007723b8c00400077000240020010040021dbe000,
0x3bbc00c0000008000000eec003004c000002000002c008000,
0x5de4002000000000a00000080280100020000020000001,
0x9e1001300000080000090308000000eff0003bf9deeef6,
0xf180000001e2000e0028000000f0f000000001c000,
0x79a0001e66f2a000bca40040000030001e4c0120008004024002,
0x7ad00200000000000001eb20000043d58000f500010001e8c002,
0x300100000000028050000f6f7b30000000f630008001eb801c,
0x53e21f0e0040003e18000f820003dd40000030070000004013,
0x1980000000070003e40000000005801801c0000008031f12003,
0x48034002fa0005be7400001700200a9f260130000001f22003,
0x1f6efb30070001f5e0000000025f5c0040000001f5afa6,
0xf8001f980000000019f94000004000df82fc00000001f7a000,
0x63f60006fd30010010000000000000002400000d0018010007,
0x3fe1fecfee0013fa8000006000002dfce0007ef8009fb6001,
0x800602e000001403e01300400000000010007fe8008002002,
0xb00040010b100042c214709484380120f0000001801c001022,
0x40c10d7869433c0010ce866001402c00a0000042186021,
0x8840014000000882004c00110087e80200010f600043c0054009,
0x10000006003002005622c007004801000001588a444c000001,
0x44fc02000a000000227600088d800c0160000058000001118,
0x3c690072008000001e33a00000046722f516f0018000014000,
0x200000060048e3002000d1ba00400500031ae8d6001a356004,
0x480c00120100000264011f800c00023e600200600080071f2,
0x4c8de46a003000486801b210001800000800300e0000001209,
0x490000000391f8054000008001c8ec00a00591c800803a000,
0x92b001801c000926490c000000000000000e00f0000000000014,
0x149cc00600093849ac00c000930800002525d0028018000001,
0x94300024fe01100c800800000b000c9f800000193c804c010005,
0x9604a8402800c0030008008000000001400c005000000c000008,
0x380ce5a20000000004008003001010c0000019650008002000,
0x480140000080114c526180040004b90018000005807a5a4004,
0x800a64e00b003804000332400080200080009910072639315,
0x2803400e00b000000665d32c00100180000080118110000000,
0x3001000000a9ac000004b34b9a2005c00000099e000a677339,
0x2d00066c535c000001002c0009ad80000060000000000004000,
0x180013a69d18000132009001ce74025389000005e6db363,
0x4ee0000000005007c004019003800276a0019d38010010014,
0x51b284800500680027de00600d801c0020009e1805000a004,
0x200ec00800400100068f400a001000000000000d011e8e546e,
0x11000290800300f000000800000151f40000000268000002000,
0x24012008001524400000700a80a4016010a450018000000,
0x9004a9420060078000000000009800292e000001001692b493,
0x1400556c0000002ac800000280300034af00052b400b4a9,
0x9810c00001800055f400157900055dc0a60000000006ae8000,
0x200280140000048000000047005d66ab32000acb0002b0c000,
0x8072000ad78000000000ad2d68c000033ad0801c02959b,
0x1c0000000005700092006001003ab795b2003000800000a,
0x40c80080000012d3f67400e000004e00caf5d70c0055c2,
0x5b600156d4b68800000f6adb5580140080070070086d4c000,
0x5d54000006b9f5ceae17701b7f8000016003000005401f6fd,
0x20012efc006bbe002000577900b00000000180005d9eec5761,
0x10024000bc4803400178400000200000020000002f0002c,
0xbd1001ef40000001011c0000010058012f1c0000000056f1a002,
0xadebef5a0210148000000000008de9c084008000000001a00a,
0x3003c0040030008016f8001b0040000028000003def80017b6,
0x4008800000000580000017c600000a400000b000df08022000,
0xbe68018008001be60000002000be58000000017000001c000014,
0xbf1df82fbb7d50045f440000000218000008000be800000017cf,
0xe000401a000bfb00100337e90075f9c0080130005f94006006,
0x5b800400381fc0e000c0458040008056ff400000d5fe40297f7,
0x2e0d006c002c19e0c704e00200300070440110280010000000,
0xc2c0044002000007007000006400d60d4010011000002c002030,
0x1000310600100de20400187505b806800e00000f000000002d,
0xc5b800314189c00280000c8000c4d624802e0010008000000051,
0x5813725807400080ac000000000002000000f059000b20c001,
0xcb6800c00800000f000c05400000000032d996acae000005a005,
0x36628000009007009000400c00381741df97300a01b0000023,
0x19000333e00300e8000000000006e66f31998b0010000002000,
0x8400a0250020008060000006016b362029cd20044002000,
0x440110000000ce1004400200fce066ff37d9bc00066d80019b4,
0x380008000015001671400c01800067100000bd009670c000008,
0x132000005676000c008ce7e7373939c600081a00ba021,
0xcff803f3e000d00500033c8013000000b3c79dd003031400200d,
0x30028004009000800000400004c80000000030010014024000,
0x1e848055a0e000000341a00a000682f40e0510000024000028,
0x1d0000003a1300000480360000000004016039,
0xd0e806800600c000012000fa1500380000020140000030016024,
0x8007440000006800343e01702d800c02600300000c405e001,
0xc000000000689001200004b011f44400700680001c6000,
0x200001100000328000002179000019800400cd1380780140c4,
0x580034880b5d21000002c10cd1ae8d0044002d190007462000,
0x1de000002806c00000000c000401402402f801c114001,
0xd2e8010006000d29802400a001d2900a749e09a000e9301ae058,
0x8290004002000017c001a68002698c062048d300000013a5e,
0xd4b040f526000d446a1c000014050e9f8000003000011802e007,
0xa0ead3567aa90000007544010d5000bf5340000020040001a97,
0x35c0022d6f80675ba000d6c8000004000
],#[
0x4182c090042001423754c030400100000039a50808170047900507a1430206c012a401223d50c340800c790042a39181706c010800b019150834080040b00420e9430d05c011e401529150c5c51004a9024084941171e4040000001af460085100479004054d4c17010012a41b03d750c5c20024510040afd4c172a41400000048f5085c40004a9004276943030340700000025f,
0x50c2c40004a90040a014217020030000002154605c790040000006694c031e4110000003a550c5c51004a90a808cd4617024012a42312204082c090061100400ed4c0d080030000003bc4085c1002c00000010943170400b0000002bc5085c09004a9088884d06170400106c0108e15305c0d008510045055431702c020000002a54102c0801400000018942021e4018440551e6,
0x50c5c1b004a90a48884f017040011440108115082c080140000007d14c0d1e401844012bc24300c0b00800000045d0c0b0800184401093350c5ca900c000000b190417020031440100895185c51004a90084d7d431706c012a4192aa14105c1b0042002c22490c028440100000011350c087900611004c95d040302c0100000006350c0c0d0040000009711802144011e4010954,
0x5185c51004a90482d994c1702c040000004034102c080145100401f543031e4010000002605040879004a900406c14317144012a41c02bb50c080d0041b00469050c17024011000101384302c100161100424d5431706c012a40612be50c2c1b004a900488f50c171000b0000001515305ca902c00000122543021e40184405325050c2c09004a900469054c17144012a4091c70,
0x50834790061101487b14c031e4080000003a15305c1b004a908431314c17144012a40c04754185c1b0044000c03ad460b06c012a40122dc50c5c08004a90240a5d430b03401040010a815080e110040000007994c17144012a41913f65305ca9064000001245430d1e401844053a4f5082c0d0041b0040774d8038440100000000550c0851004a9004a8f946021e4018440132e3,
0x5305c1b004a90a44ff946172a40a00000038650c2c510061100409cd41021e4018440119b24105c400040000002754217034020800101d85085c10004510042875420205c051e40101e65085c7900800000088d4617144012a422036c50834400047900400f8cc02844050000000005305c1b004a902c90f14c172a4050000004845082c51004a900447814217144012a4021a1e,
0x50c5c1002c5100428c54c17144012a4292bfe508342000c7900400e50c021e40184401310b41008510047900421350c03020010000001143c05c090041002c00494c1710001144010c2650c080b00451004290d4617024012a40923385183440004790040c714317020010000002964302c040061100404c102170200100000003f50c2c40004a90042a154c172a402000000481,
0x5305c09004a90c40ffd43038440500000024c5180c20004000000bdd041702c070000000994080e110140000000910c021e4018440500fd50c5c79024000000aad02171e40900000004b50c5c51004a900828794202034011440121e050434790061100486c94602844010000002ef4605c1b00420004269504170400906c0100915305c1b004a90382f4542020340106c0121e0,
0x50c5c0d0041b0042ab50c1702c02000000146508347900611004079d42171000b2a42202135305c0d0042002c3031430d040011e401028b5300c79008000000e75420b080050000001f44180c790a000000033d4c17024012a40603e850c2c400061100429ed04170800900000009f4305c0b02000000052d430206c011e4010a435305c51004a90a89151060b020011440100d7,
0x4102c170044000401ed430b0340106c01123d3c05c2002c00000008543020340114401023c50c5c0d004000000909430b144012a401223d50c08090040d004a8f9420205c051e40131e650c0c17004000000919430d02c0104003028d5082c08014a9004281104021e40184401505a4105c1000c1b004024118021e4018440519675085ca90840000000bd4617080032a4230220,
0x508080b0040d004078904170240104001008b50c5c1b004a90108a81431706c012a42212135080809004a90046785040202c0114401004c4180a1101400000029d4102144012a40111ad4605c20024510042651060b080058440108dc4105c2000c000000279041702c01000000093418081b004790040285430b0340108005128350c5c7900c000000a99460d05c011e40122df,
0x50c5c1b004a905068b1421703402144011a2b5080c0b0080000000914c171e40800000047f4305c0800c1b00404f94c17144012a41203f050434790061101486d9461706c012a4132b675305c1b004a9004b0ad430202c0106c0102423c05c1000c1b004203ccc03020050000000035305c40004a904c117d1817024011000b01915183417014790050ca942021e4018440129ee,
0x50c5c08004a90042769040b080050000000625180879006110140ba1421703401144012a18508081b004a90044781420d02c011000300395303479006110054f15460d02c01100030b1f4180c79064000000325430d05c051e4011a505180879004a90042b51420d1e4018440131e85185c51004a90380d91460d00c010000002d35185c0b020000000d090617024010400900ea,
0x50408790061101526d943031e44c00000027241808170147900462a94c171e4020000004014100c790140000001a10417024011000b08925183404004000000c6904170400100000009d5082c0400611004279504170800914401088d5183410004790042c7546172a4090000003855305c10024a900810794c1706c012a40414335185c1b004a90186d89420b0340108005020d,
0x5305c10024a9024307d430b02401034011a415305c09004a90280fb1460d1e401844050ae850c08170147900509494c17144012a4030be55082c0d004510046785430d1e40184401124950c5c51004a90042769430b0200584401027e4180c7904c00000031d4617144012a41c0b705185c51004a90648cc5040b1000584401007e410080900479004213506021e4018440110b3,
0x4102c1b0042001401f50c0b020018440109335085c1b004a902847310c03844050000000fc4185c1b0044000423850c0b040010000001144180c200040000002e50c17080011440109435185c51004a902ca8d14c17144012a4131bf250434790061101546d9410d024020000001ab508080b0045100427914217144012a429122150c5c04004a900c08c94302144012a4011240,
0x4185c0b0180000003c50c171e40600000014a508340800c7900400e54c1706c012a4052c365185c030040d0040cb9430d080011e401028b5180c0d010000000bd54317100092a41c0abb5045ca90a4000000701461706c012a41c133b4185c1b0042000403814202144012a40120363c05c1002c510040049461706c012a40c1b395305c51004a908c4ff5430d05c051e4014a46,
0x4185c0b00c0000003b902021e4018440508274600c7908c000000604d803100050000000064100e11004000000139420d1e4018440531ea5185c20004000000d5506031e40a0000000c34605c0800c510040665410b144012a40109ac50c5c40024510040afd02031e44300000002f50c2c04006110042915460d0200100000031a508344000c7900400e4f01708001144010010,
0x50c3408004790040a2d4217144012a42222134302c1b0061100424bd040205c051e401004e5185c40024a90880dd9180205c0500000015a4185c1b0042000c03ad4c17144012a41c044741808790061101442bd41172a4230000001af50c081b004a900408f14c17144012a4060be85085c51004a90a8a8cd430d1e40184401429050c5c1b004a9028873104171e405000000097,
0x508080b004a9004078904170200314401088a4600c790680000005f9430b03401144012a3f4185c4000c51004237d4c1706c012a43113d34180c790100000002fd4317144012a4192aa14605c1b0042002c2655430b03401100051a845305c1b004a90548fd1430206c012a4010a3f50c340b0042000c2a394617144012a40e13655040c790980000006bd420b100012a4010207,
0x5042c20004a900447214c17080092a4090c1f5182c10004000000bdd4617024012a415233a530347900611004cf0d06031e4010000000bd4305c7901c00000054904170240108001088f5305c51004a902c70f1410302c010000001ba50c0c790f40000009c11817024010800301924185c030042000403814217024010340119e44602c1000611004062d420b03401040010207,
0x4605c400245100426514c031e43d0000003af50c0c7910c0000009c506170800b1440108e44600c790500000005f14317144012a41c12a34185c1000c0000003dd43171000b2a40202164182c400145100423754c171000b2a40104683c05c090044000c004d430b1000584401027e50c2c09004a900488f54617144012a40303605185c20004510042d79021704003000000041,
0x5305c51004a900830b9180205c011e40139575040ca900800000070d46170340114401134a5305c1b004a90644fd918031e41100000017a3c00c20004000000031431700c012a41b02955305c51004a90646fdd181706c0108001018f5185c79018000000d0146170340106c01234643008170147900423f906021e4018440540aa50c2c40014a90040a09461706c012a4130330,
0x3c00c100140000000354217024010340112194182c1700451004034d060b100018440100d950c5c51004a90706a8cd802844010000000054182c100140000002e9431706c012a40312324300a110140000003f10203100050000000235185c1b004a901428c9460b06c012a4012ad15305c2000ca9064106d18021e40184401215750c3479006110150941431706c012a4220213,
0x5085c51004a904c888104171000b14401008e5042c04004a90042719040b05c0106c01008050c2c0d004400046a154c1706c012a421244f5185c1b004a90540da1460d844050000002d65045ca90440000006bd460b080052a4011b1350c5c10024a90702aed18170400906c0101934105c0900420004022ccc02844010000000015305c51004a90a44ff9040b0200184401007b,
0x5182ca9006110040c51461700c012a41303304100817004790050144f0171000914401001d5305c03004a90382f45410d1e4018440129b24605c0b0100000006754202844010000001e650c5c0d0081b0046a7d06171e40a0000000f550c2c1b004a900408f1180b0800584401098e5305c40024a9048116542171000b0000002155185c51004a90504dd11817080090000001a7,
0x4602c10006110042631460d05c010000002ef3c05c4002c5100420554c17024012a4131bf25082c100161100428194c17144012a42a2c7d50c340800c0b0042a39420b03401080010a0b5082c20006110042805420d06c010000001e25045ca902c0000006bcf01700c0110003001343008790061101424114c17144012a40e0bd14105c100241b0042235061706c010800900ea,
0x3300e11014000000001420b024010340111e04105c090042000c2231021706c011000b0045508081701479004e7994c17024012a42313fd4600c790080000005c941021e4018440151b44182c20004510042361461702c0600000034050808170147900467a918021e4018440521685305c51004a903030f50c170200106c01093c5305c4002ca9088316d460b040012a4010b0e,
0x4080c790880000000bd4202034011440129df5083417014790050799060206c011e40108a24185c1b0044002c2391430d100030000002745042c09004a900426b14c170800b2a4020c234080a11014000000090f017010010240100165305c4000ca90102f80f0170200102401080e5080809004a900480d9460d05c011e4012b225305c0d0081b004304d4c17144012a4311bff,
0x50c2c10014a90040a0942172a41200000002f5305c1b004a900c0f95460d1e401844013adf5305c40004a904c2dbd410206c012a40121af5082c040061100407890617040031440108df410087900611014a139061700c011000908e24185c090044000c03ad41172a4020000001ae3c05c100041b00400414c17144012a4010c295305c51004a900851ad4317144012a4121298,
0x4102c170042001421fd42021e4018440501e646008790061101545b143032a40100000025c508340b0044000c20f5461703402144012b5450c5ca9064000000b3141031e4130000001bf46008090047900425514317034011000b02b050c2c04004a900429d54317100090000002ba5085c0b0200000008994c1706c012a423045350c3417004790040a3d040b05c0110001087c,
0x5185c40004a90a42b0904170240104003088c41808790061100462994c17040092a4020aa05180809004a9004ab454203034070000001f84182c100061100403654c17144012a40414335180879006110142b654602144012a40102da5085ca90240000008e14617010012a40503335185c0d004510042d2543170340106c01229c508347900611004e7a1430205c01000000246,
0x5183479006110144cad421706c012a41521ce4080c7904c0000000c9420b034011440121e050408790061101546d9180b0200500000016e50c0c7904c0000009a14203034040000001f750c2c08004a900409e14c17024012a40923eb5305c1b004a9044adc1061700c011000b08e4508340800c7900420f541031e4080000001af5082c0d0041000448214317034021440102b6,
0x430080b0045100403e90c031e42800000012a5185c10004000000d554317144012a41521ce5305c09004a90646fdd18170800314401099050834080040000000dd04170400b14401008e5085c0d0082002428b1421702c020000002235185ca9018000000339430b010011440102465305ca90a400000125d4603034020000002f44100c400140000001894c17144012a4220450,
0x4102c5100611004020143031e40d000000263518087900611014ebad4c17020012a42203dd3c05c1002c5100420554c17144012a4231c7a4100c79008000000199430b1000500000025950c34170147900549194c17144012a4052c3650c5c0b024000000aad4c030800100000039a41808170147900542c1420b024012a40119e150c3403008000000915040b06c01080050883,
0x5045ca90500000006bd0c031e4220000001275185ca90c4000000e5541171e4080000001aa4300c7908c0000004a1180b1000584401098e5185c51004a90642cc506021e4018440148b64080c790280000000c518171e40200000019b4305c1000c510040505431706c012a4190aa14605c100045100426954617144012a41c233b4600e11004000000555461706c012a41c1b3b,
0x50c5c2002c000000af14317144012a41b02955082c09004a900447814c17144012a40e1441430081b0047900403e943031e40700000026450c5c79018000000aa143021e40184405125350c341000c0000009d1430d1e401844014a575305c51004a90548fd14c1706c012a40904385305c1b004a908811414c17024012a42913fe5305c1000ca90102f81431702c060000002a8,
0x3c00c08004000000030f00305c0100000000a430081701479004640102031e40400000002e50c5ca901c00000098d460d024010000002d34080c790340000000bd0c0b0240184401092f4185c1b0042000c237d06031e4140000000c84605c0900410024064d430d020011e4010a8c4185c090044002403a918020240102c01015350c081b004a900449014617144012a40e1b64,
0x5080e110140000007a1420d0200302c0100394300c79064000000491420b0400100000003f5185c2002c000000d6506170100106c0100a34185c0300420004238543172a4010000002c45085c0d0085100448a9430302005000000259508340b0041000400f9460d05c011e40142d650c0c790100000009890417020011440100865045c790080000006fd420b0100106c0109e8,
0x5305c4002ca90042d8546031e4280000003085185c1b004a9008ad7d0c021e4018440111075305ca902400000121d430d100031e4010a8e4185c200245100403a94317144012a4292a215185c51004a900c2d810c170800114401013850c5c1b004a90a868cd18170240108003099050c5c4002ca904c0880f0170200114401080e5085c0d0081b00448a904020240102c01084d,
0x5305c20024a90a40f794c172a4060000004855185ca9088000000e494c030400500000039650c2c40014a90042a114c0d1e401844050bc7504347900611014a6d904021e40184401005441808790061101522a54617100012a4310a2c5305c51004a9024b1c5460d1e4018440533275185c51004a904c0cc14c031e4260000003ad40808790061101500ad410d844010000001b6,
0x5182c20016110042c60cc0205c050000000005180a11014000000b5918171000b1440101915085c40024510042235460b144012a4012ad15305c1b004a90306fb94317144012a40e221f50c5c1b004a90080879420b06c012a40129de5085c1b004a90a808cd42170800b2a42202135180c79088000000c190c031e4130000001225085c790180000000b504021e40184405205d,
0x4100c08004000000185431702401034021a9f5185ca9070000000e450603100010000000b95305c030040d0040f350c1706c010800101384182c40006110042369040b010018440100795305c4002ca900c30bd461706c012a4221b6b4182c170045100423514603080050000002f05183451004000000b4d420b08005844010205460087900611004a5590617080031440100eb,
0x5185c51004a90c488b146031e4190000003035185c1002ca904c2d714c17100092a4120c64504347900611004c6c904171000b1440108925180ca9010000000bd5460b2a401844010b155305c20004000001065460d06c020000002d45305c51004a906c8fe504021e4018440130504102c080061100421f14c1706c012a41c13fa50c2c51004a900408f14c17144012a40b2c3c,
0x5305c51004a900410a1420d144010000001e25305c09004a904c8fcd42170240103402121b50c2c17004a90040a25431706c01100090abd4185c1b004200242389430b020010000002584105c0b01400000025d0c1702c030000001474102c40004000000185430d0200102c01028b3c05c1b00440004004143171e4070000002a95183417014790048bad430305c0500000024c,
0x5085c51004a9054a7390617024010800100e050434790061101406d90c17100031440109374305c1b0042000c05054217020032a40202164105c090041002422350617040011440100e03c05c0300408004203946021e4018440112df50c5c79010000000b0d0c031e40a00000011e460080b0045100425510217024011000100405082c0d004200044821420d05c010000001e6,
0x4180c0b0040000002ecf017010010240108173c05c4000c51004004d46031e4100000002ff5183420004790042c75041702c020000000945305c20024a90081079181702401080090994430087900611014440d4617144012a4090b634102c0900611004020104170200306c0100895183479006110046b590c1702c0600000014a5185ca904c000000e314317010012a41b0295,
0x504081b004a9004a6a8f0170400106c0108115082c0d004400046831430b04005144010a875305c09004a900caf9543021e4012a401024450c5c2002ca905408d1461706c01100010b5e4105c040040900401394302144011e401024250c5c51004a90488a61420d02c0108001083a518341700479004cc8d020206c011e40108234105c1002c000000281431702401034010a9b,
0x5180c79028000000bf94217024012a402121e430087900611015040104021e40184405305e4300c790100000004694317144012a414222c418081701479004a2ad4c1706c012a41303f24305c2002c5100424e546021e4018440142e550c341700479004292d06171e4090000000f450c5c51004a9004476946031e41f0000003054185c090044000c237d02171e404000000048,
0x5185c0b00c000000cfd18170800114401018f50c3451008000000915020b040018440100395082c0d0044001468294202144012a40101dd50808790061101427b50c1700c010800101385185c51004a90288cbd421706c012a40a21cc3c05c2002c5100400490c170400300000014f5185c4002c510040d6d4c0d1e401844013bc45305c790180000010150c0b08001000000114,
0x3c05c100241b00420514217010012a4220a135185ca90100000003090c0b1000184401013250c081700479004c92d0c0b05c0114401012e4105c080040000002150617100010000000f65180851004a90042b55431703402144010ab250c08790061100469554317144012a4022a1e50834080047900400f9461706c0108003035d5305c51004a901070c90c170400b000000151,
0x5185c03004a90642cc546031e4010000002f85185c0d00451004ad2d420b06c01100050a024185c030041000c237d461710003144010b735305c2000ca90842dc54617040090000003574305c790280000005350c0b040050000001155183479006110146ca902021e4018440118245305c51004a90504f490603040010000000b950c2c08004a900429e54317144012a4221a13,
0x50408790061100486c90c1706c010800901405303451004000000ef5061702c070000000f23c05c100245100400754317024012a40e221f5045c51004a9004a769421706c012a42a12335085c51004a90a48885461706c012a40c2b395305c09004a90648fe14c1706c012a43123ff4105c7902400000026d061702c0a0000000f550c5c0d004510046a75040384405000000051,
0x5182c20004000000bdd040202c0106c01084d518080d0041b004ab554c17080012a4050c565085c51004a90084879420d1e4018440519e65082c40014a900408354317144012a40e2a1f5305c0800ca90080dd546021e4018440542ec4305c79010000000521431706c012a41912a15305c09004a90548fd14617040030000003565082c0d00451004a77d4c17144012a407046e,
0x5185c1b004a9038ad91060202c011440100a14185c0b0040000003b1430b024012a401023c5085c51004a900427694317144012a40a29cc4105c7900c0000002550c1706c011000b09394185c1000c1b00403ad410b06c012a40121af5085c51004a9038687d4c17144012a4152c435040c790440000006bd060b06c011000108d84182c1700440004036506021e4018440150b7,
0x5305c1b004a90640fd50617024010400100e04105c040045100401394617144012a4040b614600c0b0080000005c118020240102c0109544185c4000451004238543021e401844051a524185c0900440024238943020340106c01023c430081b0047900423ed460d1e401844054b2550c5c0d004400242abd4c1703401144010c0f5182c10014000000bc106031e4050000000c0,
0x5182c40006110040c59180b0400584401098e4185c2000c0000003dd430202c011440102425305c0d00851004b061460b06c012a4010ad55305c51004a906c6f5d460b100012a4011b0f5185c79028000000d11021706c0108003084450c5c09004a9008a879430d1e4018440522524100c170040000001394317144012a4191aa14602c1b006110042621180284401000000155,
0x50c0ca901c00000097cf0030800500000000d50c5c1000ca90640ae50617024011000b08e43c05c0400451004205d4317024012a412229850c5c090044002c08c14617144012a4031233508340800c0b00420f506031e4080000000c25305c51004a902871cd04171000314401088c5080c790a00000000bd42170340206c011a2b5305c1b004a902c30e9410d100010000001d1,
0x5185c0d004200040d1d4103040050000001b94305c030044002c24e5060b100058440100db3600a110140000000114c1701001024010bd440808790061101520a54c17100031440104574105c790280000002714217144012a41302204185c090042002c038cf0170200314401081c4185c100040000003d94317100031440102c050408790061100406c54c17144012a429247c,
0x4300817014790054411181702c080000001a14182c1700440014036d42170340106c012a185305c08004a901c2d8942031e42200000002f430087900611004642146171e40100000033d460087900611004c57d180b010018440101895045ca90540000006a9431706c012a41c2aa35085c1b0044002c08c143021e401844054a4d5303479006110144f2104031e44c000000078,
0x5185c1b004a90888db14202844050000001e85305c1b004a90a4aff8f0171000300000001f5305c51004a904831dd18021e40184405016450c3409008000000915020b1000184401083a50c2c400061100409e94317144012a40119da5305c51004a90a82d71420d100030000000385185c51004a908c08814c1706c012a40c23ee4185c2000c51004237d420b08005844010a06,
0x4605c0b00800000066d4317080092a41c0abb4185c790200000003cd430b144012a4010a3f5182c10014a90042c454c17080092a40e03d65085c090040d004085d421706c012a41509ce4102c040061100421e904031e4430000000774182c1b00611004034d4617144012a4150b685080ca90100000007dd4202024012a40101dd50c5ca90a40000009a54317024012a41509ce,
0x5305ca90c4000001265460d05c051e4012b274105c40024510040244f0170400b06c01001250c34080040b0042a30d803020050000000064105c1b0044000c0241410b100010000001bc50c5c1b004a90102a814c17144012a40e1bd150c2c17004a90042a294217144012a4141a2c4182c200145100423754317034021000101d85082ca90061100420f142031e41900000002f,
0x50434790061101426d90c171000114401013850c5ca908c00000098d420b040012a401120850c5c09004a9064aa8542170340214401021a5085ca90700000000bd0c021e40184401490e5185c0d008000000d3104031e43d0000000765082c0d0041b004678542021e4018440111e84080c790980000000d1430b080052a40102825185c51004a9018ad89040205c051e4014053,
0x3c05c1b0042000c004d430d10001000000273508341700479004c7a1040b024018440108815305c1b004a90442fbd431702401100010a1d3c05c1b0044000c203d431706c012a414022c5305c09004a90484fc1430b040052a4011a8850c34170147900409194217010012a40109da50834790061100467a1460b080012a4010b0e5080c7904c0000007ed0617020031440108e9,
0x5085c1b0042000408714c1706c012a41504434105c0800c1b004222943170240103401129c410087900611004e165060b00c018440100d350c2c0d0041b004a8fcf0171000314401080f5185c1002c1b0042d694c031e4280000003ae5085c1b004400042875460205c051e40152d94182c20006110040365460d1e4018440122d650c0817014000000931421703401144011229,
0x5080c7902800000012143032a40200000025d50c081701479004a941060b040058440100db5085c0b0180000000b5410b100058440109cc5045c790180000006f902171000b0000000423c05c10024000000081460b040012a4011b0f3c05c03004200040041431706c012a4222a1350c0879004a9004291543031e41a00000026b518341000c790040c7904170800b14401008e,
0x50c0809004a90044900f0170800b1440108155085c0b00c0000000cd4617144012a40b12345305c1b004a9008b0b9460b08001844010b175085c51004a902887310c1706c011000b01424100c790500000001b94c031e4220000003ab5305c51004a904c0fc946021e401844014ae65305c40004a90c42dd10c021e4018440548ff50c5c51004a9050a8b143020240103401223d,
0x4302c400061100424cd4317034021440112b350c5c08004a90480a61460206c012a4011ad04605c2000451004269543021e4018440122565305c51004a901090d1460d1e40184401532d5300c7907c000000ea94603100010000002f74185c090041002c038d4c1706c012a40514353c05c1000c00000007d43172a4140000002ca50808790061101447990c1708003144010141,
0x50c5c1b004a90282731041706c01100090091418081700479005029918171e40600000019f4602c100040000005b542172a40400000002f50c342000c0000009d14c032a4040000003b45305ca907000000124d4203034020000001f64300c400040000004514303040010000002585305c51004a9084b13142172a40700000002f50c0c7904400000099d430b04001844010a7b,
0x50c5ca902c00000098d4217144012a42a12334300c790980000004a54617144012a40c2b395082c4001451004280946171000114401036e4185c100241b004238942031e4040000000475305c51004a90506f4943170340114401229c4082c100061100420e9431702c0a0000002ac50c347900611004a9314317144012a4091a125305c1b004a908871494c1706c012a4150c44,
0x5042c51004a9004a6a94317144012a40a11cc5085c1000c0000000bd430b0340114401123d50808790061101507a94617024012a42302204305c100045100404e10c1706c0108009094450c5c51004a90644a8542031e4010000001f95085c2002c5100428c518038440500000015a4182c08006110040365430d05c011e401424c4185c080040900403994c17144012a4062376,
0x50c087900611004e929460b100052a401131250c5c51004a905407394c1706c012a401142a4182c170044000423694217144012a40e221f5045c7900c0000006bd410b144012a40121af3c05c1b0042002400750c170200302401013e5183417014000000b594202144012a40119e15305ca904c00000123902021e4018440120253c00c1701400000002d420b0800100000003f,
0x50c5ca9008000000b1506021e4018440528ac50c5c40004510042875410b06c012a40119ae5305c1b0044000430994c170340114401140a4300c0b004000000459420b100018440102005300c79040000000e914c031e4190000003a84180c79098000000339430b024012a4010a3f5305c0800ca90102f81460d1e4018440552ef5185c1b004a9048ad994c0b2a401844010bb8,
0x430081701479004a405430d1e401844052a943c05c1b0042002c00494202024010340101dd3c05c400245100420514c17144012a41903f550c0c7902000000098d42170400914401088d50c5ca901400000098d18171000b0000001a84105c04004510042145430202c012a401024450436110140000006c94302144012a4011a4150834790061101527b543031e402000000261,
0x50408790061100426c9410d144010000001b04182c4000451004035d0c17024011000309375305c1b004a902c50ed460b06c012a40112db50834080040b00400f946031e4260000002fb5082c51004a900407754c172a40a0000004885042ca900611004073d4c031e40a0000003a24105c4002400000027d420b040050000001f45085c040040d004284142171e40a00000002f,
0x5185c51004a902c68d10c171000100000014e4105c4000c0000002794c0d100031e4010bc0504080b004a900426ad46031e4230000003074185c090041000c237d181706c0110001018f5040c791300000006bd43171000b2a42202134602c20006110042631040205c0100000004e5185c20024000000d5d4317144012a42a223350c5c4000c000000ae14c1702c03000000402,
0x410081700479004a1414317020030000002995185c51004a9048ad99410d1e4018440111d65305ca901000000120d4c170400900000041d4100c080140000001894c1706c012a4060be84185c1002c51004038d0603100050000000ba4300c10004000000451040b0200584401087f50c087900611015491904031e41300000006d4305c030041000c24dd4217144012a4130a20,
0x5085c090040d0042861060b100058440108dc504342000479004274d040b100050000000625085c790100000000bd4c17144012a42a1454460081700479004c5594c031e40100000039c508080d0045100440d9060b06c010800508dd5300c20014000000e594c0d1e401844051bc93c05c030044002c20554217144012a414122c5082c0d0041001468290c1702c0a00000014d,
0x3c05c1b004400242051020b06c0184401003b4105c0b01800000026102031e43d00000002f5080809004a9004277d041706c0108001008b4182c5100611004034d41021e4018440139b25085c51004a9088684d430b06c018440102734105c2002c000000281420d05c050000001e84600879006110142595421706c012a42222133300c20004000000009430b02005000000259,
0x4305c0b00400000051518170400106c0109a550c5c79020000000aa90c170400306c01014150c0809004a900469054317024012a40111da50c2c1b004a90046905460302c010000002f15305c1002ca90a41091460b040052a40113125305c40004a900c31754c1706c012a40c2c3f3c05c1002c1b00420554c1706c012a41c24495183417004790044c8504031e40d000000068,
0x418081701479004228d460d05c051e40133285305c1b004a900470ad43171e4020000002a54100c7901c0000001a546031e41400000030250808790061100467a102021e4018440150264305c2000c00000053d420b040018440102005305c0d0044002c102d0c031e40500000011b50c5c09004a902807314c1706c012a4032be55303479006110152f2d041702c0900000009b,
0x4605c030044000c0649430d05c051e4010a46530341b008000000ee5431704001144010a1d4105c1002400000027d46172a41100000038a50c5c08004a9038287d4617100010000003555082c04004a900407fd04031e4040000000675082c10004a9004682d04021e40184405105c4085c790080000000c9410d1e4018440511b64305c4000451004250d420d05c051e40129ea,
0x5040c790f40000006bd4617024012a41c233b508341700479004e7a14c1706c012a40404315185c09004a9030ace504170200106c0100864302c20014000000455060b00c018440108d450c2c200061100409e9420d1e4018440121e85085c0d0045100467914c171e40a00000040850808170147900547b54c0b100012a4011bb75085c51004a902448490c1702401100090944,
0x3c05c080041b0042039430b0400584401027e4305c090042002c050902171e40a00000002d5082c0d0045100427790c170400100000014e5185c0b01c000000d0541021e4018440539b7518341000c790042c7d4c17144012a40a23ec50c5c51004a90480a610c17024011000b093950c2c20004a90046a05430205c011e401124950c5c090040d0046a75060b024011000108d8,
0x504347900611015075d4c17144012a402042d5180879006110042b79430205c051e40132515305c09004a90640fd54c170340200000041150c080d00451004890146021e4018440152e750c5c1b004a905487390c0205c051e40100fd5305c09004a90242fa90603040050000000ba5305c08004a90a40f7942021e4018440149f15185c1b004a90646cc50c0b10005844010134,
0x5185c2000c000000d59461706c012a40c0b395185c51004a90a42cf1460d0200300000031b5183410004000000c690c17080031440109375305c1b004a90180fa1420b024012a40101dd5305c51004a901450d54c17100092a4090c1f5085c51004a9028a73146031e4050000002fb50c2c08014a900429f14c1706c012a4122c425185c0b004000000cf4f0170800914401001d,
0x4305c7902000000052d421706c012a40e021f4605c1000c510040649410d024010000001b05305c40024a90641198f01700c0108003080f518081b004a90048b71410b100012a40111c85305c1b004a90889141060b020018440108da50c087900611004a92d4c1706c012a43103ff3c05c090044002c004946021e4018440522d750c341701479004e94918170400b06c010995,
0x4605c1b0044002c0645060b100010000000b95182c20014000000bc10c0b06c0184401012e50c5c51004a90248b09410b06c012a40101a95040c790a00000006bd430d02c0110003028d4105c1b004400242235430d1e40184401324c5040851004a900406a542170100106c0101e64600c790a000000060d06171000b1440108e45185c0d0084000c0d394c17144012a4150c44,
0x4102c0800400000018504170240110001008b5305c51004a90c4b15504170400314401088c4180c080040000002e5461706c012a42a2b6d5305c1b004a901c70dd4317144012a40e0a1f3c00c400040000000314c17144012a42304534105c7901c0000002654217080091440100914085c080040900401014217144012a42a1a3350c5c0d00451004aa6d061702c050000000f0,
0x5182c40014a90046c4d460b080012a4011b0f4600817014790046571180206c011e40101534185c1002c0000003e5410d010010000001d15185c51004a9070aced02171000900000002f4305c0800c5100424fd181700c0110009019350c2c0d00451004690518028440500000015a50c340800c790040a3542021e4018440549e9430087900611005443d060b040058440108dc,
0x4185c100041b004038118031e41900000017d50c2c09004a90044901461706c012a402135f4302c030061100404b94c1706c012a4211c4e508347900611015479904031e4260000000744105c1b0042002c02390402144011e401004c4302c200061100404c9041706c011000b08925305c0d0045100410394c1706c012a40a03ec4600c7908800000060143170800b2a4220213,
0x5080c400040000000fd4102024012a40101a95305c51004a90642fdd18021e40184401115850c5c1b004a902847310c0b040058440101345085c51004a900808794c17020012a40a03da5305c20024a9048116506021e4018440530ab5080c200040000000fcf017024010800100104182c0900611004034d4c0d1e4018440123c15082c400061100428054617144012a401237b,
0x5305c51004a902c50ed0617080010000000f65040c790640000006bd18031e41300000017b5045ca90640000006bd460b144012a40112db5042ca9006110042741420b06c012a40111e05185c51004a90042de4f01706c010800b08155185c51004a90446a8942172a42900000003050c5c40024a90480a61410d06c020000001ab5040c200140000006e5430b0200184401027a,
0x50c08090040d00408f14c170400b0000004223c05c090042000c004cd80205c050000000045080c790980000000bd040b0400184401007b50808170147900487ad46172a4010000003804305c1b0044000c24dd4317144012a42a2a3350c2c0d004100040a014317144012a413022050c2c400045100409d9430206c012a4012a3e3300c170040000000054603844010000002ef,
0x5085c0900420004087106170400b1440108e45305c1b0042000c3095421706c012a414022c50434790061100466c94c1706c012a41b13f950808170147900447a54c17024012a40313e64605c1b0044000426950617020010000000e55185c51004a90888db104021e4018440118514082c400161100420f946171e40500000037f5045c4000c0000006bd460b080052a4010b11,
0x3c05c030041000c203d420b0340106c0129df5080851004790042790f0171000100000001e4600c790280000005dd420302c010000000295040c790400000006bd43170800114401021c4605c0b01800000067d41172a4130000001af50c5c4000ca90102a81430b10005844010a7f5185c10004a9004276943170340206c010ab24302c080061100404c94217144012a4131220,
0x5085c51004a9054476118021e4018440511665080ca90080000007d9430b02005034010a7c5042c400140000006e54c171000114401045c5183611004000000bbd4c17144012a40c2c3f5185c0d0084000c2d41181702c0300000019c50c5c51004a900868794c17024012a4130bf14182c170042001423714c17144012a42a1c545082c20004a900448214202034011440119e1,
0x518347900611004cc8906171e4030000000ee3c05c100241b0040075060305c010000000a34600c790100000005cd4317144012a402121e5305c51004a90c44f4d4317144012a4120a985082c08014a9004080d4c17144012a41c24495082c10014a900448394202024012a40111e05185c51004a9088adb141021e4018440141b24605c1b0042000c0649460d1e401844010320,
0x410087900611014614d410206c012a40111ad5303479006110154f30f017080090000000205305c2000c51004115d181700c0108001018f5082c090040d0040775410d1e4018440149b25085c04004a90080845060b080058440100db4182c51006110042351460d080031e401031e5180c7904c000000c050c1700c0108003093750c2c1b0061100429d1041706c0108001088f,
0x50c2c090040d00408f14c031000100000039a5080c100040000000fd0617020011440108de50c5c51004a9088084d1817100031440109904185c0400451004028d41031e4070000001be5085ca90440000000bd0c170400306c0109375045ca90100000006bd43170340106c011a9d418080b0041b004028542171000100000022e410087900611004815d4317100012a41509d8,
0x5040c790040000006f54c17144012a404043150c0a11004000000919180b0800100000016d5302c1b004a90044ed94217144012a4091a124605c1000c000000699421706c012a40a09cc460087900611015057104170100106c01004e5045ca90040000006f5421702c0a00000002f4600c790040000005c5420b010012a40109af4605c2002c510042655060205c051e40110a9,
0x5185c51004a90282cbd0c021e4018440529115045c1000c0000006bd4c1706c012a4111bef3c05c2000c00000007d420d040031e401083d5183410004790040c714617080092a41903725085c0b01c00000089506021e4018440108b2508347900611004a7a10417024011000b008e5183417004790052b9902030800100000002250c2c200061100429ed420b0340110005020d,
0x5185c0d008100040d3542021e4018440151f24300c40014000000455420b034011440110364605c79024000000689430203401144012a3f5042c200040000006f142031e40800000002f50c2c100161100429fd040b06c0110005007d50c0c10014000000965180b1000184401018b4182c0801611004036d06031e44c0000000d24082c1b0061100420f1180b0400500000016e,
0x5305c4002ca90282aed4217100092a40202115085c2000c0000000bd061706c011000100e04100879006110152181460d1e4018440502ef5185c51004a902c88d1410d1e4018440549b55080c790140000000bd1817040091440109945305c51004a9048b109461703402100090b513c05c090044002c20554c1706c012a4131bf24305c1002c510040509020304005000000023,
0x518340400c000000c6d4617144012a41b1b354302c510061100404b90402024011e401004c5085ca90080000008d94c17144012a42224505085c0b0040000008894302024012a401223d50c34170047900489314c17144012a4051c6d4102c400061100421f14c0302c0100000039750c340b004200040a2cf0170200300000001a5042c40006110040735420202c011440101e3,
0x50c347900611004e931461706c012a40e13655185c0800ca90242cdd430d00c010000002445305c1b004a908c4ff5061700c010200108de5045c790280000006bd18171e40a0000001a34605c1000c51004264146170400906c010b5850c5c0b020000000aa94c17144012a4151445518080b004a90042b510617100091440100ea5300c7908c000000eb106021e4018440138a4,
0x5085c51004a9038087d42170400100000022e5300c79050000000e9d430d040011e4010a8c4105c1000451004022d420206c012a40120364082c4000400000008943172a4090000002c84182c040061100423594c1700c012a41403d25305c1000ca9084107118171e40400000019d5045c7901c0000006b9430d05c051e401424650c0879006110140919460b1000584401030c,
0x4605c03004400242651430b034011440122405305c40004a902c08854c172a41100000048c4605c1b0044002c2654f0038440100000000a50c5c09004a900848790617010010240108a75305c40004000001065460b100012a401030d460081b004790042551430d1e401844050a4641808170147900502b9420b100058440102054180c790f40000003414c1706c012a421144d,
0x50c34080040000009cd431703402080090ab45085c51004a9008287941171e4010000001db410081701400000014506170200306c0108e95180c40014000000bc14c17144012a40a03ec5045ca90280000006fd18170240110003019250c0c0d01000000097946170400b14401035b5082c40014a9004682543172a40600000026f4605c0300410004063d42170340206c01021a,
0x4300c20004000000451420b06c018440100374105c090044000c22314617144012a4012b7b408087900611014c0a906170800b1440100e34180c7910c0000003454217144012a40121da5185ca90a8000000e514c172a40e00000048b43008790061100404154317144012a4291a2150c5c20004000000add060b024018440108d450c5c51004a90648a850c0b00c0184401092f,
0x5182c51004a90046b414c17100012a40109da4185c4000c5100403ad420b08005144010a025085c0d0041b00448a50c0b100050000001154300c100140000004550402844050000000515305c20024000001075181700c011000b09954100c790680000001c1410d144020000001ab5185c0d0041b0046d1504170240110001088f5305c0b01c00000101906021e4018440538b8,
0x5185c1b004a90882da542171e4080000002265042c20004a9004271d4c1706c012a4191bf750c340b0044000c2a394c17144012a4290bfe5305c51004a90500f494c1702c0100000040050c2c400045100429dd4c17144012a409146f5305c0d00840024105142171e4050000002245185c4000ca90182d894c1706c012a40c0c3d3c05c09004100240075181700c010800b0191,
0x41808790061100402c50617040091440100ea5042c20014a9004272d4c17144012a41b13f95185c51004a900cad814c170800300000041a5305c2000ca902c10e94c1700c012a40a0bd05305c1b004a9070111d0c170200100000013b3300c2001400000000cf0170240108003080f508340800c0000000e1420b080052a4010a0a5300c79014000000e7d4c031e40d0000003a3,
0x5085c090040d008086918021e4018440149624102c080161100401f9460d05c051e40113255082c200061100408010403040010000000615085c0900420004287546171000b0000003595182c20014a90044c48f0170400306c0100135180c0b008000000bc94317080092a40202115185c20024a90080dc502170400b1440108434605c100241b004265104031e41100000006c,
0x3c05c4002c510040049420b040058440102055082c08014510042809420b034010800102074082c080061100420e9420b080012a4011a0b5082c1b004a900480d943030800100000025850c2c10004000000961430d0200302c01028d4185c790100000003bd0c171000b1440109394082c1000400000008946172a41b0000003905082c0d00440004282d430d02c0104001028b,
0x4102c1b00440004221104031e4080000000685182c10004a90040c354c17144012a41c2c4a4302c40004000000451181706c010800309904605c0900440024064d4217144012a4151a345180879006110040b75041702c0400000009650c5c09004a905487394c17040010000004194082c510061100420f102171e4060000000495083611004000000799461706c012a4232220,
0x4305c20004000000539460d080031e4010b1f4082c200161100400f546172a41200000038b50c2c1b004a9004a8f9430b0800584401027e5085c09004a9038087d040b06c010800100824302c090061100404b946172a41500000038e50c5c0d0081b0044acd420d05c011e40119f05305c0d0081b0041049460d06c010000002d35082c10014a900468254c17024012a4230bfd,
0x50c5c1b004a90540739460205c051e4013ad7518340b004400042c75430b080052a4011a885183479006110042c91420b020018440102004105c4000451004223d410206c012a40119ae4180c200140000002e94c17020012a40a0bdb5185c51004a901caaf9410d1e4018440151b34105c090044002422354c17100032a4210b7150c5c1b004a904c088106031e41f0000000cb,
0x5185c51004a90284cbd4c17144012a4111bef5183420004000000c694c17144012a401242c5185c1b004a902c08d1060202c0106c0108a25085c51004a90282731040b0240105c0100805305c4000ca90c4116118170800914401019350c2ca9006110040a2541021e4018440519b64102c100061100421f10617010011440108a7430087900611014c405461706c012a4152b68,
0x5183417004790054c914603034070000002f650c341700400000091902021e4018440108243c05c09004200242051430d144010000002445305c40004a901431594c17144012a4040c325182c40004000000bdd430d8440500000024c4105c0b02800000027104170100106c010851418081700400000028d18021e40184405495b5082c0d0044001428250617100090000000f8,
0x4100879006110154139461702c0200000033e4182c0801611004237102031e44c000000036518340800c790042c7d4c17024012a41313f25305c51004a908451350617100030000000f750c5c1002ca904c0881430b040012a4010a855083479006110140799430205c011e401224a50c08790061100429314317020032a40202165305c79014000001011181708003144010192,
0x50c5c0d004510042ab5060205c051e40148af5305c09004a90644fd90603020050000000ba5305c51004a90c431f94317144012a414122c5305c04004a90380f590417020030000000884600c400040000005b50c170400b1440109395185c1002c000000d65180b1000184401098c518081b004a90040b694317024012a41c0aa250c5c4002ca900c28c9040b05c0110005007e,
0x3c00c40014000000035060b100050000000ba4180c7903400000031142021e4018440529e650c340b004200042a314603034010000002f35182c09004a90046b414c17144012a40524355185c1b004a90a48cf14c0d100011e40103bb5305c10024a90100af9420d010030000000384180c790400000003150c170400106c01013850c0817014790044935431706c012a4090a12,
0x4102c1b0061100402010c171e40900000014c5305c51004a90547119420202c012a40109e55085c51004a9038287d06021e4018440140a74085c200040000000fd46172a4030000003824605c1b0042002426510c0b1440184401092f4185c2002c0000003e518170400114401018f5303611004000000e6d02021e4018440138245040c400040000006f10c1702c05000000149,
0x5305c51004a901c90dd06031e4070000000c14185c1b0044000c237d4c0d080031e40103be5185ca9030000000e21020b010018440108385180851004a9004ab45420206c012a40129de4605c0900420004063d0c171e4030000001475305c09004a906c4fe5460d1e401844053aeb4300c1700400000044d0617100091440108e25185ca9084000000345430205c011e401524c,
0x43008170147900443fd0c0b080058440101345185c08004000000cd1180302c0100000016f430080b0041b00403e94c17144012a40e04404600c79098000000609061702c090000000f450c0851004a900408f141031e4230000001aa5185c1b004a9064acc504170400114401088f5042c1b004a900446b504171e40800000009a4605c4000451004063d46021e4018440532ea,
0x4185c030044002c038d43021e401844050a545082c1b004200142809420b10005844010a065182c40004a90042c39020b0240184401083c4185c080041b00403994603040050000002f05300e11004000000e6d1817024011000309904185c100240000003e14c1703402144011c1650c347900611014491942170400b1440102305080c400140000007d1180205c011e4014958,
0x4300879006110042419040205c011e401104f4102c200061100401ed4217144012a40129da5185c79024000000d0d421706c012a4021a1e5040ca9010000000710f017020011440100195305c0800ca90142f8504020240102c01004c5085c0d00851004278d4603844050000002d65300e11014000000ed504171e4020000000945305c0d0041b004502942172a403000000237,
0x50c34040040000009cd4c0d1e4018440503c65305c40024a9064319d461706c012a4030b604302c080161100404d10c031e44c00000012d50c080d0041b0048901420b1440184401003750c5c09004a90106a80f0171000b0000000214102c100161100401f943021e401844053a4f5085c0d0041b0046790f0170800100000001e5040c790680000007054c0d040011e40103bb,
0x4305c1b00440004250d4c17024012a41203f05305ca9088000001255460b144012a40122dc5305c1b004a903050f9420b0340106c0109de4605c030041000c26410c0205c051e401410250c5c1b004a90180af906031e4220000000cc518347900611014aca1460305c010000002ef50c5ca90c400000098d430d100031e401028d4600c100040000005b4f0028440100000000a,
0x4605c0b01c000000681460b05c012a4010b155042c20014a900407290417024010400b008e4600c100140000005b9420b080052a401120e5085c40004a90542761461706c012a422136a5082c51004a900467854317144012a40e1a1f5185c7900c000000cfd181702c0a0000001a34305c1b0044000404e14617144012a4021b5f50c5c090040d0084a7941031e4140000001c0,
0x410080b0041b0040131420d1e4018440511e64605c400040000006914617144012a429233c4300c7910c0000004b10c1710009144010140430087900611004e430f0171000114401001050c2c40004a90044a19410d080030000001d4410087900611004a1610c0b010018440109313600c2000400000001d4c1706c012a41c0c4850c340900400000091102171e403000000047,
0x4605c0b0040000006690417020010240100864182c080040000002e518021e4018440151634600c790200000005d94c1706c012a41923f85082c0d00440004482106171e4070000000f25183417014790046c9943031e42800000026f4605c1000c1b0040649060305c050000000a74080c790a00000000d54617034010000002d2530347900611014cf2941172a40e0000001af,
0x50c2c200045100409d918021e40184401195e50834790061100427c94c1706c012a40e14414185c090044000403810c17100031440101414300c790f40000004ad42172a41b00000002f4605c2000c000000699420b040012a4010207508087900611004079d431706c012a4022a1e4600c790140000005d14c17144012a40a0c72460080b00451004054d4c1706c012a4010428,
0x50c2c51004a9004a8f9430b034010400512835305c09004a9088aff1460d080011e401031c5080c100140000007d106171e4010000000ec5182c08016110040c314c03100050000003964300c790200000004754c17100092a41404654105c1000c1b004223143172a4220000002cf5085c51004a90548739460d1e4018440112e64605c40004510042695061706c011000908e2,
0x50c0a1101400000093141031e4020000001af50c081b0047900409094c17100012a42104605085ca90540000008e902030800500000002350c0c7907c0000009b1420d02c0108001003e50c340b0041000c2a3946031e44c00000030b408081b004790040089430203401144010a3e4185c1b0042002c038d420d02c0110001083a5085c0d00451004085d420d05c011e40121e8,
0x5085ca90300000000bd42171000b144010a314605c090042002c0645430d06c0200000024550408790061101486d946031e44300000030a430087900611014e448f0170200306c01001b5085c0d00851004886d43032a40400000025e50c0809004a900408f10c0b100051440101363c05c1002c0000000854c1706c012a4021c2e50c0c790880000009b5460d05c051e4014b2b,
0x5042c200140000006e50602144011e40100a15085c0b0140000008914c1706c012a40503ce5305c4000ca90182fa542030200100000003f50c0c790640000009a9430d05c051e401224f4305c1b0044000c0505431706c012a41509ce4602c4001611004063542021e4018440131ef5305c1b004a90484fc14c17100032a4310be24605c10004000000691420205c011e40149e8,
0x5180c790f4000000c25420d02c0108003003950c08170147900469394c17144012a4032be54085c4000c000000105460d020011e401031c5042c400161100407394c17144012a4012c2b5305ca9084000001251460206c012a4010ad550c2c200161100429fd420d040011e401083a5185c1b004a90288cbd4617100092a41c0b755082c400040000000fd41172a4050000001af,
0x4105c2000451004022d4c1706c012a4220c514305c10024510040501420d080031e401083d4602c1b00611004061d420b0340184401083c5185c51004a908c88814c0302c020000003984605c09004400242651430d1e401844011a4c5185c51004a9064acc542172a40600000002f50c2c080161100429fd060205c011e40130a54102c400161100421fd43021e40184401124c,
0x530341b004000000ef54c172a41b0000004925305c51004a90184fa54317034011440112ae4102c170042001401f8f0170200100000001850c3420004790042a31431706c01100010a1d4605c090044002c265543031e41000000026650c5ca904c00000099d42170800100000022e4605c790200000006854203034010000001f55305c4002c000001089430d05c011e401324c,
0x5305c51004a904c8fcd43021e40184401424c5305c03004a90140f3942021e4018440531f3508080d0041b00467854c1706c012a42323fd4102c1b00611004220502031e41f00000002f5305ca90a80000012614617144012a41c133b5045c51004a90048769180b0800500000016e4102c40004510040209421706c012a429222150c2ca9006110042a29040202c0114401084d,
0x5045c7901400000070143172a41c0000002ce50c5c0b00c000000a98f0038440500000000b50c0c790280000009954c1706c012a4152c434605c790140000006794c17144012a4140b775305ca90540000012414103844010000001b6508347900611014e7acf017080011440108115082c0800611004280502021e40184401402450c5ca9028000000b25460b100052a4010310,
0x4300c20014000000455410d100011e40101d55042c51004a900446b54c17144012a4072c375305c09004a90382f45180b0800184401018b41808790061101462b90c031e41f0000001264602c0300611004061d430b0340114401023c50c0851004a900428fd4c172a41200000048d4080c7901c0000000c1421706c012a40109da50c5c09004a9038687d4c1706c012a4020c2e,
0x4105c4002c00000028146171000b2a4150b775085c51004a90a808cd460b06c012a40102da5305c0d00851004905d4c0d080010000003ba50c34790061101469194317040090000002ba5083479006110142798cc03100010000000024305c1b0044002405014102144012a40119ae50c0c0d008000000975420b100012a4010a0c5085c0800400000085143172a4040000002c7,
0x5302c40004000000e6904170240108009088d430080b0041b00423ed040b0800184401087c5185c51004a90100d8542171e4090000002275305c51004a90284fb506170200106c0108de4102c100045100402094c17020012a40503d95305c4002c51004316904028440100000004e4080c790040000000b1431710003144010ac150c5c51004a902887310c1710009000000150,
0x50c5c1000c000000ae1040b0400584401087f4100c20004000000185420b1440184401083850434790061100406c50602024011e40100a14100c7908c0000001cd4617020012a41b033550834100047900400f94c030340700000039950c2c09004a9004a8f94c17100032a41c04635305c0b0140000010110c17080091440109444185c090044002c038cf01701001144010016,
0x518087900611004eb914c1706c012a4192bf74300c08014000000455420d02c010400300395085c7900c0000000cd180b0400584401018d50c08790061101509391817024010400b01915080c170040000007994317080092a40e0a1f50c080d0041b004a8fd04030400500000006250c2c20004000000961180b0200184401018b5305c0b0080000010050c171000300000014f,
0x5085c0d00400000078d420b144012a40120365085c0d0041b00428a10c031e4100000001204082c400061100400e54c17144012a40c143e50c2c10014000000965460b080012a401030d4305c1002c1b00405094202034011440101dd5303440004790042efd4c17144012a42a04545305ca900c000001209430d1e401844054a92430081701479005240d420b0340106c011036,
0x4105c0b02000000026943171e40a0000002ac5085c1b004a90540739460d05c011e40103205182c10014a90040c41420b03401040050a095305c03004a90240f3d0c1702c0900000014c518344000c000000c6d41021e4018440129b34300c7903400000047d4c171e4010000004005085c1002c5100428c5461706c012a4042b615085c1002c0000008554c17020030000003df,
0x5185c51004a90540da102171e40700000004a4100879006110140139420d844050000001e85180ca9004000000bcd0c170800b0000001515185c40024000000d5d46172a41900000038f5082c20014a9004682543170800b2a4030a325085c1b004a9088484d430b100012a4011a814305c400245100425114c17144012a41c0c485082ca90061100400ed0c021e40184401410d,
0x5305c1b004a900430a5420b040012a4010a0c5305c51004a901c50dd42021e4018440109e83c05c0800c51004006d43170800b2a413022050808090040d004a77906031e4230000000cd5305c1b004a90386f454317024012a4090a124300c7901c000000471430b040012a40112864605c1000c1b00426414117034011440129d950c5c1b004a90100a81020b02001000000022,
0x50834200047900400f918021e4018440529695080809004a9004a7794603020050000002f04085c79004000000119420d1e4018440111f14105c100041b004022cf01706c011000300134185c400045100403814c17020010000003d85082c080161100408154317034020000002435305c10024a907010810617020031440100e84185c090044000423854c17024012a40613e9,
0x5305c7902400000101d4217144012a40a11cc4102c170042000421f1430b080012a4010a8550c081700479004091d430b0340106c0122404105c20004000000275421703401144010a2850c080d0045100448f5060205c050000000a75082c090040d0046785430b03401040051a845305c4002ca905411a54617144012a422136a4305c1002400000054143171e4010000002a4,
0x4605c090041000c26414c17144012a4021c2e5080c7910c0000000d14317034010800302a05040851004a900486bd4317144012a41509ce50808170147900507b1430d05c0500000024c5180817014790052b61431706c012a42222135183417014790054ba14c17100012a4210bdc5185c0b024000000d0d0202144011e40100225305c1b004a900c2f94f01700c01100010010,
0x50834790061100507c10c0b0200584401093550c5c51004a900c48c94c0305c0100000039b4180851004790042289061706c011000b00e350c5c09004a902887314c17100012a43104614185c090042000c03ad41031e41f0000001af5305c51004a90484fc1410d1e4018440531b850c0809004a900428fd06031e41a0000000ca3c05c0800c1b0042071430205c051e401224f,
0x5180c79034000000bed460206c012a40112db50c5c51004a90a848cd060b040018440108da4600c400140000005b946021e4018440512d85082c0d004200144839420206c012a40109df5180c7901c000000bf1460d1e401844014b215305c0d00400000102546172a407000000384508087900611004e7c118170400b1440101915305c51004a90140f39430d05c051e4012a93,
0x4602c5100611004061d041706c0108009009150c5c51004a904c688104170400b1440108924102c400045100422114c1706c012a4212c4c5305c7900c000001009420d02c0108003083d5080c790f40000000bd06031e4110000000c65180c79010000000be94c1706c012a40424345183408004790042c7506021e4018440120b45085ca90a800000011d4c17024012a40a13ed,
0x5045ca90a800000077104170800114401088f50834040040000000dd061700c010800308df4185c100241b00403a90c1706c0110009094450c2c090040d004a8f9040b0400100000006150c2c10004a90046a054103100050000001b950c5c51004a90244849460d02c01080030b1f5185c1b004a908c6881430b010012a40101ff5045c09004a9088a761431706c012a40a01cc,
0x5305c51004a908c8ff5040b144018440108815305c2000ca90c41161410302c020000001bb4185c200240000003e1430d0400100000027350c5c51004a90642a854317024012a41922a15082c09004a900480d90c0b0200100000011450c3417004790052925430d040031e401028d5185c51004a90308ce5421703402144012a2d4300c170140000003f1420b1000514401020f,
0x50834790061101507cd430b040052a4010a845085c04004a902408494617080032a41c03705085ca90c40000000bd4217024012a4291a21508340b0041000420e9430205c051e40152544605c0800451004065d04171e4060000000985182c20006110040c594c031e44c0000003b13c05c1b004400240075430b03401144010a3e4185c0b0100000003bd04171e404000000096,
0x3c05c1000c51004004d4202144012a40111e0508087900611014e7ad4c1706c012a4311bff43008510047900403e90c1706c010800b014250c347900611005492d41172a4210000001af5080c791300000007f943021e401844014a495182c40014a90042c45040b0800584401007e4305c790040000005154617144012a41c1b3b5185c2002ca90042a814c17144012a4090438,
0x5182c51004a90040b6918030800100000016d5082c40004a900448214c17100092a41c0c214100c790880000001c90417020011440108874185c1b004200042385420d024010000001e25185c51004a90044de918021e40184401015d504344000479004274d460d0400300000031b518344000c790042c7d430206c012a4011a4141808790061101482b5180b00c01844010988,
0x50c5c51004a90a868cd4c172a40c00000048a5042c20006110042725180b0200584401018d5300c7910c000000ec1420206c012a40101dd5045ca906c0000006bd4102844010000001b65085c1b0044002402454c17144012a40b04745182c17004a90040c50f01706c011000b00123c00a1101400000002d0c0b0400184401013250c2c1b0044000409d906031e4020000000be,
0x518344000c790040c78f017100090000000205082c40004a9004682d461706c012a40e1b6450c34790061100489314617144012a4022b5f518080b0041b0040b494c170800b144010c5a5305c090044002c0f8d420b06c012a40101dd5180c17014000000b5904021e401844010855504341b0040000006c0d803844050000000043300e1100400000000546171e407000000341,
0x4185c0800c00000039d4c17144012a4192bf750c2c40014a90044a0d4317144012a4090a124602c0800611004263142172a42200000023b5305c03004a90c40f4d06021e4018440550a35185c79010000000df8d803080050000000063c00817004000000029410d1e4018440109b441808090047900422894c17024012a40303e55180ca901c000000bd94217024012a4090212,
0x5045ca90480000006bd420b080012a40102075080ca901c0000007e1461706c011000b0b5a50c347900611015491918171000b1440109954105c1b00440004022d4c17144012a40c1bee50c5c51004a900808794c171000b2a4110b705185c51004a90080df1420d02c0104003083d5305c1b004a900c90c118030200100000016d5185c40024a90500dd14302034011e4010a45,
0x3c00c08014000000035420b040052a401020d50c0c400040000009610c1706c01080010943504087900611004c6c946021e4012a40102d34605c0b0140000006794203080050000001f44182c080140000002e9420d080010000000374105c1b0044002c02394617144012a4221b6b4182c200140000002e9420d02c0110001003e5185c51004a9010ad8542031e41f00000004a,
0x50c5c51004a90100a80f01706c0110001081150c0c7909800000098d410d02c011000309d25085ca90640000000bd4617144012a41223663605c4000c000000021460d144020000002d45045ca90300000006bd4c170800b1440103e3508341b00800000079542171000900000022f5305c09004a9044adc14217144012a41501ce5305c51004a90704fe8d80305c01000000005,
0x50c0c7908c0000009b946170340114401034850c5c09004a9024484904021e40184405085b4302c200161100424d506171e4050000000f0504081b004a900406a541032a4010000001c25045ca90240000006f9180b024018440101875080ca90040000007d5430b06c012a40112404180e1100400000028cf01706c010800100105185c51004a901c4af9410d1e4018440139b2,
0x50c0c20014000000965420b02005844010a065183479006110150c990617040011440108e15185c0d008510042d49420b03401080011a0c5305c10024a90703085060205c051e40100a84605c1002c0000006a146021e401844011ae04105c4000c5100402410c021e4018440519024185c1b0044002403a918170400106c01018f4185c790080000003b51817080010000001a4,
0x4182c0900440004035d4302144011e4010a43408085100479004208d43171000b2a40a0a355080c790400000000bd4c1706c0110009042750834200047900420e94c171000b2a4150c6a5045ca900c0000006bd431706c012a4131a2050808170147900527994203020050000001f45085c51004a902428494317024012a4190aa15185c20004510040db90c1702401080030141,
0x5040851004a9004a6a9420b034011440101dd5085c4000c0000000bd4c17100032a40504625305c1b004a900c4f99430205c011e4010a485080c790340000000bd420d05c051e40151e650c2c20004a90044a19430b0200514401027d5085c0b02400000089d420b100050000001f450c0c0b0040000009694c17024012a42323fd4102c400145100401f5430203401144011a41,
0x5305c51004a90088f91430b040052a40112833605c4000c51004202518170200100000019650c341700479004495d0617024010800308df4302c1b0044001404d942172a40a0000002394602c400040000005b518021e40184405316a410087900611014e17d4c0d040010000003ba5082c090040d00480d94c1706c012a421044b5185c1b004a90246d8d430b03401100010280,
0x5085c2002c00000085502031e41400000003350c0c790500000009a5430d05c051e4013294530344000c000000ef118170400b1440109955080c7901c0000007e94c17144012a4050c6c508341000c0000000e1461706c012a40b1a3443008090047900403e906020240102c0100a1418081701479004c2b1410d1e4018440539b750c5c51004a905447614c17144012a4121c78,
0x4605c1b00420024064d06021e4018440128a55082c1b0061100420e1421706c012a40a29cc50c5c51004a9088884d43172a4110000002635185c03004a90280cbd420d020011e401083a5180851004a90044b6d02171000100000003f50c5c40004000000add420b03401080051a0a5300ca901c000000e6546021e401844051ae95305c0b028000001021460b024012a40102da,
0x518341700479004eb590617020011440100e650c5c09004a90708a8d461706c012a40e03645305c4002400000107504170400106c01088f50c5ca90380000009c9420d1e4018440149ef50c5c51004a90280731180b144018440109885305c2002ca9088316d06171000b1440100e35185c0d004510046d154c1701001144010bd45305c51004a9054110d42021e4018440141e8,
0x5082c09004a9004a779180b0800584401018d50c341000c790042a3946170340208003034e3c05c100245100420514c032a4010000003b25085c100240000008bd430b14401844010a745085c1b004a90a868cd4617100030000003565040e110140000006c9430b034011000502824600c1700400000055541171e4090000001c14100c790a00000001d54c1706c012a41423d2,
0x460081701479004456d46021e401844054aed5085c51004a90a4a885180202c0106c0101535082c40014a900428294317034021000902b54085c200240000000bd42172a40100000002c4605c7900c000000671431706c012a4191aa1508080d0047900407894c17144012a4232c7b50c5c0b01c000000aa54c1706c012a4312c5550c5c20024000000ae94c17024012a40c1bee,
0x5085c51004a900447694317100092a40202115183409008000000b51021708003000000041418080b0045100422894c030200500000039650c5c0b004000000a91421706c012a402021e50c5c51004a90a428854117034010000001bc5305c09004a90704fe94317144012a41c22a35185c51004a90040de14c031e4130000003a63300c4001400000000d0c1702401100010943,
0x4105c1000c5100402410c0205c050000000fc4100c200140000001894617144012a40e2b6440808790061101480a54c1702c0900000040750c5c51004a906c4a5502031e40200000002d4080c790140000000bd4c0d00c020000003b950c08790061101489194617144012a4011b7b3c05c1000c51004203d4317080030000002b850c340800c0000009d1040b0800584401087f,
0x50c5c40004a90042769430b080050000002595085c0d0041b004085d020b080050000000235185c51004a90444a89460b144012a4010ad546008790061100425654c17100012a40c0c5e43008510047900423ed0617024010800908e25185c2002ca90442a894c1706c012a4190bf74300c79068000000495040205c051e4011852410081b00479004013146172a429000000393,
0x5305c1b004a9028b0e54c031e4070000003a041008790061100441594c172a4070000004865085c1b004a900c68c9421706c0110009088d530341000c000000ef1420b0200100000003f3c05c09004400040041420b06c012a40109df3c05c1b0044002c20554c170800b0000004225085c0d0081b004886d4c17144012a40b0c3a5305c0800ca90c42f8904031e41900000006f,
0x4302c100061100424cd4317144012a41c2aa35300c79010000000e794c17144012a41b03f950c08790061100549214217144012a4022a1e4082c400161100400f5420b05c012a401003b43008790061100484254217024012a4090a125085c0d004400042769430b0200106c0102763c05c0300440024205142171e4070000002254300c7905000000048d460b080052a4010310,
0x4185c20004510040381040b0400105c01087c4182c1700420014036d4c172a4010000004804605c4002451004064d0c1706c010800b09394600c7910c000000615430b06c0108005027d460087900611004e5810c031e4110000001213c05c080041b004006542171e4010000002225305c4000c000001069460d100011e4010b1d4100c7907c0000001c5421706c012a4131220,
0x5080879004a90040789420205c011e40101e74600c791300000006194102024012a40129aa5180817014000000b594317144012a40121da5305c1b004a90a87151420b080012a4010a0c4600817004790054565461706c012a40523333c05c030042002c00494617144012a4210a115183417014790040bbd4617144012a40603624100c790400000001ad4c17144012a40c23ee,
0x50c2c0d0041b00408f14c17024012a42213fb50c2c51004a900449014c17144012a41c1c794105c4002451004223542170800b2a41502344182c1b0061100423514217024012a4131a205083451008000000795420d05c011e40109ee5085c51004a90542739181706c011000301924305c200240000005414317040010000002b75185c1b004a9088adb146031e41a000000304,
0x4602c090061100426214c1706c012a402042d5305c51004a903891d8f01706c010800108114105c1b0044000c2231410d1e4018440141b250c5c79014000000a9d41031e4430000001af4105c0b00c00000025504031e40a00000006a4605c4000c510040649430b100052a4011a884085c790140000000cd04021e40184401405150c0e1100400000091918031e43d000000184,
0x50c5c51004a905008b146170340214401135350c5c0800c510042a694603040010000002f750c081701479004091946021e4018440122e14080e110040000000a541021e4018440509b55185ca9050000000e34f0170200302401001b4105c1b0042000c02410c1702c040000001484105c1b00440004223d420b010011440101e6504081b004a900426b1421706c010800b0230,
0x4182c20006110042369430b00c018440102735305c51004a90442fbd04031e4010000000653c05c09004400240075461702c0a0000003444300c7900800000046542172a413000000032460087900611014e5ad46031e411000000300518342000c000000c6ccc03020010000000025082c08004a9004271918170800b1440101914180c0b0080000002f1430d100011e401028b,
0x5045c0b0240000007054c1706c012a4031c2f5185ca902c000000e1d4c170400b2a40203755082c10014a90042829410b034011440129ac4182c08004510042361420b024010340109df41808090040b0042289420b05c012a401083c4180a1100400000028d06171000b0000000f950c2c0d004400042a054617144012a4091b633c05c1b0042000c203d430b080052a4010a84,
0x5185c51004a90300ce5040b080010000000615305c0b0180000010154317144012a4151a3443008090047900423ed0c170100106c01093a5080c170140000007a0f0170100106c0100163c05c0300420004204504021e4018440540525185c51004a90644cc5410b06c012a40129aa50c36110040000009194c17144012a4022c2e508341000c7900400e5460d1000100000031a,
0x5305c51004a9084112d461706c012a40b2234430087900611014844104170800b1440108925305c51004a90488fc14c17024012a40223e450c342000c790040a3543170340106c0112ae4302c400161100424d5410b144012a40101a950c3417004790046a414c171e404000000403418081701479004e2b504170400300000009e4305c0800c0000004f50c021e4018440550fe,
0x5180c79020000000bf546172a4020000003815305c1b004a908c2ff54c17144012a4221c524305c2002c5100405094c17144012a4042be74102c1700451004020146172a4050000003835180809004a90046b414317020032a4030a324102c400061100401ed181706c0110009019350808790061101467b1430d02c0110001028b4102c10014000000189420d1e4018440151ee,
0x4302c080140000004554c0d144020000003b95185ca908c000000319461706c012a40e0b645305c0d0044000c3034f017080031440100135085c09004a9008a8794602144012a4011ad050c5c0d008510046a7d460202c012a40102d34105c10024510042235060b010018440100d5418087900611004c2d5020b020018440100395180c79008000000be5430310005000000259,
0x5185c51004a90382d914c0d844050000003b55305c51004a90508f49410b100012a40109c75082c0d0044001448394c1706c012a401242c4305c790140000005254202144012a40129de50c5c51004a9028273106021e4018440500a84300e1100400000044d46170100106c010b3250c5c09004a9070aa8d460b100012a40113195305c1b004a905451154c17144012a4090bea,
0x50c5c1b004a90648a8518030800500000016e5305c0d00851004304d0c171e40200000014650c0c7901400000098d061702c020000000ed5082c51004a9004a7794c171e407000000406518347900611004ac8d0c17040011440109434100c0b0080000001910617020010240108de5180ca9008000000bd14c17144012a4062be85080817004000000799420206c012a40119e1,
0x508344000c7900420f5430d1e40184401028f5082c40014a90044838f01706c010800908145305c51004a900450a906170200306c0100e84185c040041b004229cd803100010000000075180879006110154bb9180202c0106c0109544105c7900400000024d1817040091440101934185c0b0200000003cd46170200300000033650c347900611014091918031e41f00000017f,
0x5085c20004a90a4288504170240110003009050c340400c0000009d1430b01001844010244408087900611014a0a5180205c01000000155410081b0047900421350c17024010400901405040ca901c0000007154217144012a40119da43008090040b00403e94317024012a41202984605c4002400000069d420d024020000001e55185c51004a90082d7d420b06c012a40119e1,
0x50c347900611014ca4d4117100090000001af50c087900611014a9454c17020012a4210bdc5185ca9038000000e25460b020050000002f050c080b004a90042915181700c011000b01915040c790880000006bd4617144012a41203663c05c100045100400414102844050000001b250c0851004a900488f54317144012a41b1a95504344000c00000075141172a41c0000001af,
0x5305c1b004a9038af45430b06c012a4010a3f3c05c090044000c203d18030200500000016e5082c51004a9004277d460d1e40184405232950c0809004a9004a8f9461703402100010b4f5305c51004a902c90f1180b0200584401098e5182c1b004a90046b414c1703401144011c105185c1b004a90648cc5421706c012a4020a1e5185c04004a90300a5cf00205c0500000000b,
0x4182c400045100423614c17144012a41b0bf950c2c080041b00429dd1802024011e40101535305c1000c00000106946171e40800000034250408790061100446c942172a42300000002f4600c790400000005e54617144012a403237d5305c1b004a90a42ff94217144012a40e2a1f5082c20014a900408354c17024012a4110bef4185c200245100423894c17144012a40a2c39,
0x50834400040000000dd1817020030000001985185c09004a90a4acf1460d05c051e4010aef5305c1b004a903811014317100092a414022c5185c51004a904c6cc14103020050000001b95080c7908c0000007f518031e40d0000001785185c79008000000cf9180b1000500000016e5085c0d008000000791181702c090000001a2430087900611004a429460d00c020000002d4,
0x50c5c51004a9004a7694602144012a40122dc5305c20024a90703085410b080058440109cc5185c09004a90300ce542171000b2a40a0a354185c2000451004238518170800b0000001a83c00c100040000000310603844050000000a750808170140000007a14c170100106c0103d54182c100040000002e54617144012a4060b6250c5c51004a904c4881060b080010000000b9,
0x4102c100141b004220d460d1e40184401432c4605c1002c1b004064506171e4060000000f15085c40004a90a4288542021e4012a40109e54105c1002c1b00422494c17144012a43123ff4305c4002c5100405094c17034010800b040b4600c7901c0000005d543172a42a0000002625080c790680000007f14c17024012a41223f05305c1000ca9064106d421706c012a4022a1e,
0x5080851004a9004277d4317100032a4060abe4605c4000c000000699410b144012a40119ae50c2c0d004100140a09420d100011e401083a50c2c20004a90040a01430b0340106c010a3e5040c790280000006b9430b144012a4011a415182c10014a90046c4d4c17024012a4042be74605c1b0044000c26414c1706c012a41c2c4a4082c510061100400ed04021e40184401484f,
0x4105c1b0042000c2231430b080052a401128350c3440004790042a314217024010340229e350808790061100487a1420b04001844010a01518341701479004eca5431706c012a4041aa04105c090044002402454102144012a40109ac50c5ca908400000098d4317144012a41b22955080c790500000000c142172a4140000000355045ca901c0000006bd4c17144012a40e2bd1,
0x50434790061101466d94c1706c012a41203f04105c4000451004022d4c17144012a4011c2b5085c51004a90280731410b06c012a40109ac5082c0d00440004081d420b010011440109e8508342000c0000000e11817040090000001a75080c790440000000c9430302c0200000025b50c081701479004291941021e4018440511b6518087900611004ab8918170200106c010197,
0x40808790061101440a1430b00c01844010a7450c341b00400000091143021e40184401024750c5ca906c000000b3518021e4018440141613c05c40004510042044f017024010400100105085c0d004510048864f01702401100090814430080b0045100423ed421706c012a41529ce4300c79004000000461430d05c051e40112925085ca90380000007f943171000b0000002bc,
0x5045c09004a9088476141172a4060000001af5085c0b0100000000bd020b10005000000023518340800c790040c7942170800900000022f5305c1002ca9008308d430b040012a40102805305ca908c0000012594c17144012a40923eb4085c080045100401014c17144012a4210c4c4182c1b004400142375180b0100184401098a4105c2002451004024542172a40b00000002f,
0x50c5c51004a9054a739431706c012a41529ce50834100040000000dd4c1706c012a4040c324302c170044001424d5430205c051e4013a465305c51004a90c40ffd4317034011440102b14080a110040000000a541021e4018440541b85182c40014000000bc1060205c011e40120a450c5ca9054000000b2d4617144012a4191b3150c3479006110042a44f0170100106c010817,
0x5305c51004a908c2ff5181706c011000909945182c09004a90044b6d180305c0500000015a5080879006110148799420b024012a40109df3c05c10004000000079461706c012a40b2a345303440004000000ee942172a40500000002f5185c51004a90a44cf14117144012a40111da3c05c20024510042051430d080031e4010a8e5305c51004a90180fa14317024012a40a11cc,
0x508347900611014a7a5180b0200100000016d50c0c08004000000961040b05c0114401088150c5c0d008510048a79460206c012a4012ad15300c79068000000ea5430d080010000002734082c040061100400dd18171e4070000001a04100c400040000001854c17144012a41313f250c340b004400042a31430b02001844010a7b5080c790080000000bcf017024010800b0012,
0x50c5c0b014000000a9d4c032a4020000003b350c2c40004000000960f017024011000108114605c030042000c26414c1706c012a405243550c081701479005294d42170100106c0109e83c05c2000c51004203d4617080032a419036f50c5c1b004a9028a7314c1706c012a4151c4650c081700479005293143172a40c00000026350c5ca90480000009a918170240110001018f,
0x50c340b0042000c0a354217144012a42a22335305c51004a901c70dd06021e4018440508b0
]⟩
theorem mask_landmarks : lookup maskDictionary 1837539807153094656 = some 0 ∧ lookup maskDictionary 2901127847329234978 = some 554 ∧ lookup maskDictionary 2991205201572003840 = some 1177 := by decide +kernel
def maskPool : Array Nat := #[
0x966996966996699669699669,
0x699669699669966996966996,
0xff00ff00ff00ff00ff00ff0,
0xf00ff00ff00ff00ff00ff00f,
0xc33c3cc3c33cc33c3cc3c33c3cc3c33c3cc33cc3c33c3cc3,
0x3cc3c33c3cc33cc3c33c3cc3c33c3cc3c33cc33c3cc3c33c,
0x55aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa55,
0xaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aa,
0xdddd6666bbbbffffdddd6666ffffdddd6666bbbbffffdddd,
0x200290094004000002200990000002200990400400002002,
0xff0f00ff00f0ff00ff0f00f0ff0f00ff00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff0f00f0ff00ff0f00ff00f0ff0,
0xf00f0ff00ff0f00ff00f0ff0f00f0ff00ff0f00ff00f0ff00ff0f00ff00f0ff00ff0f00f0ff0f00ff00f0ff00ff0f00f,
0x666699999999666666669999999966666666999999996666666699999999666666669999999966666666999999996666,
0x999966666666999999996666666699999999666666669999999966666666999999996666666699999999666666669999,
0x418282411428281441828241281414288241418228141428281414288241418228141428418282411428281441828241,
0x42020044100004110080810820000822004042000414100820000822004042000414100100808100082820004202004,
0x4141000810100882000082042020044100004110080810042020044100004110080810820000822004042000414100,
0x410000411008081000828200200404200041410008101008200404200041410008101008008282000420200441000041,
0x81010088200008220040420410000411008081000828200410000411008081000828200200404200041410008101008,
0x200404200041410008101008008282000420200441000041008282000420200441000041081010088200008220040420,
0x8282000420200441000041081010088200008220040420081010088200008220040420410000411008081000828200,
0x100808100082820004202004004141000810100882000082004141000810100882000082042020044100004110080810,
0x966969966996966996696996966969966996966996696996966969966996966996696996966969966996966996696996,
0x699696699669699669969669699696699669699669969669699696699669699669969669699696699669699669969669,
0x3c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c3c3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3c,
0x824141822814142882414182142828144182824114282814142828144182824114282814824141822814142882414182,
0xc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3c3c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c3,
0x281414288241418228141428418282411428281441828241418282411428281441828241281414288241418228141428,
0x142828144182824114282814824141822814142882414182824141822814142882414182142828144182824114282814,
0x820000822004042000414100100808100082820004202004100808100082820004202004004141000810100882000082,
0xbebebebee7e7e7e77d7d7d7ddbdbdbdbbebebebee7e7e7e7dbdbdbdbbebebebee7e7e7e77d7d7d7ddbdbdbdbbebebebe,
0xdbdbdbdbbebebebee7e7e7e77d7d7d7ddbdbdbdbbebebebe7d7d7d7ddbdbdbdbbebebebee7e7e7e77d7d7d7ddbdbdbdb,
0x7d7d7d7ddbdbdbdbbebebebee7e7e7e77d7d7d7ddbdbdbdbe7e7e7e77d7d7d7ddbdbdbdbbebebebee7e7e7e77d7d7d7d,
0xe7e7e7e77d7d7d7ddbdbdbdbbebebebee7e7e7e77d7d7d7dbebebebee7e7e7e77d7d7d7ddbdbdbdbbebebebee7e7e7e7,
0xc33c,
0x3cc3,
0x6969,
0x4969,
0x6961,
0x1694,
0x8696,
0x9696,
0x9616,
0x9692,
0xfffe,
0xefff,
0xfb7f,
0xffff,
0xffbf,
0xfedf,
0xfffd,
0xfff7,
0xdfff,
0x7fff,
0xf7ff,
0x5a5a,
0xa5a5,
0x1842,
0x2481,
0xcccc,
0x3333,
0x4218,
0x8124,
0xff0,
0x9006,
0xf0ff,
0xff0f,
0x90,
0x600,
0x60,
0xfd7e,
0xbfff,
0xfbff,
0x7ebf,
0xffdf,
0xdfef,
0x5aa5a55a,
0xa55a5aa5,
0x69966996,
0x96699269,
0x96609469,
0x96699669,
0x69966906,
0x69064996,
0x6699660,
0x94699669,
0x96499669,
0x92699669,
0x96290669,
0x96699649,
0x96699629,
0x29966992,
0x60966996,
0x69946996,
0x69962996,
0x69926096,
0x49966994,
0xf00f0ff0,
0xff0f00f,
0x69699696,
0x96966969,
0xfffffff6,
0xf6ffffff,
0xff6fbfff,
0xffffffff,
0xffdf6fff,
0xfff6fbff,
0xfffbffff,
0xfffffffd,
0xfffffffb,
0xffffffbf,
0x6fffffff,
0xfffdf6ff,
0xffffffdf,
0xfdffffff,
0xffffff6f,
0xfbffffff,
0xbfffffff,
0xdfffffff,
0xffffdfff,
0xffbffdff,
0x33cc33cc,
0xcc33cc33,
0x3c0300c,
0xc30c003,
0x60060990,
0x300c03c0,
0xc0030c30,
0x5a5a5a5a,
0xa5a5a5a5,
0x9906006,
0x90090660,
0x6609009,
0xaa5555aa,
0x41822814,
0x14288241,
0x55aaaa55,
0x82411428,
0x28144182,
0x41820014,
0x140000,
0x8200,
0x82001428,
0x14280041,
0x410000,
0x2800,
0x28004182,
0xff7bbfde,
0xffffff7b,
0xeffffff7,
0xfdefffff,
0xfffff7bf,
0xbfdeefff,
0xfff77bfd,
0xf7bffdef,
0x7bfddeff,
0xdeffffff,
0xaa55ffaa,
0xffaaffff,
0xffff55ff,
0x55ffaa55,
0xa55aa55aa55a,
0x5aa55aa55aa5,
0x966996966996,
0x699669699649,
0x699629690669,
0x699669299669,
0x699669699669,
0x926996966996,
0x964996966994,
0x946996966906,
0x966996962996,
0x966996926996,
0x966994966996,
0x966906964996,
0x966096946996,
0x962996066992,
0x690669499660,
0x699469699669,
0x699649699669,
0x699269609669,
0x499660699469,
0x299669699269,
0x609669699629,
0x66992966096,
0xff00ff00ff0,
0xf00ff00ff00f,
0x696969969696,
0x969696696969,
0xfffffffffff6,
0xfff6fffbffff,
0xffff6fffbfff,
0x6fffffffffff,
0xffffdfff6fff,
0xbfffffffffff,
0xfffff6fffbff,
0xdfffffffffff,
0xfffffbdfffff,
0xfffffffffffd,
0xfffffffffffb,
0xfbffffffffbf,
0xff6fffbfffff,
0xfffffdfff6ff,
0xfdffffffffdf,
0xfffdfff6ffff,
0xf6ffffffff6f,
0xfffbffffffff,
0xffbffffdffff,
0xffdfff6fffff,
0xffffffffdfff,
0xffffbffffdff,
0x5a5a5a5a5a5a,
0xa5a5a5a5a5a5,
0xcc33cccc33cc,
0x33cc3333cc33,
0x900990066006,
0x600660099009,
0xc003c00c300c,
0x300c3003c003,
0xc300cc003c0,
0x3c003300c30,
0x99009600660,
0x281428418241,
0x14820000,
0x4182000014,
0x1428000041,
0x280000418200,
0x418200001428,
0x142800004182,
0x55aa55aa55aa,
0x824182142814,
0xaa55aa55aa55,
0x418241281428,
0x142814824182,
0x820000142800,
0x41280000,
0xffff7bf7bfde,
0xdeffffffff7b,
0xfdeffffffff7,
0x7bfdefdeffff,
0xeffffffff7bf,
0xf7bfdefdefff,
0xfffff7ff7bfd,
0xfff7bf7bfdef,
0xff7bfdbfdeff,
0xbfdeffefffff,
0xffaa55ffffaa,
0xffffaa55ffff,
0x55ffffaa55ff,
0xaa55ffffaa55,
0xcc3333cccc3333cccc3333cc,
0x33cccc3333cccc3333cccc33,
0x3cc3c33c3cc33cc3c33c3cc3,
0xc32c3cc3413cc33c34c3c33c,
0xc33c3c41c33cc3343cc3c33c,
0xc33c18c3c33c413c3cc3c318,
0xc3183cc3c33cc33c3cc3823c,
0xc33c34c3c33cc33c2cc3c334,
0xc33c3cc3823cc33c18c3c33c,
0xc33c3c82c33cc3183cc3c33c,
0xc33c2cc3c334823c3cc3c32c,
0x3cc3823c3cc318c3c33c3c82,
0x3cc3c3183cc33c41c33c3cc3,
0x3cc3c33c18c33cc3413c3cc3,
0x34c3c33c3c412cc3c3343cc3,
0x3cc3c32c3cc33c82c33c34c3,
0x3cc3c33c2cc33cc3823c3cc3,
0x18c3c33c3c823cc3c3183cc3,
0x3c41c33c3cc33cc3c33c18c3,
0x3cc3413c3cc334c3c33c3c41,
0x2cc3c3343cc33cc3c32c3cc3,
0x3c82c33c34c33cc3c33c2cc3,
0x413c3cc3c318c33c3c41c33c,
0xc3343cc3c33cc32c3cc3413c,
0x823c3cc3c32cc33c3c82c33c,
0xc33c3cc3c33cc33c3cc3c33c,
0xaa5555aaaa5555aaaa5555aa,
0x55aaaa5555aaaa5555aaaa55,
0x966996699669699669966996,
0x699669966996966996699669,
0xffffffffffffffffffffff9e,
0xffffff9effffffefffffffff,
0xffffffff9effffffeff7ffff,
0x9effffffffffffffffffffff,
0xffffffff79ffffff9effffff,
0xeff7fffffffffffffffff7ff,
0xffffffffff9ef7ffffefffff,
0x79ffffffffffffffffffffff,
0xfffff7ffffef79ffffffffff,
0xffffffffffffffffffffff79,
0xfffffffffffffffff7ffffef,
0xffefffffffffffffffffeff7,
0xffff9effffffeff7ffffffff,
0xffffffffff79ffffff9effff,
0xff79ffffffffffffffff79ff,
0xffffff79ffffff9effffffff,
0xff9effffffffffffffff9eff,
0xf7ffffefffffffffffffffff,
0xffffeff7ffffff79ffffffff,
0xffff79ffffff9effffffffff,
0xfffffffff7ffffff79ffffff,
0xffffffffeff7ffffff79ffff,
0x996699669966996699669966,
0x669966996699669966996699,
0xf0f00f0ff0f0f0f00f0ff0f0,
0xf0ff0f00f0f0f0ff0f00f0f,
0x50a00a0550a0a050050aa050,
0x50aa050050a0a0550a00a05,
0xa050050aa05050a00a0550a0,
0xa0550a00a05050aa050050a,
0x281414282814418282414182,
0x2200990400400002002,
0x200290094004000002200990,
0x99004400000200290094004,
0x966969969669966969969669,
0x999966669999666699996666,
0x66009900660900960069009,
0x666699996666999966669999,
0x900960069009066009900660,
0x99006600990600690096006,
0x400400002002099004400000,
0x20029009044000000220,
0x900940040000022009900440,
0x22009900440000020029009,
0x44000000220900940040000,
0xffffffffbf6fffbf6fdffbf6,
0xfbf6fdffffffffffffffbf6f,
0xdffbf6fdfffffdffffffffbf,
0xbf6fdffbf6fdfbf6fdffffff,
0xf6fdffffffffffffffbf6fdf,
0xffbf6fdffbf6dffbf6fdffff,
0xffffffbf6fdfbf6fdffbf6fd,
0xffffbf6fdffb6fdffbf6fdff,
0x6fdffbf6fdfff6fdffffffff,
0xdddd6666bbbbffffdddd6666,
0xffffdddd6666bbbbffffdddd,
0xbbbbffffdddd6666bbbbffff,
0x6666bbbbffffdddd6666bbbb,
0xfdffffffffbfffffbf6fdffb,
0xf0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0,
0xf0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f,
0xf00f0ff00ff0f00ff00f0ff0f00f0ff00ff0f00ff00f0ff0,
0xff0d00df00f0ff00e70f00f0ff0f00fe00e0ff00df0f00f,
0xdf0f00ff00f0e700ff0f00f0ff0e00ef00f0df00fb0f00f,
0xff07007f00f0ff00be0f00f0ff0f00fb00b0ff007d0f00f,
0x7d0f00ff00f0be00ff0d00d0ff0b00bf00f07d00ff0f00f,
0xff0f00ff00f0ff00ff0f00f0ff0f00ff00f0ff00ff0f00f,
0xf00f0ff00be0f00fd00d0ff0b00b0ff007d0f00ff00f0be0,
0xf00f0be00ff0d00df00f0ff0f00f07d00ff0f00fe00e0ff0,
0xff0f00fe00e0ff00df0f00f0be0f00fd00d0ff00ff0e00e,
0xfb0f00f70070ff00ff0b00b0e70f00ff00f0fb00ff07007,
0xbe0f00fd00d0ff00ff0e00e07d0f00ff00f0be00ff0d00d,
0xff0b00bf00f07d00ff0f00f0ff07007f00f0ff00be0f00f,
0xff0f00fb00b0ff007d0f00f0fb0f00f70070ff00ff0b00b,
0xe70f00ff00f0fb00ff070070df0f00ff00f0e700ff0f00f,
0xff0e00ef00f0df00fb0f00f0ff0d00df00f0ff00e70f00f,
0xf00f0e700ff0f00fb00b0ff0f00f0df00fb0f00f70070ff0,
0xf00f0ff00e70f00ff00f0fb0e00e0ff00df0f00ff00f0e70,
0xd00d0ff00ff0e00ef00f0df0f00f0be00ff0d00df00f0ff0,
0xf00f07d00ff0f00fe00e0ff0f00f0ff00be0f00fd00d0ff0,
0xb00b0ff007d0f00ff00f0be070070ff00ff0b00bf00f07d0,
0xf00f0fb00ff07007f00f0ff0f00f0e700ff0f00fb00b0ff0,
0xf00f0df00fb0f00f70070ff0f00f0ff00e70f00ff00f0fb0,
0xe00e0ff00df0f00ff00f0e70d00d0ff00ff0e00ef00f0df0,
0x70070ff00ff0b00bf00f07d0f00f0fb00ff07007f00f0ff0,
0x666699999999666666669999999966666666999999996666,
0x999966666666999999996666666699999999666666669999,
0xc33c3cc3c33c3cc3c33c3cc33cc3c33c3cc3c33c3cc3c33c,
0x3cc3c33c3cc3c33c3cc3c33cc33c3cc3c33c3cc3c33c3cc3,
0xffff7fd7ffffffffffffffffffffffffffffffff7fd7ebfe,
0xffffffff7fd7ebfeffffffffd7fdfeffffffffffffffffff,
0xffffffffffffffffebfefffffffffffffeffffbfffffd7fd,
0xebfeffffffff7fd7ffffffffffffd7fdffffffffffffffff,
0xffffffffffffffffbfebffffffffffffebfeffffffff7fd7,
0xfeffffbfffffd7fdfffffffffffffdffffffffffffbfffff,
0xffffffffffffffff7fd7ebfeffbfffffd7fdfeffffffffff,
0xbfebfffffdffff7fffffffffffff7fd7ffffffffffffffff,
0xffffffffffbfffffd7fdfeffbfebfffffdffff7fffffffff,
0xfdffff7fffffffffffffffffffffffffffffffffff7fbfeb,
0xffffd7fdffffffffffffffffffffffffffbfffffd7fdfeff,
0xd7fdfefffffffffffffffffffffffffffffffffffeffffbf,
0xffffffffebfeffffffff7fd7feffffbfffffd7fdffffffff,
0xffffffffffffffffff7fbfebffffffff7fd7ebfeffffffff,
0xff7fbfebfffffdffffffffffffffffffffffffffbfebffff,
0xffffffffff7fbfebfffffdff7fd7ebfeffffffffffffffff,
0x7fd7ebfeffffffffffffffffffffffffffffffffebfeffff,
0xffbfffffd7fdfefffffffffffdffff7fffffffffffffffff,
0xfffffffffeffffbfffffd7fdff7fbfebfffffdffffffffff,
0xffffffffbfebfffffdffff7febfeffffffff7fd7ffffffff,
0xfffffdffffffffffffbfffffffffffffbfebfffffdffff7f,
0xfffffffffffffffffeffffbfffffffffff7fbfebfffffdff,
0xc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3c,
0x3c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c33c3cc3c3,
0x55aa55aaaa55aa5555aa55aa55aa55aaaa55aa5555aa55aa,
0xaa55aa5555aa55aaaa55aa55aa55aa5555aa55aaaa55aa55,
0x118844222244881111884422442211888811224444221188,
0x881122444422118888112244224488111188442222448811,
0x442211888811224444221188118844222244881111884422,
0x224488111188442222448811881122444422118888112244,
0x42020044100004110080810820000822004042000414100,
0x820000822004042000414100100808100082820004202004,
0x410000411008081000828200200404200041410008101008,
0x8282000420200441000041081010088200008220040420,
0x100808100082820004202004004141000810100882000082,
0x81010088200008220040420410000411008081000828200,
0x4141000810100882000082042020044100004110080810,
0xc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3c,
0x142828144182824114282814824141822814142882414182,
0x3c3c3c3cc3c3c3c33c3c3c3cc3c3c3c33c3c3c3cc3c3c3c3,
0x418282411428281441828241281414288241418228141428,
0xffffffffdfff7dffe7ffbedf7dffe7ffbedffb7dffe7ffbe,
0xffe7ffbefffbffffffffdfffffffffffdfff7dffe7ffbedf,
0xfb7dffe7ffbefffbfffffffffffbffffffffdfff7dffe7ff,
0xe7ffbedffb7dffe7ffbefffbffe7ffbefffbffffffffdfff,
0xffbefffbffffffffdfff7dffffffdfff7dffe7ffbedffb7d,
0x7dffe7ffbedffb7dffe7ffbefb7dffe7ffbefffbffffffff,
0xfffbffffffffdfff7dffe7ffdfff7dffe7ffbedffb7dffe7,
0xffffdfff7dffe7ffbedffb7de7ffbedffb7dffe7ffbefffb,
0xdfff7dffe7ffbedffb7dffe7bedffb7dffe7ffbefffbffff,
0xbedffb7dffe7ffbefffbffffffbefffbffffffffdfff7dff,
0xdbdbdbdbbebebebee7e7e7e77d7d7d7ddbdbdbdbbebebebe,
0x200404200041410008101008008282000420200441000041,
0x7d7d7d7ddbdbdbdbbebebebee7e7e7e77d7d7d7ddbdbdbdb,
0xe7e7e7e77d7d7d7ddbdbdbdbbebebebee7e7e7e77d7d7d7d,
0xbebebebee7e7e7e77d7d7d7ddbdbdbdbbebebebee7e7e7e7,
0xf6,
0xfb,
0xa5,
0xbd,
0x6f,
0xdf,
0xff,
0x5a,
0x68,
0x69,
0x29,
0x61,
0x94,
0x96,
0x86,
0x92,
0xc3,
0x66,
0x99,
0x3c,
0xfe,
0xbf,
0xfd,
0xf7,
0xef,
0xbe,
0xdb,
0x7d,
0xe7,
0xf,
0x43,
0xc1,
0x81,
0x34,
0x1c,
0x24,
0x42,
0x18,
0xaa,
0x55,
0xcc,
0x84,
0x21,
0x33,
0x12,
0x49,
0x16,
0x10,
0x83,
0x1,
0x7e,
0x7f,
0xff9e,
0xffef,
0xef79,
0x9ef7,
0x79ff,
0x33cc,
0xa55a,
0x5aa5,
0xcc33,
0x6996,
0x9660,
0x9669,
0x6994,
0x6906,
0x6096,
0x4996,
0x6992,
0x669,
0x9469,
0x9649,
0x9269,
0x9629,
0x2996,
0xf00f,
0xe7de,
0x7be7,
0xbd7b,
0xdebd,
0xfff6,
0x6fff,
0xfffb,
0xf6ff,
0xff6f,
0xfdff,
0xff00,
0x300c,
0xc003,
0x660,
0xf00,
0xf0,
0x3c0,
0xc30,
0xf00c,
0xf003,
0xcf0,
0x3f0,
0xc00f,
0x300f,
0xf30,
0xfc0,
0x990,
0x4221,
0x2000,
0x1800,
0x100,
0x55aa,
0xaa55,
0x400,
0x52a4,
0x4aa5,
0x5825,
0xa41a,
0x254a,
0x14,
0x41,
0x2400,
0x200,
0x2,
0x40,
0xbfde,
0xff7b,
0xf7bf,
0x7bfd,
0xfdef,
0xdeff,
0x1aa5,
0x5a81,
0x815a,
0xa558,
0x8000,
0xa552,
0xffaa,
0x55ff,
0x1428,
0x4182,
0x80,
0x4000,
0x8,
0x20,
0xdbff,
0xff7f,
0xe7ff,
0xffdb,
0xffe7,
0xfeff,
0xf7ff9e,
0x9ef7ff,
0x79ffef,
0xffef79,
0xff9ef7,
0xef79ff,
0x5aa55a,
0xa55aa5,
0xcc33cc,
0x33cc33,
0x966996,
0x499660,
0x699629,
0x699269,
0x699649,
0x690669,
0x699669,
0x966994,
0x966906,
0x966096,
0x962996,
0x926996,
0x964996,
0x946996,
0x66992,
0x299669,
0x609669,
0x699469,
0xf00ff0,
0xff00f,
0x969696,
0x696969,
0x7be7de,
0xbd7be7,
0xdebd7b,
0xe7debd,
0xfffff6,
0xfbffff,
0xffbfff,
0xffffff,
0xff6fff,
0xfffbff,
0xdfffff,
0xfffffd,
0xfffffb,
0xffffbf,
0xbfffff,
0xfff6ff,
0xffffdf,
0xf6ffff,
0xffff6f,
0xfdffff,
0x6fffff,
0xffdfff,
0xfffdff,
0x5a5a5a,
0xa5a5a5,
0xff00ff,
0x66006,
0x99009,
0xf000,
0xf000f,
0xc300c,
0x3c003,
0xf000f0,
0x900990,
0xc003c0,
0x300c30,
0xcf00c,
0xfc00f,
0x300f30,
0xc00fc0,
0xf003f0,
0xf300f,
0x3f003,
0x600660,
0xf00cf0,
0xcccccc,
0x333333,
0x248124,
0x812481,
0x421842,
0x184218,
0x609660,
0x499649,
0x299629,
0x926992,
0x66906,
0x946994,
0x10000,
0xaa55aa,
0x800,
0x400000,
0x55aa55,
0x824182,
0x254aa5,
0xa55825,
0x815aa5,
0x58254a,
0x5aa558,
0x800000,
0x240000,
0x80000,
0x180000,
0xf7bfde,
0xffff7b,
0xfffff7,
0xfff7bf,
0xfdefff,
0xff7bfd,
0x7bfdef,
0xbfdeff,
0xefffff,
0xa41aa5,
0xa55a81,
0x40200,
0x4020,
0xa552a4,
0x1aa55a,
0x5a815a,
0x108000,
0x402000,
0x52a41a,
0xffffaa,
0x55ffff,
0x200000,
0xaa55ff,
0x100000,
0xffaa55,
0x418200,
0x20000,
0x142800,
0x280000,
0x820000,
0x1000,
0xdeffff,
0xfffffe,
0xffdbff,
0xffff7f,
0x7fffff,
0xffe7ff,
0xffffdb,
0xff7fff,
0xffffe7,
0xdbffff,
0xfeffff,
0xe7ffff,
0xfffeff,
0xfe7fbfebd7fd,
0xbfebd7fdfe7f,
0x33cccc3333cc,
0x5a5aa5a55a5a,
0xa5a55a5aa5a5,
0xd7fdfe7fbfeb,
0x3cc3c33c3cc3,
0xc33c3c41c33c,
0xc3183cc3c33c,
0x823c3cc3c32c,
0xfdbf7fd7ebfe,
0x7fd7ebfefdbf,
0xebfefdbf7fd7,
0x18c3c33c3c82,
0x3c41c33c3cc3,
0x3cc3413c3cc3,
0x2cc3c3343cc3,
0x3c82c33c34c3,
0x3cc3823c3cc3,
0x3cc3c3183cc3,
0x3cc3c33c18c3,
0x34c3c33c3c41,
0x3cc3c32c3cc3,
0x3cc3c33c2cc3,
0xc33c34c3c33c,
0xc33c18c3c33c,
0xc33c2cc3c334,
0xc33c3c82c33c,
0xc33c3cc3823c,
0x413c3cc3c318,
0xc3343cc3c33c,
0xc33c3cc3c33c,
0xaa5555aaaa55,
0x699669966996,
0x966996699669,
0x3fcffc3ff3fc,
0xcff33fcffc3f,
0xf3fccff33fcf,
0xfc3ff3fccff3,
0x55aaaa5555aa,
0xffffffffff9e,
0xffefffffffff,
0xffffeff7ffff,
0xffffffffffff,
0xffff9effffff,
0xfffffffff7ff,
0xf7ffffefffff,
0x79ffffffffff,
0xffffffffff79,
0xfffff7ffffef,
0xffffffffeff7,
0xeff7ffffffff,
0xffffff9effff,
0xffffffff79ff,
0xff9effffffff,
0xffffffff9eff,
0xff79ffffffff,
0x9effffffffff,
0xffff79ffffff,
0xffffff79ffff,
0x50a00a0550a0,
0xa05055aaa050,
0xaa5505a0aa55,
0xaa55500aaa55,
0x5a0aa5505a0,
0x55aa0a0555aa,
0x500aaa55500a,
0x55aaa05055aa,
0xf0f0f0f0f0f0,
0xf0f0f0f0f0f,
0xa050050aa050,
0xa0550a00a05,
0x50aa050050a,
0xa0555aa0a05,
0x33cc33cc33cc,
0xcc33cc33cc33,
0xc30c0030c30,
0xc0030c30c003,
0x300c03c0300c,
0x3c0300c03c0,
0x3c82c33c3c82,
0x1cc3c3381cc3,
0x3cc3c3343cc3,
0x34c3c33c34c3,
0x2cc3c33c2cc3,
0xc32c3cc3c32c,
0xc33c2cc3c33c,
0x821c3cc3821c,
0xc3381cc3c338,
0xc33c3841c33c,
0x413c3cc3413c,
0xc3343cc3c334,
0x3841c33c3841,
0x3cc3821c3cc3,
0x441111888822,
0x20000410,
0x8200004,
0x41000000000,
0x966969969669,
0x280,
0x666699996666,
0x100000000,
0x999966669999,
0x1000000,
0x800001000000,
0x820,
0x140,
0x14000000000,
0x800001000,
0xffbf6fdffbf6,
0xffffffffbf6f,
0xfdffffffffbf,
0xdffbf6fdffff,
0xffffbf6fdffb,
0xbf6fdffbf6fd,
0x6fdffbf6fdff,
0xf6fdffffffff,
0xc82333c44c33,
0x4c3331c88c33,
0x2008010,
0xcc31138ccc32,
0xcc3223ccc413,
0xc41333ccc823,
0x8c33324ccc31,
0xcc3333cccc33,
0x20180,
0x4000002000,
0x201008,
0x400000200,
0x18040000000,
0x23ccc41333cc,
0x33ccc82333c4,
0x324ccc31138c,
0xffffdddd6666,
0xbbbbffffdddd,
0x6666bbbbffff,
0x900940040000,
0xdddd6666bbbb,
0x200290094004,
0x22009900440,
0x8000000,
0x44000000220,
0x20029009,
0x200004100000,
0x200004000,
0x400000000000,
0x400000000,
0x800001400000,
0x82000040000,
0x82000000000,
0x100000000000,
0x8200000,
0x80000140,
0x28000000000,
0x20000010000,
0x8000010000,
0x28000010000,
0x10000000,
0x2200990,
0x40000000000,
0x4000000000,
0x4000000,
0x1000000000,
0x400400002002,
0x40000000,
0x10000000000,
0x8000000000,
0x80000000,
0x2800000,
0x2000001,
0x800001,
0x2800001,
0x4100000,
0x200000000,
0xfbf6fdffffff,
0xffffffbf6fdf,
0xfffffd7ffffe,
0xdffffbefffff,
0xfffdffffbfff,
0xfffffffffd7f,
0xfffffffdffff,
0x7ffffebfffff,
0xffffdffffbef,
0xfffffffffff7,
0xfffffffff7df,
0xf7dffffbffff,
0xfffffff7ffff,
0xefffffffffff,
0xfffff7dffffb,
0xffffbfffffff,
0xffff7ffffebf,
0xfbefffffffff,
0xfffeffffffff,
0xfebfffffffff,
0xfd7ffffeffff,
0xfff7ffffefff,
0xffffefffffff,
0xffffffff7fff,
0x666699999999666666669999,
0x3cc3c33c3cc3c33c3cc3c33c,
0xc33c3cc3c33c3cc3c33c3cc3,
0x5ffaa5ffffa55ffafa5fffa5,
0x999966666666999999996666,
0xf00f0ff00ff0f00ff00f0ff0,
0xffffffffffffffff7fd7ebfe,
0xd7fdfeffffffffffffffffff,
0xfffffffffeffffbfffffd7fd,
0xffffd7fdffffffffffffffff,
0xffffffffebfeffffffff7fd7,
0xfffffdffffffffffffbfffff,
0xffbfffffd7fdfeffffffffff,
0xffff7fd7ffffffffffffffff,
0xbfebfffffdffff7fffffffff,
0xffffffffffffffffff7fbfeb,
0xffffffffffbfffffd7fdfeff,
0xfffffffffffffffffeffffbf,
0xfeffffbfffffd7fdffffffff,
0xffffffff7fd7ebfeffffffff,
0xffffffffffffffffbfebffff,
0x7fd7ebfeffffffffffffffff,
0xffffffffffffffffebfeffff,
0xfdffff7fffffffffffffffff,
0xff7fbfebfffffdffffffffff,
0xebfeffffffff7fd7ffffffff,
0xffffffffbfebfffffdffff7f,
0xffffffffff7fbfebfffffdff,
0xa5fffa5f5ffaa5ffffa55ffa,
0xfa5fffa5a5fffa5f5ffaa5ff,
0xffa55ffafa5fffa5a5fffa5f,
0xff0f00ff00f0ff00ff0f00f,
0xbffd7bbfdeeffddef77beff7,
0x666699999900224466669999,
0xaa55aa55aa55aa55aa55aa55,
0xcc33cc3333cc33cccc33cc33,
0xa5a55a5aa5a55a5aa5a55a5a,
0x5aa5005a0000a5005aa500,
0x5a5aa5a55a5aa5a55a5aa5a5,
0x33cc33cccc33cc3333cc33cc,
0xa500005a00a55a00a500005a,
0x5a0000a5005aa5005a0000a5,
0xa55a00a500005a00a55a00,
0xff0f00f70070ff00ff0f00f,
0xf907007f00f0ff00f907007,
0x7f0f00ff00f0f9007f0f00f,
0xff0f00f900907f00ff0f00f,
0xff0f00fe00e09f00ff0f00f,
0x70070ff00ff0f00f70070ff0,
0xf00f0ff00f907007f00f0ff0,
0xf00f0f9007f0f00ff00f0f90,
0x900907f00ff0f00f900907f0,
0xe00e09f00ff0f00fe00e09f0,
0xf00f0ef00f70f00ff00f0ef0,
0xf00f0f700ff0f00ff00f0f70,
0x121281818181484848482424,
0x8008000000002000040000,
0x1000000080000,
0x200000000000000000000,
0x4004000000001000000080,
0x1000000080000000,
0x80000000020020000000000,
0x699696699669699669969669,
0x966969966996966996696996,
0x4000000000000000000080,
0x10000000000000000,
0x3c3c3c3cc3c3c3c33c3c3c3c,
0x8000000000000000004000,
0x400000000000000,
0x200000000000000000100,
0x200000000000,
0x40000000000000000000,
0x400000000000000000,
0xc3c3c3c33c3c3c3cc3c3c3c3,
0x100000000000000000002000,
0x40000,
0x80000000000000000000000,
0x200404200041410008101008,
0x40000000000000000800800,
0x20000040000000010000000,
0x20000000000000010000000,
0x100000008000000000002000,
0x100000008000000000,
0x100000000000000000,
0x400000000001100000088000,
0x400000000001000000088000,
0x220000400000000100100,
0x20000400000000100100,
0x880000000000200400400,
0x2000004000000000,
0x10000000800000000200200,
0x20000000000000010,
0x20040040000000010,
0x40040000000010,
0x2002000000000000011000,
0x80080000000020,
0x1001000080080000000000,
0x1001000080080000000020,
0x1001000000000000000020,
0x10000000800000000,
0x110000008800000000002,
0x400000000000100000008,
0x440000000000100000000,
0x800000000002000004,
0x200000400000000001000000,
0x80000000020020040000000,
0x7dffe7ffbedffb7dffe7ffbe,
0xffffffffdfff7dffe7ffbedf,
0xfffbffffffffdfff7dffe7ff,
0xffe7ffbefffbffffffffdfff,
0xffffdfff7dffe7ffbedffb7d,
0xfb7dffe7ffbefffbffffffff,
0xdfff7dffe7ffbedffb7dffe7,
0xbedffb7dffe7ffbefffbffff,
0xffbefffbffffffffdfff7dff,
0xa5a55a5a5a5aa5a5a5a55a5a,
0x5a12a18585a55a5a5a4824a5,
0x4200100004000180000,
0x20040001400018000000,
0x1800008000020000000420,
0x5a5aa5a1a185485a5a5aa524,
0x5a5aa52424a55a5a5a12a185,
0x5a4824a5a5a55a12125a85a5,
0x5a5aa5a5a5a55a5a5a5aa5a5,
0xa185485a5a5aa52424a55a5a,
0x24a55a5a5a12a18585a55a5a,
0x10000400018000080000200,
0x85a55a5a5a4824a5a5a55a12,
0xa5a55a12125a85a5a5a15a48,
0xa5a15a48485aa5a5a524125a,
0xa524125a5a5aa5a1a185485a,
0x7d7d7d7ddbdbdbdbbebebebe,
0xe7e7e7e77d7d7d7ddbdbdbdb,
0x1000000000000000000020,
0x2000000000000,
0xbebebebee7e7e7e77d7d7d7d,
0x10000000000000,
0x400000000000000000008000,
0x8000000000000,
0x100000000000000000002,
0xdbdbdbdbbebebebee7e7e7e7,
0x40000000000000000000800,
0x200000000000000000000000,
0x100808100082820004202004,
0x8282000420200441000041,
0x4141000810100882000082,
0x200004400000000000,
0x200004000000000001,
0x200000400000000001,
0x200004400000000001,
0x4400000000001,
0x10010000800800,
0x40000000010010000800800,
0x40000000010000000,
0x20000040000000000000000,
0x100000000000000000022000,
0x100000008000000000022000,
0x8000000000022000,
0x100000008000000000020000,
0x8008000000002000044000,
0x2000044000,
0x200000400000000,
0x1100000088000,
0x220000000000000100100,
0x80000000020000000,
0x80000000000000040,
0x80000000020000040,
0x80000000000200400400,
0x880000000000200000000,
0x880000000000000400400,
0x4004000000001000000000,
0x4004000000000000000080,
0x10000000800000000000000,
0x2002004000000000011000,
0x4000000000011000,
0x2002004000000000010000,
0x2002004000000000001000,
0x100000008800000000002,
0x10000008800000000002,
0x110000008000000000002,
0x110000000800000000002,
0x800000000002200000000000,
0x800000000002200004000000,
0x800000000002000004000000,
0x800000000000200004000000,
0x2200004000000,
0x440000000000100000008,
0x440000000000000000008,
0x40000000000100000008,
0x800000000000000004,
0x100000008000000,
0x80000000000000040000000,
0x2000000000,
0x81010088200008220040420,
0x20000000000,
0x10000000000000000000200,
0x42020044100004110080810,
0x400000000000000000008,
0x820000822004042000414100,
0x20000000000000000000000,
0x80000000000000000000,
0x20000000000000000,
0x800000000000000000000000,
0x20000000000000,
0x8000000000000000000,
0x10000000000000000000,
0x800000000000000,
0x1000000000000000,
0x1000000000000000000,
0x80000000000,
0x200000000000000000,
0x2000000000000000001000,
0x4000000000000000,
0x40000000010010000000000,
0x8008000000002000004000,
0x8008000000000000044000,
0x200000000000000,
0x400000000001100000080000,
0x400000000001100000008000,
0x400000000000100000088000,
0x200000400000000100100,
0x220000400000000000000,
0x20000040,
0x800000000000200400400,
0x1000000080,
0x10000000000000000200200,
0x800000000200200,
0x110000008800000000000,
0x2000004,
0x800000000002000000,
0x400000000001000000,
0x100000000000000,
0x20020040000000,
0xe7ffbedffb7dffe7ffbefffb,
0xffffffdffffbbffffffffffe,
0xfbffffffffeffeffff7ff7ff,
0xfdfffffbffffffffefffffff,
0xefffffff7ffffffffffddfff,
0xff7ff7ffffffffdffffbbfff,
0xffffffefffffff7fffffffff,
0xfffffffffdfffffbffffffff,
0xbffffffffffeeffffff77fff,
0xfffddffffbffffffffeffeff,
0xfffffff7ffffffffdfffffbf,
0xfff77ffffffffffdffbffbff,
0xffbffbffffffffefffffff7f,
0xffffffffdfffffbfffffffff,
0xfefffffff7ffffffffdffdff,
0xfffffffdffbffbffffffffef,
0xffffffffefffffff7fffffff,
0xffdffdffbffffffffffeefff,
0xffeffeffff7ff7ffffffffdf,
0xfffffffefffffff7ffffffff,
0xfffeeffffff77ffffffffffd,
0x7ffffffffffddffffbffffff,
0xfffbbffffffffffefffffff7,
0xffffff7ffffffffffdfffffb,
0xdfffffbffffffffffeffffff,
0xfffffffffefffffff7ffffff,
0xf7ffffffffdffdffbfffffff
]
end Owner36PerfectInherited

namespace Owner36FullChecks
open Owner36PerfectInherited Owner36Mask
def getRank : Nat → Nat → Nat × Nat
  | 2, m => match m with
    | 9 => (6,0x3009ffc02802ffe004007ff)
    | 11 => (10,0x140300300e02402002010004007ff)
    | 13 => (12,0x600e0280400301601404802008004007ff)
    | 23 => (11,0x1ffffffffffe01bff804fffffc0380afffffc02803ffe027ff802010004007ff)
    | 27 => (18,0x24057ff01603bff807019ffc07804ffe044047ff01a01bff803021ffc02802ffe004007ff)
    | 81 => (54,0x1b039ffc0e832ffe0ac0f7ff0660a3ff823059ffc0f806ffe0541a7ff05209bff813049ffc1680affe0bc107ff00e033ff80f02dffc1a81affe0c4157ff04e08bff805029ffc12812ffe024177ff01603bff819061ffc10804ffe044047ff01a063ff803021ffc0b802ffe004007ff)
    | 121 => (110,0x370700841c8130440f81d00b029ffc1182e07e1ac1d8680180700a828ffe03c1205d05e18c200480d807c1e7ff0d20680686103a0600b04e052143ff8550200ac128450bc148180330c9ffc2080609215c368360400481e80affe0b43506703609c0705c0c411c0f7ff0321800b84d09e150150440a20cbff8050ac0d4088090581981305b08dffc2f84c0a610c188040680203285affe12c2100300e164250020b0004007ff)
    | 169 => (156,0x4e09e0b82805705e0742880e0b0064187ff03c0dc2904401e23c2c8990340d018860ffe2280f87607018c2989508a09808049121ffc2d0071340b00d81706a234190880c2093ff82a1160881006f0ee1c41c83e0c81e42a7ff12c1cc2301404e0ec0888109410048884ffe1982d86a0101ec4d84d05a1580e00d031ffc1b04311c2601985f1121d43109404a123ff806056058460870460a41086e0e00f43c7ff0e404c1d08007e20c328690f41302a80cffe1084b85e0e824c2380502a2181406d079ffc0907f1041a02580b0821744900410a1b3ff87e0ce0282e0030d61f4048020f8004007ff)
    | 529 => (253,0x7ffffffffff869ffe223fffff0d415ffffff11203bff809ffe0603582d0b1fffffffffffffc457ff01ffffff8f9015fffff8cb033ffc367ff05c0d02c8b0fffffffffffffe2afff893fffffc458bafffffc08024ffe33fff8441f421405ffffffffffffff199ffc0d7ffffe07436fffffe14817fff06bffc2d0c316218ffffffffffffff8edffe27bfffff158083fffff1280ebff898ffe1c0460dd177fffffffffffffc08fff04bfffff83e1a1fffff8d608bffc7dfff10c15406016fffffffffffffe0cbff8a9fffffc66883fffffc0d850ffe187ff89c03c0e0377fffffffffffff0a7ffc187ffffe17c1b7ffffe1742dfff189ffc590e40c831bfffffffffffff874ffe2d3fffff1dc39bfffff13e19bff82affe32056890043fffffffffffffc4afff077fffff880133fffff8e10e3ffc46fff1bc1d85e079fffffffffffffe2dbff8bffffffc0904cfffffc1307cffe3c3ff8f407e3a068ffffffffffffff1afffc237ffffe2847e7ffffe1a043fff0adffc0680802e0b3fffffffffffff8f8ffe32bfffff0662bffffff15424bff8b9ffe08c67043109fffffffffffffc0e7ff0a3fffff8c20c5fffff8ec13bffc0ffff07225c378dcfffffffffffffe0f7ff8d5fffffc2a015fffffc188a8ffe20bff84f0c026c1bffffffffffffff0bdffc2e7ffffe38c62fffffe1cc59fff1cbffc3282918e23ffffffffffffff87fffe383fffff0ea1e3fffff16a2fbff84bffe1ec778f31cffffffffffffffc507ff0cffffff807057fffff8f7193ffc577ff1222e011042fffffffffffffe307ff8ebfffffc4b0dbfffffc1e0d4ffe053ff8a71021384d7fffffffffffff1c5ffc397ffffe0a0477ffffe1f86ffff0efffc5e84a0f43cbfffffffffffff806ffe3dbfffff16e107fffff1803abff8daffe34c098a609bfffffffffffffc13fff0fbfffff8491e3fffff8051ebffc207ff1d2364690a5fffffffffffffe123ff804fffffc6c0a4fffffc23803ffe28fff802144004007ff)
    | _ => (0,0)
  | 3, m => match m with
    | 8 => (2,0xfffffffffff003ffc007ff)
    | 11 => (5,0x1ffc017fffffffc01804003ffc007ff)
    | 13 => (3,0x7fffffffc017fffffffffffff003ffc007ff)
    | 16 => (4,0xfffffffffff007ffc017fffffffffffff003ffc007ff)
    | 23 => (11,0x1ffffffffffe027ff806fffffc02804fffffc0100affe023ff80300201c007ff)
    | 32 => (8,0xfffffffffff007ffc037fffffffffffff00bffc027fffffffffffff00fffc017fffffffffffff003ffc007ff)
    | 64 => (16,0xfffffffffff017ffc077fffffffffffff00bffc067fffffffffffff01fffc057fffffffffffff013ffc047fffffffffffff007ffc037fffffffffffff01bffc027fffffffffffff00fffc017fffffffffffff003ffc007ff)
    | 121 => (5,0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc027fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff007ffffffffffffffffffffffffffffffffffffffffffffffc017fffffffffffff003ffc007ff)
    | 169 => (39,0x7fffffffc08ffffffffffffff00fffc097ffffffffff820fffffffffffffe037ff824fffffffffff011fffffffffffffc09fff01fffffffffffe05ffffffffffffff819ffe087ffffffffffc137fffffffffffff03fffc067ffffffffff80efffffffffffffe097ff81efffffffffff03bfffffffffffffc027ff013ffffffffffe017fffffffffffff80affe06fffffffffffc0a7fffffffffffff021ffc037ffffffffff823fffffffffffffe05bff818fffffffffff017fffffffffffffc0e7ff007ffffffffffe06bfffffffffffff822ffe057ffffffffffc017fffffffffffff003ffc007ff)
    | 529 => (253,0x7ffffffffff8aeffe2dbfffff07832bfffff0882bfff8efffe0bc638b70b1fffffffffffffc67fff07bfffff8cb0fbfffff886175ffc2afff08a240718b0fffffffffffffe3c3ff8c1fffffc2e830fffffc640c5ffe2e3ff85b0b204805ffffffffffffff029ffc247ffffe3b0707ffffe034687ff03dffc3882207c18ffffffffffffff835ffe333fffff0fc24ffffff09e36fff881ffe21c7406a177fffffffffffffc2b7ff0a7fffff81008dfffff8911cdffc727ff13a2c44b016fffffffffffffe1dfff8d7fffffc4f8f6fffffc698f1ffe12bff8b30f4308377fffffffffffff131ffc2f7ffffe0c454fffffe0607e7ff15bffc648431dc31bfffffffffffff8b9ffe38bfffff180173fffff0b402bff813ffe37c0601d043fffffffffffffc6d7ff0d3fffff85201ffffff89c02bffc3b7ff1ea34824879fffffffffffffe3efff8edfffffc708bffffffc6f020ffe367ff80e1361d468ffffffffffffff03fffc3a7ffffe1cc397ffffe08c15fff07fffc120641420b3fffffffffffff840ffe3e3fffff00a097fffff0ca0dbff8a2ffe0e8168cd109fffffffffffffc30fff0fffffff8941abfffff8a7083ffc047ff0a03cc7c8dcfffffffffffffe20bff806fffffc13088fffffc7484cffe1afff8661780a01bffffffffffffff147ffc457ffffe2d41dfffffe0b82bfff19dffc3e0850a823ffffffffffffff8c4ffe047fffff08e3affffff0e018bff834ffe248270801cffffffffffffffc72fff12bfffff8d613dfffff8b20dbffc4bfff15005c56042fffffffffffffe027ff81cfffffc34051fffffc7a078ffe3ebff8be1ba3604d7fffffffffffff055ffc507ffffe3dc027ffffe0e441fff0c1ffc6a0a600e3cbfffffffffffff84bffe09ffffff1122d3fffff0f623bff8c3ffe3a83783309bfffffffffffffc367ff157fffff81b0cffffff8bd133ffc14fff0060e02f8a5fffffffffffffe237ff832fffffc5501afffffc010a4ffe233ff81900222c007ff)
    | _ => (0,0)
  | 11, m => match m with
    | 3 => (2,0x4007ff)
    | 4 => (2,0x3ffc007ff)
    | 8 => (2,0xfffffffffff003ffc007ff)
    | 9 => (6,0x3009ffc02802ffe004007ff)
    | 13 => (12,0x60020280400900a02c0180200801c007ff)
    | 16 => (4,0xfffffffffff003ffc017fffffffffffff007ffc007ff)
    | 23 => (22,0x2c0a803012040068120260440200c00203c0300800e0080281401c028007ff)
    | 27 => (18,0x24087ff00a023ff80d019ffc0780affe02c017ff00201bff803009ffc0880effe01c007ff)
    | 32 => (8,0xfffffffffff00bffc017fffffffffffff007ffc027fffffffffffff003ffc037fffffffffffff00fffc007ff)
    | 64 => (16,0xfffffffffff01bffc017fffffffffffff007ffc027fffffffffffff013ffc037fffffffffffff01fffc047fffffffffffff00bffc057fffffffffffff017ffc067fffffffffffff003ffc077fffffffffffff00fffc007ff)
    | 81 => (54,0x1b069ffc0b808ffe0c4187ff042073ff80b029ffc0982affe09c027ff06a083ff82b049ffc16822ffe0a4167ff01a07bff833015ffc0e802ffe0940c7ff0060a3ff81101dffc03812ffe024087ff00a06bff81f019ffc0782effe0bc137ff00201bff81502dffc11832ffe064007ff)
    | 169 => (156,0x4e0320e84004500a05c2582602013c367ff0fc0c40b08c11a1043b8030340d01b83cffe0482488e1300e43e83b0ae0382c01f019ffc210610d40204081d13603c0107c00e1e3ff8720f21180a02d0b217c3189200822c247ff00c244110200ea2541181b10c0a039818ffe0d80689a0580841a8830de1e82605b109ffc330250ec0e03487108e09c37070086153ff89607a1482201502202c3d8621280ac127ff054154170500ba134358330ac07009890ffe1683680a0b80244482f10e128200970c1ffc450851041a02882911e0fc1f0640fe0c3ff81e0021783a0990ca14c4983211019c007ff)
    | 529 => (506,0xfd23a5e49e9443324c0ae9f52c83f8dc8512a0700be920036418c21ac23dffcec98b0e21dcb81153c07dcce97a2805dc1d9a824c334d21e93982489f042ffe2ecfc9633566704889612e514c818226a0940308c03a0b8de898334340b07ff32e1b42d8e5390034a31311da698e20f301e178f6167164644af0a80c4213ff8791b65340f9f43067d8e5895378030589f316c5485b9362ca0a8d81ee345ffcaa94908a54c130ff1581ac1e9d209c1bcee90e17001cdd1391e02f8c00c6ffe0dcdb93711a1483d95c20a77cf409005a71cb301e2a2110869b638c448f27ff2260ac179c10fc7c40919f30e010691e53626f8bf0a1190384410d4148423ff9ef1324847d8aa2da3081f92f034450d199b038390f594c16a520ee036059ffc689070320d46b0e92e43646b8302ac584c28740944ece80890283a8e114affe6b4ba90b2d2408328282e61fc2319823e5bc661aa1161682e8da3e4550377ff11e78c018a325c76c6c01304e170ed0dd2b2490881d51bc0c4d01001cc633ff96b0ae3d4eb95a2ae620569c90e40884d9432f81d89296200a1b007078161ffc268c53ce444c30d307c51cb88880c8164969d43ac1d4f31d3264458051ceffe4a4998df0966c8278ee3c24644f0a602e45c1913c37e1c0d39f8048658797ff016684e897f3bc714cf0811822d0741cf2022285110f1e85ec6212c25005bff8e702a3245c8102821508d8691944a8c68eb1c40202f97829e6281d0ba269ffce18833767b41e0bd2086d4088e02d852c6a93a2d06a4011230ac50826058ffe294788b324e1a01c9b40aa6cc7b1ae2122fcc90ce1f22187b91c0a0760bb7ff30257cd28611286bc350ef2b6430f80c71527a81a04921432cf11582d426bff86339a274ca8c0256468c49032440e042893090650c998e13e2b8330fc371ffc9f84131e33c760a73940a4559380f410c3e8a01f438c0c0732e85b8470dcffe084578870124601188018614ca70bc00219c7c060066270238400f8080007ff)
    | _ => (0,0)
  | 13, m => match m with
    | 3 => (1,0x1ffc007ff)
    | 4 => (1,0xfffffc007ff)
    | 8 => (2,0xfffffc00ffffffffc007ff)
    | 9 => (3,0x7ff005fffff801fffffc007ff)
    | 11 => (10,0x140300300e02402002010004007ff)
    | 16 => (4,0xfffffc00ffffffffc017fffffffc01ffffffffc007ff)
    | 23 => (11,0x1ffffffffffe013ff80afffffc00803fffffc03802ffe01bff805012020007ff)
    | 27 => (9,0x1ffc047ffffe013fffff00dfffff805fffffc00fffffe00ffffff005fffff807fffffc007ff)
    | 32 => (8,0xfffffc02ffffffffc037fffffffc01ffffffffc027fffffffc00ffffffffc017fffffffc03ffffffffc007ff)
    | 64 => (16,0xfffffc06ffffffffc037fffffffc05ffffffffc067fffffffc04ffffffffc017fffffffc03ffffffffc047fffffffc02ffffffffc077fffffffc01ffffffffc027fffffffc00ffffffffc057fffffffc07ffffffffc007ff)
    | 81 => (27,0x7ff023fffff80dfffffc0c7ffffe017fffff027fffff815fffffc0a7ffffe067fffff025fffff808fffffc027ffffe03ffffff02ffffff80afffffc067ffffe02ffffff021fffff809fffffc0d7ffffe05bfffff00dfffff80efffffc00fffffe00ffffff005fffff807fffffc007ff)
    | 121 => (110,0x3700c0842183b0bc0a80900b015ffc168380ce0942784a0900e823814ffe08c3503f00e18c1b0660c40540f7ff0320b80b8570120880b01c0a20a3ff80f0c01741c81d01c0d02201f065ffc0282406a06c188680a41b02d83cffe1a42b00d0d61142a00204c0a4237ff0be0682984d0b21001004e0ca143ff8550980ac1786d0580f8040330b5ffc25810006044098180b80c000864ffe104210490c209c0200c0b00f4007ff)
    | 529 => (253,0x7ffffffffff804ffe02bfffff05a067fffff066113ff874ffe3842b04a085fffffffffffffc2e7ff0dbfffff85913bfffff8e301bffc3ffff0e61b035884fffffffffffffe2d3ff8d0fffffc42824fffffc4b0d3ffe22bff805104230637fffffffffffff01fffc1b7ffffe2c4547ffffe1244e7ff12bffc4a09815a02ffffffffffffff867ffe267fffff1ba0bffffff1f2197ff8a0ffe098570ce09bfffffffffffffc5ffff1f9fffff80c167fffff8ac05dffc55fff16a3107788ffffffffffffffe06bff862fffffc1c03afffffc2f8f4ffe2dbff8471b404c68ffffffffffffff0e5ffc62fffffe1905f7ffffe0485efff183ffc6b0f006805bfffffffffffff8caffe0affffff120117fffff18421bff8ccffe1a0048550b1fffffffffffffc12fff11dfffff8bc193fffff87509fffc6bfff1ee07c3b09afffffffffffffe1f7ff8f1fffffc74050fffffc14018ffe38bff88906a25c6e7fffffffffffff1abffc2bfffffe05c6a7ffffe3606f7ff1dbffc0d84b170087fffffffffffff830ffe2ebfffff08616ffffff11629fff8f8ffe2a8308d90c7fffffffffffffc447ff041fffff86f1bffffff83e0e1ffc037ff0781dc7d0a5fffffffffffffe383ff883fffffc4d866fffffc77039ffe047ff8cb11a07873ffffffffffffff077ffc737ffffe31c757ffffe284017ff039ffc2e8a307e0b3fffffffffffff893ffe133fffff1e61c7fffff0a8323ff827ffe3b05c8600ddfffffffffffffc75fff15ffffff8221ebfffff807123ffc197ff0fc33c408b0fffffffffffffe11bff815fffffc2707cfffffc5b85affe0f7ff8101ca288797fffffffffffff13dffc3c7ffffe1e801fffffe1a811fff091ffc4f8fb1860dffffffffffffff8f6ffe36ffffff14c21ffffff03a3a7ff853ffe0c40a0e40f3fffffffffffffc28fff083fffff8d201dfffff8cd165ffc2f7ff1800a8040bbfffffffffffffe2a7ff8a4fffffc00892fffffc4007bffe1a7ff8520800a4007ff)
    | _ => (0,0)
  | 23, m => match m with
    | 3 => (2,0x4007ff)
    | 4 => (2,0x3ffc007ff)
    | 8 => (2,0x3fffffffffffffc007ff)
    | 9 => (6,0x3005ffc00804ffe014007ff)
    | 11 => (1,0x1ffffffffffffffffffffffffc007ff)
    | 13 => (6,0x3ffe004017ffffffffff805009ffc007ff)
    | 16 => (2,0xffffffffffffffffffffff003fffffffffffffc007ff)
    | 27 => (18,0x24077ff002043ff81100dffc01802ffe034027ff016033ff80f011ffc0380affe014007ff)
    | 32 => (4,0xffffffffffffffffffffff003fffffffffffffc017ffffffffffffffffffffffff007fffffffffffffc007ff)
    | 64 => (8,0xffffffffffffffffffffff00bfffffffffffffc037ffffffffffffffffffffffff00ffffffffffffffc027ffffffffffffffffffffffff003fffffffffffffc017ffffffffffffffffffffffff007fffffffffffffc007ff)
    | 81 => (54,0x1b041ffc12822ffe0d4157ff04e09bff80d009ffc1781effe0cc167ff056073ff829025ffc04832ffe04c1a7ff04601bff815005ffc18816ffe074187ff042023ff81905dffc0b824ffe0b4077ff002043ff811031ffc01814ffe07c147ff016033ff80f035ffc0380affe014007ff)
    | 121 => (11,0x7ffffffffffffffffffffffff00bfffffffffffffffffffffffffff80afffffffffffffffffffffffffffc027ffffffffffffffffffffffffffe027fffffffffffffffffffffffffff007fffffffffffffffffffffffffff808fffffffffffffffffffffffffffc017ffffffffffffffffffffffffffe01ffffffffffffffffffffffffffff003fffffffffffffffffffffffffff806fffffffffffffffffffffffffffc007ff)
    | 169 => (6,0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffff00a013fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00200bffffffffffffffffffffffffffffffffffffffffffffffffffffffc007ff)
    | _ => (0,0)
  | _,_ => (0,0)

def candidates : Nat → Nat → List Nat
  | 3, m => match m with
    | 96 => [1,19,17,323,7,133,119,2261,5,95,85,1615,35,665,595,11305,25,475,425,8075,175,3325,2975,56525,13,247,221,4199,91,1729,1547,29393,65,1235,1105,20995,455,8645,7735,146965,325,6175,5525,104975,2275,43225,38675,734825,11,209,187,3553,77,1463,1309,24871,55,1045,935,17765,385,7315,6545,124355,275,5225,4675,88825,1925,36575,32725,621775,143,2717,2431,46189,1001,19019,17017,323323,715,13585,12155,230945,5005,95095,85085,1616615,3575,67925,60775,1154725,25025,475475,425425,8083075]
    | 192 => [1,29,19,551,17,493,323,9367,7,203,133,3857,119,3451,2261,65569,5,145,95,2755,85,2465,1615,46835,35,1015,665,19285,595,17255,11305,327845,25,725,475,13775,425,12325,8075,234175,175,5075,3325,96425,2975,86275,56525,1639225,13,377,247,7163,221,6409,4199,121771,91,2639,1729,50141,1547,44863,29393,852397,65,1885,1235,35815,1105,32045,20995,608855,455,13195,8645,250705,7735,224315,146965,4261985,325,9425,6175,179075,5525,160225,104975,3044275,2275,65975,43225,1253525,38675,1121575,734825,21309925,11,319,209,6061,187,5423,3553,103037,77,2233,1463,42427,1309,37961,24871,721259,55,1595,1045,30305,935,27115,17765,515185,385,11165,7315,212135,6545,189805,124355,3606295,275,7975,5225,151525,4675,135575,88825,2575925,1925,55825,36575,1060675,32725,949025,621775,18031475,143,4147,2717,78793,2431,70499,46189,1339481,1001,29029,19019,551551,17017,493493,323323,9376367,715,20735,13585,393965,12155,352495,230945,6697405,5005,145145,95095,2757755,85085,2467465,1616615,46881835,3575,103675,67925,1969825,60775,1762475,1154725,33487025,25025,725725,475475,13788775,425425,12337325,8083075,234409175]
    | 384 => [1,31,29,899,19,589,551,17081,17,527,493,15283,323,10013,9367,290377,7,217,203,6293,133,4123,3857,119567,119,3689,3451,106981,2261,70091,65569,2032639,5,155,145,4495,95,2945,2755,85405,85,2635,2465,76415,1615,50065,46835,1451885,35,1085,1015,31465,665,20615,19285,597835,595,18445,17255,534905,11305,350455,327845,10163195,25,775,725,22475,475,14725,13775,427025,425,13175,12325,382075,8075,250325,234175,7259425,175,5425,5075,157325,3325,103075,96425,2989175,2975,92225,86275,2674525,56525,1752275,1639225,50815975,13,403,377,11687,247,7657,7163,222053,221,6851,6409,198679,4199,130169,121771,3774901,91,2821,2639,81809,1729,53599,50141,1554371,1547,47957,44863,1390753,29393,911183,852397,26424307,65,2015,1885,58435,1235,38285,35815,1110265,1105,34255,32045,993395,20995,650845,608855,18874505,455,14105,13195,409045,8645,267995,250705,7771855,7735,239785,224315,6953765,146965,4555915,4261985,132121535,325,10075,9425,292175,6175,191425,179075,5551325,5525,171275,160225,4966975,104975,3254225,3044275,94372525,2275,70525,65975,2045225,43225,1339975,1253525,38859275,38675,1198925,1121575,34768825,734825,22779575,21309925,660607675,11,341,319,9889,209,6479,6061,187891,187,5797,5423,168113,3553,110143,103037,3194147,77,2387,2233,69223,1463,45353,42427,1315237,1309,40579,37961,1176791,24871,771001,721259,22359029,55,1705,1595,49445,1045,32395,30305,939455,935,28985,27115,840565,17765,550715,515185,15970735,385,11935,11165,346115,7315,226765,212135,6576185,6545,202895,189805,5883955,124355,3855005,3606295,111795145,275,8525,7975,247225,5225,161975,151525,4697275,4675,144925,135575,4202825,88825,2753575,2575925,79853675,1925,59675,55825,1730575,36575,1133825,1060675,32880925,32725,1014475,949025,29419775,621775,19275025,18031475,558975725,143,4433,4147,128557,2717,84227,78793,2442583,2431,75361,70499,2185469,46189,1431859,1339481,41523911,1001,31031,29029,899899,19019,589589,551551,17098081,17017,527527,493493,15298283,323323,10023013,9376367,290667377,715,22165,20735,642785,13585,421135,393965,12212915,12155,376805,352495,10927345,230945,7159295,6697405,207619555,5005,155155,145145,4499495,95095,2947945,2757755,85490405,85085,2637635,2467465,76491415,1616615,50115065,46881835,1453336885,3575,110825,103675,3213925,67925,2105675,1969825,61064575,60775,1884025,1762475,54636725,1154725,35796475,33487025,1038097775,25025,775775,725725,22497475,475475,14739725,13788775,427452025,425425,13188175,12337325,382457075,8083075,250575325,234409175,7266684425]
    | _ => []
  | 4, m => match m with
    | 16 => [1,17,7,119,5,85,35,595,13,221,91,1547,65,1105,455,7735]
    | 32 => [1,19,17,323,7,133,119,2261,5,95,85,1615,35,665,595,11305,13,247,221,4199,91,1729,1547,29393,65,1235,1105,20995,455,8645,7735,146965]
    | 48 => [1,19,17,323,7,133,119,2261,5,95,85,1615,35,665,595,11305,25,475,425,8075,175,3325,2975,56525,13,247,221,4199,91,1729,1547,29393,65,1235,1105,20995,455,8645,7735,146965,325,6175,5525,104975,2275,43225,38675,734825]
    | 96 => [1,29,19,551,17,493,323,9367,7,203,133,3857,119,3451,2261,65569,5,145,95,2755,85,2465,1615,46835,35,1015,665,19285,595,17255,11305,327845,25,725,475,13775,425,12325,8075,234175,175,5075,3325,96425,2975,86275,56525,1639225,13,377,247,7163,221,6409,4199,121771,91,2639,1729,50141,1547,44863,29393,852397,65,1885,1235,35815,1105,32045,20995,608855,455,13195,8645,250705,7735,224315,146965,4261985,325,9425,6175,179075,5525,160225,104975,3044275,2275,65975,43225,1253525,38675,1121575,734825,21309925]
    | 192 => [1,31,29,899,19,589,551,17081,17,527,493,15283,323,10013,9367,290377,7,217,203,6293,133,4123,3857,119567,119,3689,3451,106981,2261,70091,65569,2032639,5,155,145,4495,95,2945,2755,85405,85,2635,2465,76415,1615,50065,46835,1451885,35,1085,1015,31465,665,20615,19285,597835,595,18445,17255,534905,11305,350455,327845,10163195,25,775,725,22475,475,14725,13775,427025,425,13175,12325,382075,8075,250325,234175,7259425,175,5425,5075,157325,3325,103075,96425,2989175,2975,92225,86275,2674525,56525,1752275,1639225,50815975,13,403,377,11687,247,7657,7163,222053,221,6851,6409,198679,4199,130169,121771,3774901,91,2821,2639,81809,1729,53599,50141,1554371,1547,47957,44863,1390753,29393,911183,852397,26424307,65,2015,1885,58435,1235,38285,35815,1110265,1105,34255,32045,993395,20995,650845,608855,18874505,455,14105,13195,409045,8645,267995,250705,7771855,7735,239785,224315,6953765,146965,4555915,4261985,132121535,325,10075,9425,292175,6175,191425,179075,5551325,5525,171275,160225,4966975,104975,3254225,3044275,94372525,2275,70525,65975,2045225,43225,1339975,1253525,38859275,38675,1198925,1121575,34768825,734825,22779575,21309925,660607675]
    | _ => []
  | 5, m => match m with
    | 8 => [1,17,7,119,5,85,35,595]
    | 16 => [1,19,17,323,7,133,119,2261,5,95,85,1615,35,665,595,11305]
    | 24 => [1,19,17,323,7,133,119,2261,5,95,85,1615,35,665,595,11305,25,475,425,8075,175,3325,2975,56525]
    | 48 => [1,29,19,551,17,493,323,9367,7,203,133,3857,119,3451,2261,65569,5,145,95,2755,85,2465,1615,46835,35,1015,665,19285,595,17255,11305,327845,25,725,475,13775,425,12325,8075,234175,175,5075,3325,96425,2975,86275,56525,1639225]
    | 96 => [1,31,29,899,19,589,551,17081,17,527,493,15283,323,10013,9367,290377,7,217,203,6293,133,4123,3857,119567,119,3689,3451,106981,2261,70091,65569,2032639,5,155,145,4495,95,2945,2755,85405,85,2635,2465,76415,1615,50065,46835,1451885,35,1085,1015,31465,665,20615,19285,597835,595,18445,17255,534905,11305,350455,327845,10163195,25,775,725,22475,475,14725,13775,427025,425,13175,12325,382075,8075,250325,234175,7259425,175,5425,5075,157325,3325,103075,96425,2989175,2975,92225,86275,2674525,56525,1752275,1639225,50815975]
    | _ => []
  | _,_ => []

def actualMask (key : Nat) : Nat :=
  let delta := key % 32
  let r' := (key >>> 5) % 1024
  let m' := (key >>> 15) % 1024
  let r := (key >>> 25) % 1024
  let m := (key >>> 35) % 1024
  let p := (key >>> 45) % 32
  let size := (key >>> 50) % 512
  let stage := key >>> 59
  let (t,word) := getRank p m
  let (t',word') := getRank p m'
  let us := candidates stage size
  if us.length != size then 0 else
  if m' = 0 then
    rowBits (fun u => (rankClass t word ((r*u)%m)).isNone) us
  else
    let g := t.gcd t'
    rowBits (fun u =>
      match rankClass t word ((r*u)%m), rankClass t' word' ((r'*u)%m') with
      | some x, some y => (x+delta)%g != y%g
      | _, _ => false) us

def rowGood (i : Nat) : Bool :=
  let v := record maskDictionary i
  let key := v >>> maskDictionary.valueBits
  let data := v % 2^maskDictionary.valueBits
  maskPool[data]? == some (actualMask key)

def batch (lo n : Nat) : Bool := (List.range' lo n).all rowGood

def multiplier : Nat → Nat → Nat
  | 2, m => match m with
    | 9 => 5
    | 11 => 6
    | 13 => 7
    | 23 => 12
    | 27 => 14
    | 81 => 41
    | 121 => 61
    | 169 => 85
    | 529 => 265
    | _ => 0
  | 3, m => match m with
    | 8 => 3
    | 11 => 4
    | 13 => 9
    | 16 => 11
    | 23 => 8
    | 32 => 11
    | 64 => 43
    | 121 => 81
    | 169 => 113
    | 529 => 353
    | _ => 0
  | 11, m => match m with
    | 3 => 2
    | 4 => 3
    | 8 => 3
    | 9 => 5
    | 13 => 6
    | 16 => 3
    | 23 => 21
    | 27 => 5
    | 32 => 3
    | 64 => 35
    | 81 => 59
    | 169 => 123
    | 529 => 481
    | _ => 0
  | 13, m => match m with
    | 3 => 1
    | 4 => 1
    | 8 => 5
    | 9 => 7
    | 11 => 6
    | 16 => 5
    | 23 => 16
    | 27 => 25
    | 32 => 5
    | 64 => 5
    | 81 => 25
    | 121 => 28
    | 529 => 407
    | _ => 0
  | 23, m => match m with
    | 3 => 2
    | 4 => 3
    | 8 => 7
    | 9 => 2
    | 11 => 1
    | 13 => 4
    | 16 => 7
    | 27 => 20
    | 32 => 7
    | 64 => 39
    | 81 => 74
    | 121 => 100
    | 169 => 147
    | _ => 0
  | _,_ => 0

def certifiedRankFields : List (Nat × Nat) := [(2, 9),(2, 11),(2, 13),(2, 23),(2, 27),(2, 81),(2, 121),(2, 169),(2, 529),(3, 8),(3, 11),(3, 13),(3, 16),(3, 23),(3, 32),(3, 64),(3, 121),(3, 169),(3, 529),(11, 3),(11, 4),(11, 8),(11, 9),(11, 13),(11, 16),(11, 23),(11, 27),(11, 32),(11, 64),(11, 81),(11, 169),(11, 529),(13, 3),(13, 4),(13, 8),(13, 9),(13, 11),(13, 16),(13, 23),(13, 27),(13, 32),(13, 64),(13, 81),(13, 121),(13, 529),(23, 3),(23, 4),(23, 8),(23, 9),(23, 11),(23, 13),(23, 16),(23, 27),(23, 32),(23, 64),(23, 81),(23, 121),(23, 169)]
structure MaskQuery where
  stage : Nat
  size : Nat
  p : Nat
  m : Nat
  r : Nat
  m' : Nat
  r' : Nat
  phase : Nat
deriving DecidableEq

def decodeMask (key : Nat) : MaskQuery :=
  ⟨key >>> 59, (key >>> 50)%512, (key >>> 45)%32, (key >>> 35)%1024,
   (key >>> 25)%1024, (key >>> 15)%1024, (key >>> 5)%1024, key%32⟩

def MaskQuery.encode (q : MaskQuery) : Nat :=
  cofactorKey q.stage q.size q.p q.m q.r q.m' q.r' q.phase

def decodeNormal (key : Nat) : Nat × Nat × Nat :=
  (key/1048576,(key/1024)%1024,key%1024)

def normalLawGood (i : Nat) : Bool :=
  let row := record normalDictionary i
  let (p,m,b) := decodeNormal (row >>> normalDictionary.valueBits)
  let v := row % (2^normalDictionary.valueBits)
  b == ((multiplier p m)^(v%1024)*(v/1024))%m

def checkedNormal (p m b : Nat) : Option (Nat × Nat) :=
  let key := normalKey p m b
  if decodeNormal key = (p,m,b) ∧ (p,m) ∈ certifiedRankFields then
    (lookup normalDictionary key).map (fun v => (v/1024,v%1024))
  else none

def checkedFailure (stage n p m r m' r' phase : Nat) : Option Nat :=
  let q : MaskQuery := ⟨stage,n,p,m,r,m',r',phase⟩
  if decodeMask q.encode = q ∧ (candidates stage n).length = n then
    (lookup maskDictionary q.encode).bind fun j => maskPool[j]?
  else none

def packedOracle : Oracle :=
  ⟨candidates,getRank,multiplier,checkedNormal,checkedFailure⟩

theorem actualMask_specs (key : Nat) (q : MaskQuery) (tag : decodeMask key = q)
    (shape : (candidates q.stage q.size).length = q.size) :
    actualMask key = (if q.m' = 0 then rowBits (singleSpec packedOracle q.p q.m q.r)
      (candidates q.stage q.size) else rowBits (pairSpec packedOracle q.p q.m q.r
      q.m' q.r' q.phase) (candidates q.stage q.size)) := by
  subst q
  have length_eq : (candidates (key >>> 59) ((key >>> 50)%512)).length =
      (key >>> 50)%512 := shape
  cases ha : getRank ((key >>> 45)%32) ((key >>> 35)%1024) with
  | mk t word =>
    cases hb : getRank ((key >>> 45)%32) ((key >>> 15)%1024) with
    | mk t' word' =>
      simp only [decodeMask,actualMask,ha,hb,length_eq]
      unfold singleSpec pairSpec packedOracle
      simp [ha,hb]

def fieldGood (pm : Nat × Nat) : Bool :=
  let f := getRank pm.1 pm.2
  rowOK (multiplier pm.1 pm.2) pm.2 f.1 f.2

theorem checkedNormal_sound (fields : ∀ pm ∈ certifiedRankFields, fieldGood pm = true)
    (allRows : ∀ i < normalDictionary.count, normalLawGood i = true)
    (p m b r z : Nat) (hit : checkedNormal p m b = some (r,z)) :
    rowOK (multiplier p m) m (getRank p m).1 (getRank p m).2 = true ∧
    b = (multiplier p m)^z*r%m := by
  unfold checkedNormal at hit
  dsimp only at hit
  split at hit
  · rename_i dec
    cases hv : lookup normalDictionary (normalKey p m b) with
    | none => simp [hv] at hit
    | some v =>
      simp [hv] at hit
      obtain ⟨i,lt,tag,data⟩ := lookup_sound hv
      have ok := allRows i lt
      unfold normalLawGood at ok
      dsimp only at ok
      rw [tag,dec.1,data] at ok
      have law := fields (p,m) dec.2
      obtain ⟨hr,hz⟩ := hit
      exact ⟨law, by simpa only [← hr, ← hz] using beq_iff_eq.mp ok⟩
  · cases hit

theorem checkedFailure_sound (allRows : ∀ i < maskDictionary.count, rowGood i = true)
    (q : MaskQuery) (mask : Nat)
    (hit : checkedFailure q.stage q.size q.p q.m q.r q.m' q.r' q.phase = some mask) :
    mask = (if q.m' = 0 then rowBits (singleSpec packedOracle q.p q.m q.r)
      (candidates q.stage q.size) else rowBits (pairSpec packedOracle q.p q.m q.r
      q.m' q.r' q.phase) (candidates q.stage q.size)) := by
  unfold checkedFailure at hit
  dsimp only at hit
  split at hit
  · rename_i valid
    cases hv : lookup maskDictionary q.encode with
    | none => simp [hv] at hit
    | some j =>
      simp [hv] at hit
      obtain ⟨i,lt,tag,data⟩ := lookup_sound hv
      have ok := allRows i lt
      unfold rowGood at ok
      dsimp only at ok
      rw [tag,data] at ok
      have eq := beq_iff_eq.mp ok
      rw [hit] at eq
      exact (Option.some.inj eq).trans (actualMask_specs q.encode q valid.1 valid.2)
  · cases hit

theorem packedAuthentic (fields : ∀ pm ∈ certifiedRankFields, fieldGood pm = true)
    (norms : ∀ i < normalDictionary.count, normalLawGood i = true)
    (masks : ∀ i < maskDictionary.count, rowGood i = true) : Authentic packedOracle where
  normal := checkedNormal_sound fields norms
  single := by
    intro stage n p m r mask hit
    exact checkedFailure_sound masks ⟨stage,n,p,m,r,0,0,0⟩ mask hit
  pair := by
    intro stage n p m r m' r' phase mask pos hit
    have h := checkedFailure_sound masks ⟨stage,n,p,m,r,m',r',phase⟩ mask hit
    change mask = rowBits (pairSpec packedOracle p m r m' r' phase) (candidates stage n)
    simpa only [show ¬m'=0 by omega,if_false] using h
private def Span (f : Nat → Bool) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → f i = true

private theorem span_batch (f : Nat → Bool) (lo n : Nat)
    (h : (List.range' lo n).all f = true) : Span f lo (lo+n) := by
  intro i h1 h2
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨h1,h2⟩)

private theorem span_join {f : Nat → Bool} {lo mid hi : Nat}
    (left : Span f lo mid) (right : Span f mid hi) : Span f lo hi := by
  intro i h1 h2
  by_cases a : i<mid
  · exact left i h1 a
  · exact right i (Nat.le_of_not_gt a) h2

private def fieldAt (i : Nat) : Bool :=
  fieldGood (certifiedRankFields[i]?.getD (0,0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fieldAt_0 : Span fieldAt 0 8 :=
  span_batch fieldAt 0 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fieldAt_8 : Span fieldAt 8 9 :=
  span_batch fieldAt 8 1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fieldAt_9 : Span fieldAt 9 18 :=
  span_batch fieldAt 9 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fieldAt_18 : Span fieldAt 18 19 :=
  span_batch fieldAt 18 1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fieldAt_19 : Span fieldAt 19 31 :=
  span_batch fieldAt 19 12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fieldAt_31 : Span fieldAt 31 32 :=
  span_batch fieldAt 31 1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fieldAt_32 : Span fieldAt 32 44 :=
  span_batch fieldAt 32 12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fieldAt_44 : Span fieldAt 44 45 :=
  span_batch fieldAt 44 1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fieldAt_45 : Span fieldAt 45 57 :=
  span_batch fieldAt 45 12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fieldAt_57 : Span fieldAt 57 58 :=
  span_batch fieldAt 57 1 (by decide +kernel)
private theorem fieldAtAll : Span fieldAt 0 58 :=
  (span_join (span_join (span_join fieldAt_0 fieldAt_8) (span_join fieldAt_9 (span_join fieldAt_18 fieldAt_19))) (span_join (span_join fieldAt_31 fieldAt_32) (span_join fieldAt_44 (span_join fieldAt_45 fieldAt_57))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_0 : Span normalLawGood 0 48 :=
  span_batch normalLawGood 0 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_48 : Span normalLawGood 48 96 :=
  span_batch normalLawGood 48 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_96 : Span normalLawGood 96 144 :=
  span_batch normalLawGood 96 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_144 : Span normalLawGood 144 192 :=
  span_batch normalLawGood 144 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_192 : Span normalLawGood 192 240 :=
  span_batch normalLawGood 192 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_240 : Span normalLawGood 240 288 :=
  span_batch normalLawGood 240 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_288 : Span normalLawGood 288 336 :=
  span_batch normalLawGood 288 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_336 : Span normalLawGood 336 384 :=
  span_batch normalLawGood 336 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_384 : Span normalLawGood 384 432 :=
  span_batch normalLawGood 384 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_432 : Span normalLawGood 432 480 :=
  span_batch normalLawGood 432 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_480 : Span normalLawGood 480 528 :=
  span_batch normalLawGood 480 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_528 : Span normalLawGood 528 576 :=
  span_batch normalLawGood 528 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_576 : Span normalLawGood 576 624 :=
  span_batch normalLawGood 576 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_624 : Span normalLawGood 624 672 :=
  span_batch normalLawGood 624 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_672 : Span normalLawGood 672 720 :=
  span_batch normalLawGood 672 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_720 : Span normalLawGood 720 768 :=
  span_batch normalLawGood 720 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_768 : Span normalLawGood 768 816 :=
  span_batch normalLawGood 768 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_816 : Span normalLawGood 816 864 :=
  span_batch normalLawGood 816 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_864 : Span normalLawGood 864 912 :=
  span_batch normalLawGood 864 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_912 : Span normalLawGood 912 960 :=
  span_batch normalLawGood 912 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_960 : Span normalLawGood 960 1008 :=
  span_batch normalLawGood 960 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1008 : Span normalLawGood 1008 1056 :=
  span_batch normalLawGood 1008 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1056 : Span normalLawGood 1056 1104 :=
  span_batch normalLawGood 1056 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1104 : Span normalLawGood 1104 1152 :=
  span_batch normalLawGood 1104 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1152 : Span normalLawGood 1152 1200 :=
  span_batch normalLawGood 1152 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1200 : Span normalLawGood 1200 1248 :=
  span_batch normalLawGood 1200 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1248 : Span normalLawGood 1248 1296 :=
  span_batch normalLawGood 1248 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1296 : Span normalLawGood 1296 1344 :=
  span_batch normalLawGood 1296 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1344 : Span normalLawGood 1344 1392 :=
  span_batch normalLawGood 1344 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1392 : Span normalLawGood 1392 1440 :=
  span_batch normalLawGood 1392 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1440 : Span normalLawGood 1440 1488 :=
  span_batch normalLawGood 1440 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1488 : Span normalLawGood 1488 1536 :=
  span_batch normalLawGood 1488 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1536 : Span normalLawGood 1536 1584 :=
  span_batch normalLawGood 1536 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1584 : Span normalLawGood 1584 1632 :=
  span_batch normalLawGood 1584 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1632 : Span normalLawGood 1632 1680 :=
  span_batch normalLawGood 1632 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1680 : Span normalLawGood 1680 1728 :=
  span_batch normalLawGood 1680 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1728 : Span normalLawGood 1728 1776 :=
  span_batch normalLawGood 1728 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1776 : Span normalLawGood 1776 1824 :=
  span_batch normalLawGood 1776 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1824 : Span normalLawGood 1824 1872 :=
  span_batch normalLawGood 1824 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1872 : Span normalLawGood 1872 1920 :=
  span_batch normalLawGood 1872 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1920 : Span normalLawGood 1920 1968 :=
  span_batch normalLawGood 1920 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_1968 : Span normalLawGood 1968 2016 :=
  span_batch normalLawGood 1968 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2016 : Span normalLawGood 2016 2064 :=
  span_batch normalLawGood 2016 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2064 : Span normalLawGood 2064 2112 :=
  span_batch normalLawGood 2064 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2112 : Span normalLawGood 2112 2160 :=
  span_batch normalLawGood 2112 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2160 : Span normalLawGood 2160 2208 :=
  span_batch normalLawGood 2160 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2208 : Span normalLawGood 2208 2256 :=
  span_batch normalLawGood 2208 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2256 : Span normalLawGood 2256 2304 :=
  span_batch normalLawGood 2256 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2304 : Span normalLawGood 2304 2352 :=
  span_batch normalLawGood 2304 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2352 : Span normalLawGood 2352 2400 :=
  span_batch normalLawGood 2352 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2400 : Span normalLawGood 2400 2448 :=
  span_batch normalLawGood 2400 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2448 : Span normalLawGood 2448 2496 :=
  span_batch normalLawGood 2448 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2496 : Span normalLawGood 2496 2544 :=
  span_batch normalLawGood 2496 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2544 : Span normalLawGood 2544 2592 :=
  span_batch normalLawGood 2544 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2592 : Span normalLawGood 2592 2640 :=
  span_batch normalLawGood 2592 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2640 : Span normalLawGood 2640 2688 :=
  span_batch normalLawGood 2640 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2688 : Span normalLawGood 2688 2736 :=
  span_batch normalLawGood 2688 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2736 : Span normalLawGood 2736 2784 :=
  span_batch normalLawGood 2736 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2784 : Span normalLawGood 2784 2832 :=
  span_batch normalLawGood 2784 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2832 : Span normalLawGood 2832 2880 :=
  span_batch normalLawGood 2832 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2880 : Span normalLawGood 2880 2928 :=
  span_batch normalLawGood 2880 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2928 : Span normalLawGood 2928 2976 :=
  span_batch normalLawGood 2928 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_2976 : Span normalLawGood 2976 3024 :=
  span_batch normalLawGood 2976 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_3024 : Span normalLawGood 3024 3072 :=
  span_batch normalLawGood 3024 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_3072 : Span normalLawGood 3072 3120 :=
  span_batch normalLawGood 3072 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_3120 : Span normalLawGood 3120 3168 :=
  span_batch normalLawGood 3120 48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normalLawGood_3168 : Span normalLawGood 3168 3214 :=
  span_batch normalLawGood 3168 46 (by decide +kernel)
private theorem normalLawGoodAll : Span normalLawGood 0 3214 :=
  (span_join (span_join (span_join (span_join (span_join (span_join normalLawGood_0 normalLawGood_48) (span_join normalLawGood_96 normalLawGood_144)) (span_join (span_join normalLawGood_192 normalLawGood_240) (span_join normalLawGood_288 normalLawGood_336))) (span_join (span_join (span_join normalLawGood_384 normalLawGood_432) (span_join normalLawGood_480 normalLawGood_528)) (span_join (span_join normalLawGood_576 normalLawGood_624) (span_join normalLawGood_672 normalLawGood_720)))) (span_join (span_join (span_join (span_join normalLawGood_768 normalLawGood_816) (span_join normalLawGood_864 normalLawGood_912)) (span_join (span_join normalLawGood_960 normalLawGood_1008) (span_join normalLawGood_1056 normalLawGood_1104))) (span_join (span_join (span_join normalLawGood_1152 normalLawGood_1200) (span_join normalLawGood_1248 normalLawGood_1296)) (span_join (span_join normalLawGood_1344 normalLawGood_1392) (span_join normalLawGood_1440 (span_join normalLawGood_1488 normalLawGood_1536)))))) (span_join (span_join (span_join (span_join (span_join normalLawGood_1584 normalLawGood_1632) (span_join normalLawGood_1680 normalLawGood_1728)) (span_join (span_join normalLawGood_1776 normalLawGood_1824) (span_join normalLawGood_1872 normalLawGood_1920))) (span_join (span_join (span_join normalLawGood_1968 normalLawGood_2016) (span_join normalLawGood_2064 normalLawGood_2112)) (span_join (span_join normalLawGood_2160 normalLawGood_2208) (span_join normalLawGood_2256 (span_join normalLawGood_2304 normalLawGood_2352))))) (span_join (span_join (span_join (span_join normalLawGood_2400 normalLawGood_2448) (span_join normalLawGood_2496 normalLawGood_2544)) (span_join (span_join normalLawGood_2592 normalLawGood_2640) (span_join normalLawGood_2688 normalLawGood_2736))) (span_join (span_join (span_join normalLawGood_2784 normalLawGood_2832) (span_join normalLawGood_2880 normalLawGood_2928)) (span_join (span_join normalLawGood_2976 normalLawGood_3024) (span_join normalLawGood_3072 (span_join normalLawGood_3120 normalLawGood_3168)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_0 : Span rowGood 0 9 :=
  span_batch rowGood 0 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_9 : Span rowGood 9 19 :=
  span_batch rowGood 9 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_19 : Span rowGood 19 29 :=
  span_batch rowGood 19 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_29 : Span rowGood 29 36 :=
  span_batch rowGood 29 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_36 : Span rowGood 36 44 :=
  span_batch rowGood 36 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_44 : Span rowGood 44 47 :=
  span_batch rowGood 44 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_47 : Span rowGood 47 56 :=
  span_batch rowGood 47 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_56 : Span rowGood 56 66 :=
  span_batch rowGood 56 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_66 : Span rowGood 66 74 :=
  span_batch rowGood 66 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_74 : Span rowGood 74 82 :=
  span_batch rowGood 74 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_82 : Span rowGood 82 94 :=
  span_batch rowGood 82 12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_94 : Span rowGood 94 103 :=
  span_batch rowGood 94 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_103 : Span rowGood 103 106 :=
  span_batch rowGood 103 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_106 : Span rowGood 106 115 :=
  span_batch rowGood 106 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_115 : Span rowGood 115 125 :=
  span_batch rowGood 115 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_125 : Span rowGood 125 134 :=
  span_batch rowGood 125 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_134 : Span rowGood 134 143 :=
  span_batch rowGood 134 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_143 : Span rowGood 143 156 :=
  span_batch rowGood 143 13 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_156 : Span rowGood 156 161 :=
  span_batch rowGood 156 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_161 : Span rowGood 161 172 :=
  span_batch rowGood 161 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_172 : Span rowGood 172 180 :=
  span_batch rowGood 172 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_180 : Span rowGood 180 183 :=
  span_batch rowGood 180 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_183 : Span rowGood 183 192 :=
  span_batch rowGood 183 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_192 : Span rowGood 192 204 :=
  span_batch rowGood 192 12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_204 : Span rowGood 204 215 :=
  span_batch rowGood 204 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_215 : Span rowGood 215 228 :=
  span_batch rowGood 215 13 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_228 : Span rowGood 228 239 :=
  span_batch rowGood 228 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_239 : Span rowGood 239 250 :=
  span_batch rowGood 239 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_250 : Span rowGood 250 258 :=
  span_batch rowGood 250 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_258 : Span rowGood 258 262 :=
  span_batch rowGood 258 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_262 : Span rowGood 262 272 :=
  span_batch rowGood 262 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_272 : Span rowGood 272 278 :=
  span_batch rowGood 272 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_278 : Span rowGood 278 284 :=
  span_batch rowGood 278 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_284 : Span rowGood 284 290 :=
  span_batch rowGood 284 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_290 : Span rowGood 290 298 :=
  span_batch rowGood 290 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_298 : Span rowGood 298 308 :=
  span_batch rowGood 298 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_308 : Span rowGood 308 315 :=
  span_batch rowGood 308 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_315 : Span rowGood 315 321 :=
  span_batch rowGood 315 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_321 : Span rowGood 321 327 :=
  span_batch rowGood 321 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_327 : Span rowGood 327 334 :=
  span_batch rowGood 327 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_334 : Span rowGood 334 341 :=
  span_batch rowGood 334 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_341 : Span rowGood 341 343 :=
  span_batch rowGood 341 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_343 : Span rowGood 343 351 :=
  span_batch rowGood 343 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_351 : Span rowGood 351 358 :=
  span_batch rowGood 351 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_358 : Span rowGood 358 361 :=
  span_batch rowGood 358 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_361 : Span rowGood 361 362 :=
  span_batch rowGood 361 1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_362 : Span rowGood 362 366 :=
  span_batch rowGood 362 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_366 : Span rowGood 366 370 :=
  span_batch rowGood 366 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_370 : Span rowGood 370 376 :=
  span_batch rowGood 370 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_376 : Span rowGood 376 383 :=
  span_batch rowGood 376 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_383 : Span rowGood 383 386 :=
  span_batch rowGood 383 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_386 : Span rowGood 386 394 :=
  span_batch rowGood 386 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_394 : Span rowGood 394 403 :=
  span_batch rowGood 394 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_403 : Span rowGood 403 409 :=
  span_batch rowGood 403 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_409 : Span rowGood 409 412 :=
  span_batch rowGood 409 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_412 : Span rowGood 412 416 :=
  span_batch rowGood 412 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_416 : Span rowGood 416 420 :=
  span_batch rowGood 416 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_420 : Span rowGood 420 426 :=
  span_batch rowGood 420 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_426 : Span rowGood 426 429 :=
  span_batch rowGood 426 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_429 : Span rowGood 429 431 :=
  span_batch rowGood 429 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_431 : Span rowGood 431 435 :=
  span_batch rowGood 431 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_435 : Span rowGood 435 441 :=
  span_batch rowGood 435 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_441 : Span rowGood 441 448 :=
  span_batch rowGood 441 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_448 : Span rowGood 448 452 :=
  span_batch rowGood 448 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_452 : Span rowGood 452 454 :=
  span_batch rowGood 452 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_454 : Span rowGood 454 458 :=
  span_batch rowGood 454 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_458 : Span rowGood 458 467 :=
  span_batch rowGood 458 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_467 : Span rowGood 467 471 :=
  span_batch rowGood 467 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_471 : Span rowGood 471 482 :=
  span_batch rowGood 471 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_482 : Span rowGood 482 493 :=
  span_batch rowGood 482 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_493 : Span rowGood 493 504 :=
  span_batch rowGood 493 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_504 : Span rowGood 504 516 :=
  span_batch rowGood 504 12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_516 : Span rowGood 516 524 :=
  span_batch rowGood 516 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_524 : Span rowGood 524 537 :=
  span_batch rowGood 524 13 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_537 : Span rowGood 537 543 :=
  span_batch rowGood 537 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_543 : Span rowGood 543 554 :=
  span_batch rowGood 543 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_554 : Span rowGood 554 556 :=
  span_batch rowGood 554 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_556 : Span rowGood 556 563 :=
  span_batch rowGood 556 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_563 : Span rowGood 563 567 :=
  span_batch rowGood 563 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_567 : Span rowGood 567 574 :=
  span_batch rowGood 567 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_574 : Span rowGood 574 581 :=
  span_batch rowGood 574 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_581 : Span rowGood 581 592 :=
  span_batch rowGood 581 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_592 : Span rowGood 592 597 :=
  span_batch rowGood 592 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_597 : Span rowGood 597 605 :=
  span_batch rowGood 597 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_605 : Span rowGood 605 607 :=
  span_batch rowGood 605 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_607 : Span rowGood 607 613 :=
  span_batch rowGood 607 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_613 : Span rowGood 613 626 :=
  span_batch rowGood 613 13 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_626 : Span rowGood 626 628 :=
  span_batch rowGood 626 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_628 : Span rowGood 628 635 :=
  span_batch rowGood 628 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_635 : Span rowGood 635 643 :=
  span_batch rowGood 635 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_643 : Span rowGood 643 652 :=
  span_batch rowGood 643 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_652 : Span rowGood 652 659 :=
  span_batch rowGood 652 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_659 : Span rowGood 659 669 :=
  span_batch rowGood 659 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_669 : Span rowGood 669 676 :=
  span_batch rowGood 669 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_676 : Span rowGood 676 684 :=
  span_batch rowGood 676 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_684 : Span rowGood 684 693 :=
  span_batch rowGood 684 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_693 : Span rowGood 693 701 :=
  span_batch rowGood 693 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_701 : Span rowGood 701 707 :=
  span_batch rowGood 701 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_707 : Span rowGood 707 710 :=
  span_batch rowGood 707 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_710 : Span rowGood 710 722 :=
  span_batch rowGood 710 12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_722 : Span rowGood 722 727 :=
  span_batch rowGood 722 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_727 : Span rowGood 727 731 :=
  span_batch rowGood 727 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_731 : Span rowGood 731 741 :=
  span_batch rowGood 731 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_741 : Span rowGood 741 747 :=
  span_batch rowGood 741 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_747 : Span rowGood 747 750 :=
  span_batch rowGood 747 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_750 : Span rowGood 750 755 :=
  span_batch rowGood 750 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_755 : Span rowGood 755 766 :=
  span_batch rowGood 755 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_766 : Span rowGood 766 771 :=
  span_batch rowGood 766 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_771 : Span rowGood 771 780 :=
  span_batch rowGood 771 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_780 : Span rowGood 780 787 :=
  span_batch rowGood 780 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_787 : Span rowGood 787 789 :=
  span_batch rowGood 787 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_789 : Span rowGood 789 792 :=
  span_batch rowGood 789 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_792 : Span rowGood 792 800 :=
  span_batch rowGood 792 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_800 : Span rowGood 800 810 :=
  span_batch rowGood 800 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_810 : Span rowGood 810 815 :=
  span_batch rowGood 810 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_815 : Span rowGood 815 819 :=
  span_batch rowGood 815 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_819 : Span rowGood 819 826 :=
  span_batch rowGood 819 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_826 : Span rowGood 826 837 :=
  span_batch rowGood 826 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_837 : Span rowGood 837 843 :=
  span_batch rowGood 837 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_843 : Span rowGood 843 845 :=
  span_batch rowGood 843 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_845 : Span rowGood 845 853 :=
  span_batch rowGood 845 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_853 : Span rowGood 853 863 :=
  span_batch rowGood 853 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_863 : Span rowGood 863 874 :=
  span_batch rowGood 863 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_874 : Span rowGood 874 885 :=
  span_batch rowGood 874 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_885 : Span rowGood 885 891 :=
  span_batch rowGood 885 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_891 : Span rowGood 891 896 :=
  span_batch rowGood 891 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_896 : Span rowGood 896 903 :=
  span_batch rowGood 896 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_903 : Span rowGood 903 910 :=
  span_batch rowGood 903 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_910 : Span rowGood 910 918 :=
  span_batch rowGood 910 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_918 : Span rowGood 918 923 :=
  span_batch rowGood 918 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_923 : Span rowGood 923 926 :=
  span_batch rowGood 923 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_926 : Span rowGood 926 930 :=
  span_batch rowGood 926 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_930 : Span rowGood 930 934 :=
  span_batch rowGood 930 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_934 : Span rowGood 934 941 :=
  span_batch rowGood 934 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_941 : Span rowGood 941 950 :=
  span_batch rowGood 941 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_950 : Span rowGood 950 953 :=
  span_batch rowGood 950 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_953 : Span rowGood 953 959 :=
  span_batch rowGood 953 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_959 : Span rowGood 959 970 :=
  span_batch rowGood 959 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_970 : Span rowGood 970 972 :=
  span_batch rowGood 970 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_972 : Span rowGood 972 975 :=
  span_batch rowGood 972 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_975 : Span rowGood 975 989 :=
  span_batch rowGood 975 14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_989 : Span rowGood 989 999 :=
  span_batch rowGood 989 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_999 : Span rowGood 999 1004 :=
  span_batch rowGood 999 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1004 : Span rowGood 1004 1007 :=
  span_batch rowGood 1004 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1007 : Span rowGood 1007 1021 :=
  span_batch rowGood 1007 14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1021 : Span rowGood 1021 1033 :=
  span_batch rowGood 1021 12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1033 : Span rowGood 1033 1036 :=
  span_batch rowGood 1033 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1036 : Span rowGood 1036 1042 :=
  span_batch rowGood 1036 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1042 : Span rowGood 1042 1048 :=
  span_batch rowGood 1042 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1048 : Span rowGood 1048 1053 :=
  span_batch rowGood 1048 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1053 : Span rowGood 1053 1061 :=
  span_batch rowGood 1053 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1061 : Span rowGood 1061 1063 :=
  span_batch rowGood 1061 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1063 : Span rowGood 1063 1070 :=
  span_batch rowGood 1063 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1070 : Span rowGood 1070 1078 :=
  span_batch rowGood 1070 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1078 : Span rowGood 1078 1086 :=
  span_batch rowGood 1078 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1086 : Span rowGood 1086 1089 :=
  span_batch rowGood 1086 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1089 : Span rowGood 1089 1092 :=
  span_batch rowGood 1089 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1092 : Span rowGood 1092 1099 :=
  span_batch rowGood 1092 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1099 : Span rowGood 1099 1107 :=
  span_batch rowGood 1099 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1107 : Span rowGood 1107 1115 :=
  span_batch rowGood 1107 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1115 : Span rowGood 1115 1120 :=
  span_batch rowGood 1115 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1120 : Span rowGood 1120 1131 :=
  span_batch rowGood 1120 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1131 : Span rowGood 1131 1140 :=
  span_batch rowGood 1131 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1140 : Span rowGood 1140 1148 :=
  span_batch rowGood 1140 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1148 : Span rowGood 1148 1155 :=
  span_batch rowGood 1148 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1155 : Span rowGood 1155 1159 :=
  span_batch rowGood 1155 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1159 : Span rowGood 1159 1164 :=
  span_batch rowGood 1159 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1164 : Span rowGood 1164 1173 :=
  span_batch rowGood 1164 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1173 : Span rowGood 1173 1179 :=
  span_batch rowGood 1173 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1179 : Span rowGood 1179 1190 :=
  span_batch rowGood 1179 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1190 : Span rowGood 1190 1195 :=
  span_batch rowGood 1190 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1195 : Span rowGood 1195 1197 :=
  span_batch rowGood 1195 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1197 : Span rowGood 1197 1200 :=
  span_batch rowGood 1197 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1200 : Span rowGood 1200 1212 :=
  span_batch rowGood 1200 12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1212 : Span rowGood 1212 1221 :=
  span_batch rowGood 1212 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1221 : Span rowGood 1221 1227 :=
  span_batch rowGood 1221 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1227 : Span rowGood 1227 1237 :=
  span_batch rowGood 1227 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1237 : Span rowGood 1237 1244 :=
  span_batch rowGood 1237 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1244 : Span rowGood 1244 1251 :=
  span_batch rowGood 1244 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1251 : Span rowGood 1251 1253 :=
  span_batch rowGood 1251 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1253 : Span rowGood 1253 1258 :=
  span_batch rowGood 1253 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1258 : Span rowGood 1258 1267 :=
  span_batch rowGood 1258 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1267 : Span rowGood 1267 1279 :=
  span_batch rowGood 1267 12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1279 : Span rowGood 1279 1282 :=
  span_batch rowGood 1279 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1282 : Span rowGood 1282 1284 :=
  span_batch rowGood 1282 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1284 : Span rowGood 1284 1292 :=
  span_batch rowGood 1284 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1292 : Span rowGood 1292 1297 :=
  span_batch rowGood 1292 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1297 : Span rowGood 1297 1303 :=
  span_batch rowGood 1297 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1303 : Span rowGood 1303 1313 :=
  span_batch rowGood 1303 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1313 : Span rowGood 1313 1327 :=
  span_batch rowGood 1313 14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1327 : Span rowGood 1327 1333 :=
  span_batch rowGood 1327 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1333 : Span rowGood 1333 1345 :=
  span_batch rowGood 1333 12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1345 : Span rowGood 1345 1356 :=
  span_batch rowGood 1345 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1356 : Span rowGood 1356 1359 :=
  span_batch rowGood 1356 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1359 : Span rowGood 1359 1361 :=
  span_batch rowGood 1359 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1361 : Span rowGood 1361 1370 :=
  span_batch rowGood 1361 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1370 : Span rowGood 1370 1376 :=
  span_batch rowGood 1370 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1376 : Span rowGood 1376 1378 :=
  span_batch rowGood 1376 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1378 : Span rowGood 1378 1386 :=
  span_batch rowGood 1378 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1386 : Span rowGood 1386 1392 :=
  span_batch rowGood 1386 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1392 : Span rowGood 1392 1395 :=
  span_batch rowGood 1392 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1395 : Span rowGood 1395 1398 :=
  span_batch rowGood 1395 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1398 : Span rowGood 1398 1402 :=
  span_batch rowGood 1398 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1402 : Span rowGood 1402 1405 :=
  span_batch rowGood 1402 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1405 : Span rowGood 1405 1411 :=
  span_batch rowGood 1405 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1411 : Span rowGood 1411 1422 :=
  span_batch rowGood 1411 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1422 : Span rowGood 1422 1431 :=
  span_batch rowGood 1422 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1431 : Span rowGood 1431 1434 :=
  span_batch rowGood 1431 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1434 : Span rowGood 1434 1444 :=
  span_batch rowGood 1434 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1444 : Span rowGood 1444 1448 :=
  span_batch rowGood 1444 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1448 : Span rowGood 1448 1454 :=
  span_batch rowGood 1448 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1454 : Span rowGood 1454 1460 :=
  span_batch rowGood 1454 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1460 : Span rowGood 1460 1470 :=
  span_batch rowGood 1460 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1470 : Span rowGood 1470 1476 :=
  span_batch rowGood 1470 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1476 : Span rowGood 1476 1479 :=
  span_batch rowGood 1476 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1479 : Span rowGood 1479 1484 :=
  span_batch rowGood 1479 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1484 : Span rowGood 1484 1494 :=
  span_batch rowGood 1484 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1494 : Span rowGood 1494 1500 :=
  span_batch rowGood 1494 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1500 : Span rowGood 1500 1507 :=
  span_batch rowGood 1500 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1507 : Span rowGood 1507 1517 :=
  span_batch rowGood 1507 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1517 : Span rowGood 1517 1520 :=
  span_batch rowGood 1517 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1520 : Span rowGood 1520 1528 :=
  span_batch rowGood 1520 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1528 : Span rowGood 1528 1538 :=
  span_batch rowGood 1528 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1538 : Span rowGood 1538 1547 :=
  span_batch rowGood 1538 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1547 : Span rowGood 1547 1548 :=
  span_batch rowGood 1547 1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1548 : Span rowGood 1548 1551 :=
  span_batch rowGood 1548 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1551 : Span rowGood 1551 1555 :=
  span_batch rowGood 1551 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1555 : Span rowGood 1555 1561 :=
  span_batch rowGood 1555 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1561 : Span rowGood 1561 1569 :=
  span_batch rowGood 1561 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1569 : Span rowGood 1569 1578 :=
  span_batch rowGood 1569 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1578 : Span rowGood 1578 1581 :=
  span_batch rowGood 1578 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1581 : Span rowGood 1581 1585 :=
  span_batch rowGood 1581 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1585 : Span rowGood 1585 1594 :=
  span_batch rowGood 1585 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1594 : Span rowGood 1594 1596 :=
  span_batch rowGood 1594 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1596 : Span rowGood 1596 1599 :=
  span_batch rowGood 1596 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1599 : Span rowGood 1599 1610 :=
  span_batch rowGood 1599 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1610 : Span rowGood 1610 1617 :=
  span_batch rowGood 1610 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1617 : Span rowGood 1617 1623 :=
  span_batch rowGood 1617 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1623 : Span rowGood 1623 1628 :=
  span_batch rowGood 1623 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1628 : Span rowGood 1628 1638 :=
  span_batch rowGood 1628 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1638 : Span rowGood 1638 1643 :=
  span_batch rowGood 1638 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1643 : Span rowGood 1643 1646 :=
  span_batch rowGood 1643 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1646 : Span rowGood 1646 1652 :=
  span_batch rowGood 1646 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1652 : Span rowGood 1652 1660 :=
  span_batch rowGood 1652 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1660 : Span rowGood 1660 1667 :=
  span_batch rowGood 1660 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1667 : Span rowGood 1667 1669 :=
  span_batch rowGood 1667 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1669 : Span rowGood 1669 1678 :=
  span_batch rowGood 1669 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1678 : Span rowGood 1678 1682 :=
  span_batch rowGood 1678 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1682 : Span rowGood 1682 1685 :=
  span_batch rowGood 1682 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1685 : Span rowGood 1685 1695 :=
  span_batch rowGood 1685 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1695 : Span rowGood 1695 1703 :=
  span_batch rowGood 1695 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1703 : Span rowGood 1703 1707 :=
  span_batch rowGood 1703 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1707 : Span rowGood 1707 1716 :=
  span_batch rowGood 1707 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1716 : Span rowGood 1716 1723 :=
  span_batch rowGood 1716 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1723 : Span rowGood 1723 1733 :=
  span_batch rowGood 1723 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1733 : Span rowGood 1733 1738 :=
  span_batch rowGood 1733 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1738 : Span rowGood 1738 1739 :=
  span_batch rowGood 1738 1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1739 : Span rowGood 1739 1743 :=
  span_batch rowGood 1739 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1743 : Span rowGood 1743 1750 :=
  span_batch rowGood 1743 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1750 : Span rowGood 1750 1760 :=
  span_batch rowGood 1750 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1760 : Span rowGood 1760 1769 :=
  span_batch rowGood 1760 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1769 : Span rowGood 1769 1779 :=
  span_batch rowGood 1769 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1779 : Span rowGood 1779 1786 :=
  span_batch rowGood 1779 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1786 : Span rowGood 1786 1793 :=
  span_batch rowGood 1786 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1793 : Span rowGood 1793 1795 :=
  span_batch rowGood 1793 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1795 : Span rowGood 1795 1802 :=
  span_batch rowGood 1795 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1802 : Span rowGood 1802 1812 :=
  span_batch rowGood 1802 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1812 : Span rowGood 1812 1814 :=
  span_batch rowGood 1812 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1814 : Span rowGood 1814 1819 :=
  span_batch rowGood 1814 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1819 : Span rowGood 1819 1827 :=
  span_batch rowGood 1819 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1827 : Span rowGood 1827 1831 :=
  span_batch rowGood 1827 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1831 : Span rowGood 1831 1842 :=
  span_batch rowGood 1831 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1842 : Span rowGood 1842 1855 :=
  span_batch rowGood 1842 13 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1855 : Span rowGood 1855 1860 :=
  span_batch rowGood 1855 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1860 : Span rowGood 1860 1866 :=
  span_batch rowGood 1860 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1866 : Span rowGood 1866 1872 :=
  span_batch rowGood 1866 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1872 : Span rowGood 1872 1883 :=
  span_batch rowGood 1872 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1883 : Span rowGood 1883 1894 :=
  span_batch rowGood 1883 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1894 : Span rowGood 1894 1905 :=
  span_batch rowGood 1894 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1905 : Span rowGood 1905 1912 :=
  span_batch rowGood 1905 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1912 : Span rowGood 1912 1922 :=
  span_batch rowGood 1912 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1922 : Span rowGood 1922 1929 :=
  span_batch rowGood 1922 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1929 : Span rowGood 1929 1932 :=
  span_batch rowGood 1929 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1932 : Span rowGood 1932 1942 :=
  span_batch rowGood 1932 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1942 : Span rowGood 1942 1953 :=
  span_batch rowGood 1942 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1953 : Span rowGood 1953 1959 :=
  span_batch rowGood 1953 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1959 : Span rowGood 1959 1965 :=
  span_batch rowGood 1959 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1965 : Span rowGood 1965 1974 :=
  span_batch rowGood 1965 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1974 : Span rowGood 1974 1983 :=
  span_batch rowGood 1974 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1983 : Span rowGood 1983 1987 :=
  span_batch rowGood 1983 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1987 : Span rowGood 1987 1991 :=
  span_batch rowGood 1987 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1991 : Span rowGood 1991 1998 :=
  span_batch rowGood 1991 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_1998 : Span rowGood 1998 2006 :=
  span_batch rowGood 1998 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2006 : Span rowGood 2006 2013 :=
  span_batch rowGood 2006 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2013 : Span rowGood 2013 2021 :=
  span_batch rowGood 2013 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2021 : Span rowGood 2021 2028 :=
  span_batch rowGood 2021 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2028 : Span rowGood 2028 2032 :=
  span_batch rowGood 2028 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2032 : Span rowGood 2032 2038 :=
  span_batch rowGood 2032 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2038 : Span rowGood 2038 2047 :=
  span_batch rowGood 2038 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2047 : Span rowGood 2047 2056 :=
  span_batch rowGood 2047 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2056 : Span rowGood 2056 2062 :=
  span_batch rowGood 2056 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2062 : Span rowGood 2062 2066 :=
  span_batch rowGood 2062 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2066 : Span rowGood 2066 2070 :=
  span_batch rowGood 2066 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2070 : Span rowGood 2070 2074 :=
  span_batch rowGood 2070 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2074 : Span rowGood 2074 2080 :=
  span_batch rowGood 2074 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2080 : Span rowGood 2080 2081 :=
  span_batch rowGood 2080 1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2081 : Span rowGood 2081 2089 :=
  span_batch rowGood 2081 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2089 : Span rowGood 2089 2094 :=
  span_batch rowGood 2089 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2094 : Span rowGood 2094 2100 :=
  span_batch rowGood 2094 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2100 : Span rowGood 2100 2107 :=
  span_batch rowGood 2100 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2107 : Span rowGood 2107 2114 :=
  span_batch rowGood 2107 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2114 : Span rowGood 2114 2120 :=
  span_batch rowGood 2114 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2120 : Span rowGood 2120 2122 :=
  span_batch rowGood 2120 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2122 : Span rowGood 2122 2129 :=
  span_batch rowGood 2122 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2129 : Span rowGood 2129 2136 :=
  span_batch rowGood 2129 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2136 : Span rowGood 2136 2140 :=
  span_batch rowGood 2136 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2140 : Span rowGood 2140 2144 :=
  span_batch rowGood 2140 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2144 : Span rowGood 2144 2147 :=
  span_batch rowGood 2144 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2147 : Span rowGood 2147 2153 :=
  span_batch rowGood 2147 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2153 : Span rowGood 2153 2158 :=
  span_batch rowGood 2153 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2158 : Span rowGood 2158 2163 :=
  span_batch rowGood 2158 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2163 : Span rowGood 2163 2172 :=
  span_batch rowGood 2163 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2172 : Span rowGood 2172 2188 :=
  span_batch rowGood 2172 16 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2188 : Span rowGood 2188 2195 :=
  span_batch rowGood 2188 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2195 : Span rowGood 2195 2198 :=
  span_batch rowGood 2195 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2198 : Span rowGood 2198 2201 :=
  span_batch rowGood 2198 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2201 : Span rowGood 2201 2209 :=
  span_batch rowGood 2201 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2209 : Span rowGood 2209 2213 :=
  span_batch rowGood 2209 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2213 : Span rowGood 2213 2220 :=
  span_batch rowGood 2213 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2220 : Span rowGood 2220 2232 :=
  span_batch rowGood 2220 12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2232 : Span rowGood 2232 2245 :=
  span_batch rowGood 2232 13 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2245 : Span rowGood 2245 2251 :=
  span_batch rowGood 2245 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2251 : Span rowGood 2251 2257 :=
  span_batch rowGood 2251 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2257 : Span rowGood 2257 2263 :=
  span_batch rowGood 2257 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2263 : Span rowGood 2263 2266 :=
  span_batch rowGood 2263 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2266 : Span rowGood 2266 2269 :=
  span_batch rowGood 2266 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2269 : Span rowGood 2269 2276 :=
  span_batch rowGood 2269 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2276 : Span rowGood 2276 2284 :=
  span_batch rowGood 2276 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2284 : Span rowGood 2284 2292 :=
  span_batch rowGood 2284 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2292 : Span rowGood 2292 2296 :=
  span_batch rowGood 2292 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2296 : Span rowGood 2296 2300 :=
  span_batch rowGood 2296 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2300 : Span rowGood 2300 2304 :=
  span_batch rowGood 2300 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2304 : Span rowGood 2304 2312 :=
  span_batch rowGood 2304 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2312 : Span rowGood 2312 2316 :=
  span_batch rowGood 2312 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2316 : Span rowGood 2316 2328 :=
  span_batch rowGood 2316 12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2328 : Span rowGood 2328 2338 :=
  span_batch rowGood 2328 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2338 : Span rowGood 2338 2348 :=
  span_batch rowGood 2338 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2348 : Span rowGood 2348 2352 :=
  span_batch rowGood 2348 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2352 : Span rowGood 2352 2354 :=
  span_batch rowGood 2352 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2354 : Span rowGood 2354 2362 :=
  span_batch rowGood 2354 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2362 : Span rowGood 2362 2370 :=
  span_batch rowGood 2362 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2370 : Span rowGood 2370 2377 :=
  span_batch rowGood 2370 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2377 : Span rowGood 2377 2385 :=
  span_batch rowGood 2377 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2385 : Span rowGood 2385 2391 :=
  span_batch rowGood 2385 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2391 : Span rowGood 2391 2400 :=
  span_batch rowGood 2391 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2400 : Span rowGood 2400 2408 :=
  span_batch rowGood 2400 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2408 : Span rowGood 2408 2418 :=
  span_batch rowGood 2408 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2418 : Span rowGood 2418 2428 :=
  span_batch rowGood 2418 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2428 : Span rowGood 2428 2439 :=
  span_batch rowGood 2428 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2439 : Span rowGood 2439 2443 :=
  span_batch rowGood 2439 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2443 : Span rowGood 2443 2447 :=
  span_batch rowGood 2443 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2447 : Span rowGood 2447 2454 :=
  span_batch rowGood 2447 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2454 : Span rowGood 2454 2456 :=
  span_batch rowGood 2454 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2456 : Span rowGood 2456 2462 :=
  span_batch rowGood 2456 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2462 : Span rowGood 2462 2470 :=
  span_batch rowGood 2462 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2470 : Span rowGood 2470 2480 :=
  span_batch rowGood 2470 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2480 : Span rowGood 2480 2483 :=
  span_batch rowGood 2480 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2483 : Span rowGood 2483 2495 :=
  span_batch rowGood 2483 12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2495 : Span rowGood 2495 2497 :=
  span_batch rowGood 2495 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2497 : Span rowGood 2497 2501 :=
  span_batch rowGood 2497 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2501 : Span rowGood 2501 2510 :=
  span_batch rowGood 2501 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2510 : Span rowGood 2510 2517 :=
  span_batch rowGood 2510 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2517 : Span rowGood 2517 2525 :=
  span_batch rowGood 2517 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2525 : Span rowGood 2525 2534 :=
  span_batch rowGood 2525 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2534 : Span rowGood 2534 2543 :=
  span_batch rowGood 2534 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2543 : Span rowGood 2543 2554 :=
  span_batch rowGood 2543 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2554 : Span rowGood 2554 2566 :=
  span_batch rowGood 2554 12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2566 : Span rowGood 2566 2577 :=
  span_batch rowGood 2566 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2577 : Span rowGood 2577 2580 :=
  span_batch rowGood 2577 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2580 : Span rowGood 2580 2590 :=
  span_batch rowGood 2580 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2590 : Span rowGood 2590 2602 :=
  span_batch rowGood 2590 12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2602 : Span rowGood 2602 2607 :=
  span_batch rowGood 2602 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2607 : Span rowGood 2607 2608 :=
  span_batch rowGood 2607 1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2608 : Span rowGood 2608 2614 :=
  span_batch rowGood 2608 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2614 : Span rowGood 2614 2622 :=
  span_batch rowGood 2614 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2622 : Span rowGood 2622 2627 :=
  span_batch rowGood 2622 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2627 : Span rowGood 2627 2628 :=
  span_batch rowGood 2627 1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2628 : Span rowGood 2628 2630 :=
  span_batch rowGood 2628 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2630 : Span rowGood 2630 2638 :=
  span_batch rowGood 2630 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2638 : Span rowGood 2638 2645 :=
  span_batch rowGood 2638 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2645 : Span rowGood 2645 2654 :=
  span_batch rowGood 2645 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2654 : Span rowGood 2654 2658 :=
  span_batch rowGood 2654 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2658 : Span rowGood 2658 2661 :=
  span_batch rowGood 2658 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2661 : Span rowGood 2661 2662 :=
  span_batch rowGood 2661 1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2662 : Span rowGood 2662 2667 :=
  span_batch rowGood 2662 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2667 : Span rowGood 2667 2674 :=
  span_batch rowGood 2667 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2674 : Span rowGood 2674 2680 :=
  span_batch rowGood 2674 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2680 : Span rowGood 2680 2691 :=
  span_batch rowGood 2680 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2691 : Span rowGood 2691 2700 :=
  span_batch rowGood 2691 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2700 : Span rowGood 2700 2703 :=
  span_batch rowGood 2700 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2703 : Span rowGood 2703 2704 :=
  span_batch rowGood 2703 1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2704 : Span rowGood 2704 2710 :=
  span_batch rowGood 2704 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2710 : Span rowGood 2710 2718 :=
  span_batch rowGood 2710 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2718 : Span rowGood 2718 2722 :=
  span_batch rowGood 2718 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2722 : Span rowGood 2722 2726 :=
  span_batch rowGood 2722 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2726 : Span rowGood 2726 2736 :=
  span_batch rowGood 2726 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2736 : Span rowGood 2736 2740 :=
  span_batch rowGood 2736 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2740 : Span rowGood 2740 2746 :=
  span_batch rowGood 2740 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2746 : Span rowGood 2746 2760 :=
  span_batch rowGood 2746 14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2760 : Span rowGood 2760 2772 :=
  span_batch rowGood 2760 12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2772 : Span rowGood 2772 2786 :=
  span_batch rowGood 2772 14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2786 : Span rowGood 2786 2791 :=
  span_batch rowGood 2786 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2791 : Span rowGood 2791 2796 :=
  span_batch rowGood 2791 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2796 : Span rowGood 2796 2800 :=
  span_batch rowGood 2796 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2800 : Span rowGood 2800 2810 :=
  span_batch rowGood 2800 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2810 : Span rowGood 2810 2818 :=
  span_batch rowGood 2810 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2818 : Span rowGood 2818 2831 :=
  span_batch rowGood 2818 13 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2831 : Span rowGood 2831 2837 :=
  span_batch rowGood 2831 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2837 : Span rowGood 2837 2844 :=
  span_batch rowGood 2837 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2844 : Span rowGood 2844 2852 :=
  span_batch rowGood 2844 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2852 : Span rowGood 2852 2859 :=
  span_batch rowGood 2852 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2859 : Span rowGood 2859 2862 :=
  span_batch rowGood 2859 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2862 : Span rowGood 2862 2868 :=
  span_batch rowGood 2862 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2868 : Span rowGood 2868 2876 :=
  span_batch rowGood 2868 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2876 : Span rowGood 2876 2880 :=
  span_batch rowGood 2876 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2880 : Span rowGood 2880 2889 :=
  span_batch rowGood 2880 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2889 : Span rowGood 2889 2899 :=
  span_batch rowGood 2889 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2899 : Span rowGood 2899 2902 :=
  span_batch rowGood 2899 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2902 : Span rowGood 2902 2912 :=
  span_batch rowGood 2902 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2912 : Span rowGood 2912 2920 :=
  span_batch rowGood 2912 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2920 : Span rowGood 2920 2929 :=
  span_batch rowGood 2920 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2929 : Span rowGood 2929 2933 :=
  span_batch rowGood 2929 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2933 : Span rowGood 2933 2935 :=
  span_batch rowGood 2933 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2935 : Span rowGood 2935 2939 :=
  span_batch rowGood 2935 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2939 : Span rowGood 2939 2947 :=
  span_batch rowGood 2939 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2947 : Span rowGood 2947 2951 :=
  span_batch rowGood 2947 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2951 : Span rowGood 2951 2961 :=
  span_batch rowGood 2951 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2961 : Span rowGood 2961 2965 :=
  span_batch rowGood 2961 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2965 : Span rowGood 2965 2967 :=
  span_batch rowGood 2965 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2967 : Span rowGood 2967 2971 :=
  span_batch rowGood 2967 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2971 : Span rowGood 2971 2977 :=
  span_batch rowGood 2971 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2977 : Span rowGood 2977 2981 :=
  span_batch rowGood 2977 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2981 : Span rowGood 2981 2983 :=
  span_batch rowGood 2981 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2983 : Span rowGood 2983 2989 :=
  span_batch rowGood 2983 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2989 : Span rowGood 2989 2996 :=
  span_batch rowGood 2989 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_2996 : Span rowGood 2996 3006 :=
  span_batch rowGood 2996 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3006 : Span rowGood 3006 3013 :=
  span_batch rowGood 3006 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3013 : Span rowGood 3013 3020 :=
  span_batch rowGood 3013 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3020 : Span rowGood 3020 3022 :=
  span_batch rowGood 3020 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3022 : Span rowGood 3022 3030 :=
  span_batch rowGood 3022 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3030 : Span rowGood 3030 3035 :=
  span_batch rowGood 3030 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3035 : Span rowGood 3035 3044 :=
  span_batch rowGood 3035 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3044 : Span rowGood 3044 3050 :=
  span_batch rowGood 3044 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3050 : Span rowGood 3050 3053 :=
  span_batch rowGood 3050 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3053 : Span rowGood 3053 3057 :=
  span_batch rowGood 3053 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3057 : Span rowGood 3057 3061 :=
  span_batch rowGood 3057 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3061 : Span rowGood 3061 3074 :=
  span_batch rowGood 3061 13 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3074 : Span rowGood 3074 3079 :=
  span_batch rowGood 3074 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3079 : Span rowGood 3079 3080 :=
  span_batch rowGood 3079 1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3080 : Span rowGood 3080 3083 :=
  span_batch rowGood 3080 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3083 : Span rowGood 3083 3090 :=
  span_batch rowGood 3083 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3090 : Span rowGood 3090 3099 :=
  span_batch rowGood 3090 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3099 : Span rowGood 3099 3108 :=
  span_batch rowGood 3099 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3108 : Span rowGood 3108 3115 :=
  span_batch rowGood 3108 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3115 : Span rowGood 3115 3123 :=
  span_batch rowGood 3115 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3123 : Span rowGood 3123 3130 :=
  span_batch rowGood 3123 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3130 : Span rowGood 3130 3132 :=
  span_batch rowGood 3130 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3132 : Span rowGood 3132 3138 :=
  span_batch rowGood 3132 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3138 : Span rowGood 3138 3148 :=
  span_batch rowGood 3138 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3148 : Span rowGood 3148 3158 :=
  span_batch rowGood 3148 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3158 : Span rowGood 3158 3165 :=
  span_batch rowGood 3158 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3165 : Span rowGood 3165 3169 :=
  span_batch rowGood 3165 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3169 : Span rowGood 3169 3174 :=
  span_batch rowGood 3169 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3174 : Span rowGood 3174 3178 :=
  span_batch rowGood 3174 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3178 : Span rowGood 3178 3180 :=
  span_batch rowGood 3178 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3180 : Span rowGood 3180 3186 :=
  span_batch rowGood 3180 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3186 : Span rowGood 3186 3194 :=
  span_batch rowGood 3186 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3194 : Span rowGood 3194 3205 :=
  span_batch rowGood 3194 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3205 : Span rowGood 3205 3208 :=
  span_batch rowGood 3205 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3208 : Span rowGood 3208 3216 :=
  span_batch rowGood 3208 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3216 : Span rowGood 3216 3220 :=
  span_batch rowGood 3216 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3220 : Span rowGood 3220 3226 :=
  span_batch rowGood 3220 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3226 : Span rowGood 3226 3229 :=
  span_batch rowGood 3226 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3229 : Span rowGood 3229 3232 :=
  span_batch rowGood 3229 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3232 : Span rowGood 3232 3239 :=
  span_batch rowGood 3232 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3239 : Span rowGood 3239 3244 :=
  span_batch rowGood 3239 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3244 : Span rowGood 3244 3250 :=
  span_batch rowGood 3244 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3250 : Span rowGood 3250 3254 :=
  span_batch rowGood 3250 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3254 : Span rowGood 3254 3262 :=
  span_batch rowGood 3254 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3262 : Span rowGood 3262 3270 :=
  span_batch rowGood 3262 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3270 : Span rowGood 3270 3272 :=
  span_batch rowGood 3270 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3272 : Span rowGood 3272 3281 :=
  span_batch rowGood 3272 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3281 : Span rowGood 3281 3286 :=
  span_batch rowGood 3281 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3286 : Span rowGood 3286 3293 :=
  span_batch rowGood 3286 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3293 : Span rowGood 3293 3299 :=
  span_batch rowGood 3293 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3299 : Span rowGood 3299 3309 :=
  span_batch rowGood 3299 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3309 : Span rowGood 3309 3321 :=
  span_batch rowGood 3309 12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3321 : Span rowGood 3321 3334 :=
  span_batch rowGood 3321 13 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3334 : Span rowGood 3334 3344 :=
  span_batch rowGood 3334 10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3344 : Span rowGood 3344 3350 :=
  span_batch rowGood 3344 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3350 : Span rowGood 3350 3352 :=
  span_batch rowGood 3350 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3352 : Span rowGood 3352 3353 :=
  span_batch rowGood 3352 1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3353 : Span rowGood 3353 3354 :=
  span_batch rowGood 3353 1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3354 : Span rowGood 3354 3362 :=
  span_batch rowGood 3354 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3362 : Span rowGood 3362 3367 :=
  span_batch rowGood 3362 5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3367 : Span rowGood 3367 3376 :=
  span_batch rowGood 3367 9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3376 : Span rowGood 3376 3380 :=
  span_batch rowGood 3376 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3380 : Span rowGood 3380 3391 :=
  span_batch rowGood 3380 11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3391 : Span rowGood 3391 3395 :=
  span_batch rowGood 3391 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3395 : Span rowGood 3395 3399 :=
  span_batch rowGood 3395 4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3399 : Span rowGood 3399 3401 :=
  span_batch rowGood 3399 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3401 : Span rowGood 3401 3404 :=
  span_batch rowGood 3401 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3404 : Span rowGood 3404 3407 :=
  span_batch rowGood 3404 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3407 : Span rowGood 3407 3410 :=
  span_batch rowGood 3407 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3410 : Span rowGood 3410 3418 :=
  span_batch rowGood 3410 8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3418 : Span rowGood 3418 3424 :=
  span_batch rowGood 3418 6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3424 : Span rowGood 3424 3431 :=
  span_batch rowGood 3424 7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3431 : Span rowGood 3431 3434 :=
  span_batch rowGood 3431 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3434 : Span rowGood 3434 3436 :=
  span_batch rowGood 3434 2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3436 : Span rowGood 3436 3439 :=
  span_batch rowGood 3436 3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowGood_3439 : Span rowGood 3439 3444 :=
  span_batch rowGood 3439 5 (by decide +kernel)
private theorem rowGoodAll : Span rowGood 0 3444 :=
  (span_join (span_join (span_join (span_join (span_join (span_join (span_join (span_join (span_join rowGood_0 rowGood_9) (span_join rowGood_19 rowGood_29)) (span_join (span_join rowGood_36 rowGood_44) (span_join rowGood_47 rowGood_56))) (span_join (span_join (span_join rowGood_66 rowGood_74) (span_join rowGood_82 rowGood_94)) (span_join (span_join rowGood_103 rowGood_106) (span_join rowGood_115 rowGood_125)))) (span_join (span_join (span_join (span_join rowGood_134 rowGood_143) (span_join rowGood_156 rowGood_161)) (span_join (span_join rowGood_172 rowGood_180) (span_join rowGood_183 rowGood_192))) (span_join (span_join (span_join rowGood_204 rowGood_215) (span_join rowGood_228 rowGood_239)) (span_join (span_join rowGood_250 rowGood_258) (span_join rowGood_262 rowGood_272))))) (span_join (span_join (span_join (span_join (span_join rowGood_278 rowGood_284) (span_join rowGood_290 rowGood_298)) (span_join (span_join rowGood_308 rowGood_315) (span_join rowGood_321 rowGood_327))) (span_join (span_join (span_join rowGood_334 rowGood_341) (span_join rowGood_343 rowGood_351)) (span_join (span_join rowGood_358 rowGood_361) (span_join rowGood_362 rowGood_366)))) (span_join (span_join (span_join (span_join rowGood_370 rowGood_376) (span_join rowGood_383 rowGood_386)) (span_join (span_join rowGood_394 rowGood_403) (span_join rowGood_409 rowGood_412))) (span_join (span_join (span_join rowGood_416 rowGood_420) (span_join rowGood_426 rowGood_429)) (span_join (span_join rowGood_431 rowGood_435) (span_join rowGood_441 (span_join rowGood_448 rowGood_452))))))) (span_join (span_join (span_join (span_join (span_join (span_join rowGood_454 rowGood_458) (span_join rowGood_467 rowGood_471)) (span_join (span_join rowGood_482 rowGood_493) (span_join rowGood_504 rowGood_516))) (span_join (span_join (span_join rowGood_524 rowGood_537) (span_join rowGood_543 rowGood_554)) (span_join (span_join rowGood_556 rowGood_563) (span_join rowGood_567 rowGood_574)))) (span_join (span_join (span_join (span_join rowGood_581 rowGood_592) (span_join rowGood_597 rowGood_605)) (span_join (span_join rowGood_607 rowGood_613) (span_join rowGood_626 rowGood_628))) (span_join (span_join (span_join rowGood_635 rowGood_643) (span_join rowGood_652 rowGood_659)) (span_join (span_join rowGood_669 rowGood_676) (span_join rowGood_684 rowGood_693))))) (span_join (span_join (span_join (span_join (span_join rowGood_701 rowGood_707) (span_join rowGood_710 rowGood_722)) (span_join (span_join rowGood_727 rowGood_731) (span_join rowGood_741 rowGood_747))) (span_join (span_join (span_join rowGood_750 rowGood_755) (span_join rowGood_766 rowGood_771)) (span_join (span_join rowGood_780 rowGood_787) (span_join rowGood_789 rowGood_792)))) (span_join (span_join (span_join (span_join rowGood_800 rowGood_810) (span_join rowGood_815 rowGood_819)) (span_join (span_join rowGood_826 rowGood_837) (span_join rowGood_843 rowGood_845))) (span_join (span_join (span_join rowGood_853 rowGood_863) (span_join rowGood_874 rowGood_885)) (span_join (span_join rowGood_891 rowGood_896) (span_join rowGood_903 (span_join rowGood_910 rowGood_918)))))))) (span_join (span_join (span_join (span_join (span_join (span_join (span_join rowGood_923 rowGood_926) (span_join rowGood_930 rowGood_934)) (span_join (span_join rowGood_941 rowGood_950) (span_join rowGood_953 rowGood_959))) (span_join (span_join (span_join rowGood_970 rowGood_972) (span_join rowGood_975 rowGood_989)) (span_join (span_join rowGood_999 rowGood_1004) (span_join rowGood_1007 rowGood_1021)))) (span_join (span_join (span_join (span_join rowGood_1033 rowGood_1036) (span_join rowGood_1042 rowGood_1048)) (span_join (span_join rowGood_1053 rowGood_1061) (span_join rowGood_1063 rowGood_1070))) (span_join (span_join (span_join rowGood_1078 rowGood_1086) (span_join rowGood_1089 rowGood_1092)) (span_join (span_join rowGood_1099 rowGood_1107) (span_join rowGood_1115 rowGood_1120))))) (span_join (span_join (span_join (span_join (span_join rowGood_1131 rowGood_1140) (span_join rowGood_1148 rowGood_1155)) (span_join (span_join rowGood_1159 rowGood_1164) (span_join rowGood_1173 rowGood_1179))) (span_join (span_join (span_join rowGood_1190 rowGood_1195) (span_join rowGood_1197 rowGood_1200)) (span_join (span_join rowGood_1212 rowGood_1221) (span_join rowGood_1227 rowGood_1237)))) (span_join (span_join (span_join (span_join rowGood_1244 rowGood_1251) (span_join rowGood_1253 rowGood_1258)) (span_join (span_join rowGood_1267 rowGood_1279) (span_join rowGood_1282 rowGood_1284))) (span_join (span_join (span_join rowGood_1292 rowGood_1297) (span_join rowGood_1303 rowGood_1313)) (span_join (span_join rowGood_1327 rowGood_1333) (span_join rowGood_1345 (span_join rowGood_1356 rowGood_1359))))))) (span_join (span_join (span_join (span_join (span_join (span_join rowGood_1361 rowGood_1370) (span_join rowGood_1376 rowGood_1378)) (span_join (span_join rowGood_1386 rowGood_1392) (span_join rowGood_1395 rowGood_1398))) (span_join (span_join (span_join rowGood_1402 rowGood_1405) (span_join rowGood_1411 rowGood_1422)) (span_join (span_join rowGood_1431 rowGood_1434) (span_join rowGood_1444 rowGood_1448)))) (span_join (span_join (span_join (span_join rowGood_1454 rowGood_1460) (span_join rowGood_1470 rowGood_1476)) (span_join (span_join rowGood_1479 rowGood_1484) (span_join rowGood_1494 rowGood_1500))) (span_join (span_join (span_join rowGood_1507 rowGood_1517) (span_join rowGood_1520 rowGood_1528)) (span_join (span_join rowGood_1538 rowGood_1547) (span_join rowGood_1548 rowGood_1551))))) (span_join (span_join (span_join (span_join (span_join rowGood_1555 rowGood_1561) (span_join rowGood_1569 rowGood_1578)) (span_join (span_join rowGood_1581 rowGood_1585) (span_join rowGood_1594 rowGood_1596))) (span_join (span_join (span_join rowGood_1599 rowGood_1610) (span_join rowGood_1617 rowGood_1623)) (span_join (span_join rowGood_1628 rowGood_1638) (span_join rowGood_1643 rowGood_1646)))) (span_join (span_join (span_join (span_join rowGood_1652 rowGood_1660) (span_join rowGood_1667 rowGood_1669)) (span_join (span_join rowGood_1678 rowGood_1682) (span_join rowGood_1685 rowGood_1695))) (span_join (span_join (span_join rowGood_1703 rowGood_1707) (span_join rowGood_1716 rowGood_1723)) (span_join (span_join rowGood_1733 rowGood_1738) (span_join rowGood_1739 (span_join rowGood_1743 rowGood_1750))))))))) (span_join (span_join (span_join (span_join (span_join (span_join (span_join (span_join rowGood_1760 rowGood_1769) (span_join rowGood_1779 rowGood_1786)) (span_join (span_join rowGood_1793 rowGood_1795) (span_join rowGood_1802 rowGood_1812))) (span_join (span_join (span_join rowGood_1814 rowGood_1819) (span_join rowGood_1827 rowGood_1831)) (span_join (span_join rowGood_1842 rowGood_1855) (span_join rowGood_1860 rowGood_1866)))) (span_join (span_join (span_join (span_join rowGood_1872 rowGood_1883) (span_join rowGood_1894 rowGood_1905)) (span_join (span_join rowGood_1912 rowGood_1922) (span_join rowGood_1929 rowGood_1932))) (span_join (span_join (span_join rowGood_1942 rowGood_1953) (span_join rowGood_1959 rowGood_1965)) (span_join (span_join rowGood_1974 rowGood_1983) (span_join rowGood_1987 rowGood_1991))))) (span_join (span_join (span_join (span_join (span_join rowGood_1998 rowGood_2006) (span_join rowGood_2013 rowGood_2021)) (span_join (span_join rowGood_2028 rowGood_2032) (span_join rowGood_2038 rowGood_2047))) (span_join (span_join (span_join rowGood_2056 rowGood_2062) (span_join rowGood_2066 rowGood_2070)) (span_join (span_join rowGood_2074 rowGood_2080) (span_join rowGood_2081 rowGood_2089)))) (span_join (span_join (span_join (span_join rowGood_2094 rowGood_2100) (span_join rowGood_2107 rowGood_2114)) (span_join (span_join rowGood_2120 rowGood_2122) (span_join rowGood_2129 rowGood_2136))) (span_join (span_join (span_join rowGood_2140 rowGood_2144) (span_join rowGood_2147 rowGood_2153)) (span_join (span_join rowGood_2158 rowGood_2163) (span_join rowGood_2172 (span_join rowGood_2188 rowGood_2195))))))) (span_join (span_join (span_join (span_join (span_join (span_join rowGood_2198 rowGood_2201) (span_join rowGood_2209 rowGood_2213)) (span_join (span_join rowGood_2220 rowGood_2232) (span_join rowGood_2245 rowGood_2251))) (span_join (span_join (span_join rowGood_2257 rowGood_2263) (span_join rowGood_2266 rowGood_2269)) (span_join (span_join rowGood_2276 rowGood_2284) (span_join rowGood_2292 rowGood_2296)))) (span_join (span_join (span_join (span_join rowGood_2300 rowGood_2304) (span_join rowGood_2312 rowGood_2316)) (span_join (span_join rowGood_2328 rowGood_2338) (span_join rowGood_2348 rowGood_2352))) (span_join (span_join (span_join rowGood_2354 rowGood_2362) (span_join rowGood_2370 rowGood_2377)) (span_join (span_join rowGood_2385 rowGood_2391) (span_join rowGood_2400 rowGood_2408))))) (span_join (span_join (span_join (span_join (span_join rowGood_2418 rowGood_2428) (span_join rowGood_2439 rowGood_2443)) (span_join (span_join rowGood_2447 rowGood_2454) (span_join rowGood_2456 rowGood_2462))) (span_join (span_join (span_join rowGood_2470 rowGood_2480) (span_join rowGood_2483 rowGood_2495)) (span_join (span_join rowGood_2497 rowGood_2501) (span_join rowGood_2510 rowGood_2517)))) (span_join (span_join (span_join (span_join rowGood_2525 rowGood_2534) (span_join rowGood_2543 rowGood_2554)) (span_join (span_join rowGood_2566 rowGood_2577) (span_join rowGood_2580 rowGood_2590))) (span_join (span_join (span_join rowGood_2602 rowGood_2607) (span_join rowGood_2608 rowGood_2614)) (span_join (span_join rowGood_2622 rowGood_2627) (span_join rowGood_2628 (span_join rowGood_2630 rowGood_2638)))))))) (span_join (span_join (span_join (span_join (span_join (span_join (span_join rowGood_2645 rowGood_2654) (span_join rowGood_2658 rowGood_2661)) (span_join (span_join rowGood_2662 rowGood_2667) (span_join rowGood_2674 rowGood_2680))) (span_join (span_join (span_join rowGood_2691 rowGood_2700) (span_join rowGood_2703 rowGood_2704)) (span_join (span_join rowGood_2710 rowGood_2718) (span_join rowGood_2722 rowGood_2726)))) (span_join (span_join (span_join (span_join rowGood_2736 rowGood_2740) (span_join rowGood_2746 rowGood_2760)) (span_join (span_join rowGood_2772 rowGood_2786) (span_join rowGood_2791 rowGood_2796))) (span_join (span_join (span_join rowGood_2800 rowGood_2810) (span_join rowGood_2818 rowGood_2831)) (span_join (span_join rowGood_2837 rowGood_2844) (span_join rowGood_2852 rowGood_2859))))) (span_join (span_join (span_join (span_join (span_join rowGood_2862 rowGood_2868) (span_join rowGood_2876 rowGood_2880)) (span_join (span_join rowGood_2889 rowGood_2899) (span_join rowGood_2902 rowGood_2912))) (span_join (span_join (span_join rowGood_2920 rowGood_2929) (span_join rowGood_2933 rowGood_2935)) (span_join (span_join rowGood_2939 rowGood_2947) (span_join rowGood_2951 rowGood_2961)))) (span_join (span_join (span_join (span_join rowGood_2965 rowGood_2967) (span_join rowGood_2971 rowGood_2977)) (span_join (span_join rowGood_2981 rowGood_2983) (span_join rowGood_2989 rowGood_2996))) (span_join (span_join (span_join rowGood_3006 rowGood_3013) (span_join rowGood_3020 rowGood_3022)) (span_join (span_join rowGood_3030 rowGood_3035) (span_join rowGood_3044 (span_join rowGood_3050 rowGood_3053))))))) (span_join (span_join (span_join (span_join (span_join (span_join rowGood_3057 rowGood_3061) (span_join rowGood_3074 rowGood_3079)) (span_join (span_join rowGood_3080 rowGood_3083) (span_join rowGood_3090 rowGood_3099))) (span_join (span_join (span_join rowGood_3108 rowGood_3115) (span_join rowGood_3123 rowGood_3130)) (span_join (span_join rowGood_3132 rowGood_3138) (span_join rowGood_3148 rowGood_3158)))) (span_join (span_join (span_join (span_join rowGood_3165 rowGood_3169) (span_join rowGood_3174 rowGood_3178)) (span_join (span_join rowGood_3180 rowGood_3186) (span_join rowGood_3194 rowGood_3205))) (span_join (span_join (span_join rowGood_3208 rowGood_3216) (span_join rowGood_3220 rowGood_3226)) (span_join (span_join rowGood_3229 rowGood_3232) (span_join rowGood_3239 (span_join rowGood_3244 rowGood_3250)))))) (span_join (span_join (span_join (span_join (span_join rowGood_3254 rowGood_3262) (span_join rowGood_3270 rowGood_3272)) (span_join (span_join rowGood_3281 rowGood_3286) (span_join rowGood_3293 rowGood_3299))) (span_join (span_join (span_join rowGood_3309 rowGood_3321) (span_join rowGood_3334 rowGood_3344)) (span_join (span_join rowGood_3350 rowGood_3352) (span_join rowGood_3353 rowGood_3354)))) (span_join (span_join (span_join (span_join rowGood_3362 rowGood_3367) (span_join rowGood_3376 rowGood_3380)) (span_join (span_join rowGood_3391 rowGood_3395) (span_join rowGood_3399 rowGood_3401))) (span_join (span_join (span_join rowGood_3404 rowGood_3407) (span_join rowGood_3410 rowGood_3418)) (span_join (span_join rowGood_3424 rowGood_3431) (span_join rowGood_3434 (span_join rowGood_3436 rowGood_3439))))))))))
theorem allAuthentic : Authentic packedOracle := by
  apply packedAuthentic
  · intro pm member
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem member
    have h := fieldAtAll i (Nat.zero_le _) hi
    simpa [fieldAt,hi] using h
  · intro i hi
    exact normalLawGoodAll i (Nat.zero_le _) hi
  · intro i hi
    exact rowGoodAll i (Nat.zero_le _) hi

end Owner36FullChecks
namespace A325480Modular
open private checkOwnerSeed ownerSeed ownerRemainder siftMask nextMaskStates stateMask
  from OMAReductions.R_oeis_a325480_R1_H3_R2

namespace Cert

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

def offsets (N : ℕ) : List ℤ := (List.range (2*N-1)).map fun (j : ℕ) => (j : ℤ)-((N-1 : ℕ) : ℤ)

def valid (N : ℕ) (state : List (ℕ × ℤ)) (x : ℤ) : Bool :=
  state.all (fun (_,y) => x != y && (x-y).natAbs < N)

def chkKids (N p : ℕ) (f : List (ℕ × ℤ) → ℕ → Option ℕ) (state : List (ℕ × ℤ)) :
    List ℤ → ℕ → Option ℕ
  | [], c => some c
  | x :: xs, c =>
    if valid N state x then
      match f ((p,x) :: state) c with
      | none => none
      | some c' => chkKids N p f state xs c'
    else chkKids N p f state xs c

theorem chkKids_sound {N p : ℕ} {f : List (ℕ × ℤ) → ℕ → Option ℕ} {P : List (ℕ × ℤ) → Prop}
    (hf : ∀ s c c', f s c = some c' → P s) {state : List (ℕ × ℤ)} :
    ∀ (xs : List ℤ) (c c' : ℕ), chkKids N p f state xs c = some c' →
      ∀ x ∈ xs, valid N state x = true → P ((p,x) :: state)
  | [], _, _, _, x, hx, _ => by cases hx
  | y :: ys, c, c', h, x, hx, hv => by
    rw [chkKids] at h
    by_cases hy : valid N state y = true
    · rw [if_pos hy] at h
      cases hfy : f ((p,y) :: state) c with
      | none => rw [hfy] at h; cases h
      | some c2 =>
        rw [hfy] at h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hf _ _ _ hfy
        · exact chkKids_sound hf ys c2 c' h x hx hv
    · rw [if_neg hy] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hv hy
      · exact chkKids_sound hf ys c c' h x hx hv

def seedSt (N i : ℕ) : List (ℕ × ℤ) := [(3,(i : ℤ)-((N-1 : ℕ) : ℤ)),(2,0)]

end Cert
end A325480Modular


namespace Owner36Anchor

/-- Inclusion of finite sets of anchor residues represented by natural numbers. -/
def Sub (a b : Nat) : Prop := ∀ j, a.testBit j = true → b.testBit j = true

theorem sub_refl (a : Nat) : Sub a a := fun _ h => h

theorem sub_trans {a b c : Nat} (h : Sub a b) (k : Sub b c) : Sub a c :=
  fun j hj => k j (h j hj)

def push (allowed acc j : Nat) : Nat :=
  if allowed.testBit j then acc ||| (1 <<< j) else acc

private theorem singleBit (i j : Nat) :
    (1 <<< i).testBit j = true ↔ j=i := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

private theorem pushSpec (allowed acc i j : Nat) :
    (push allowed acc i).testBit j = true ↔
      acc.testBit j = true ∨ (allowed.testBit j = true ∧ j=i) := by
  unfold push
  split
  · rename_i h
    rw [Nat.testBit_or, Bool.or_eq_true_iff, singleBit]
    constructor
    · rintro (ha|rfl)
      · exact Or.inl ha
      · exact Or.inr ⟨h,rfl⟩
    · rintro (ha|⟨_,e⟩)
      · exact Or.inl ha
      · exact Or.inr e
  · rename_i h
    constructor
    · exact Or.inl
    · rintro (h0|⟨bit,rfl⟩)
      · exact h0
      · exact False.elim (h bit)

theorem scanSpec (allowed : Nat) (xs : List Nat) (acc j : Nat) :
    (xs.foldl (push allowed) acc).testBit j = true ↔
      acc.testBit j = true ∨ (allowed.testBit j = true ∧ j ∈ xs) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,pushSpec,List.mem_cons]
    grind

private theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem saturated (allowed : Nat) (xs : List Nat) :
    xs.foldl (push allowed) allowed = allowed := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply bool_ext
  rw [scanSpec]
  exact ⟨fun h => h.elim id And.left, Or.inl⟩

/-- The early exit exactly matches the existing candidate-mask fold. -/
def step (allowed acc : Nat) (xs : List Nat) : Nat :=
  if acc=allowed then acc else xs.foldl (push allowed) acc

theorem step_eq (allowed acc : Nat) (xs : List Nat) :
    step allowed acc xs = xs.foldl (push allowed) acc := by
  unfold step
  split
  · rename_i e
    subst acc
    exact (saturated _ _).symm
  · rfl

theorem groupSpec (allowed : Nat) (groups : List (List Nat)) (acc j : Nat) :
    (groups.foldl (step allowed) acc).testBit j = true ↔
      acc.testBit j = true ∨
        (allowed.testBit j = true ∧ ∃ xs ∈ groups, j ∈ xs) := by
  induction groups generalizing acc with
  | nil => simp
  | cons xs groups ih =>
    rw [List.foldl_cons,ih,step_eq,scanSpec]
    simp only [List.mem_cons]
    grind

def restrict (groups : List (List Nat)) (allowed : Nat) : Nat :=
  groups.foldl (step allowed) 0

theorem restrictSpec (groups : List (List Nat)) (allowed j : Nat) :
    (restrict groups allowed).testBit j = true ↔
      allowed.testBit j = true ∧ ∃ xs ∈ groups, j ∈ xs := by
  simp [restrict,groupSpec]

theorem restrict_sub (groups : List (List Nat)) (a : Nat) : Sub (restrict groups a) a :=
  fun j h => ((restrictSpec _ _ j).mp h).1

theorem restrict_mono (groups : List (List Nat)) {a b : Nat} (h : Sub a b) :
    Sub (restrict groups a) (restrict groups b) := by
  intro j hj
  obtain ⟨bit,present⟩ := (restrictSpec _ _ _).mp hj
  exact (restrictSpec _ _ _).mpr ⟨h j bit,present⟩

/-- A sequence of pivot tests intersects their individual anchor sets. -/
def applyMasks (families : List (List (List Nat))) (a : Nat) : Nat :=
  families.foldl (fun previous groups => restrict groups previous) a

theorem applyMasksSpec (families : List (List (List Nat))) (a j : Nat) :
    (applyMasks families a).testBit j = true ↔ a.testBit j = true ∧
      ∀ groups ∈ families, ∃ xs ∈ groups, j ∈ xs := by
  induction families generalizing a with
  | nil => simp [applyMasks]
  | cons g gs ih =>
    change (applyMasks gs (restrict g a)).testBit j = true ↔ _
    rw [ih,restrictSpec]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨⟨ha,hg⟩,tail⟩
      refine ⟨ha,?_⟩
      intro group member
      rcases member with rfl | ht
      · exact hg
      · exact tail group ht
    · rintro ⟨ha,all⟩
      exact ⟨⟨ha,all g (Or.inl rfl)⟩,fun group hg => all group (Or.inr hg)⟩

theorem selectPivots {all chosen : List (List (List Nat))} {a b : Nat}
    (included : ∀ g ∈ chosen, g ∈ all) (allowed : Sub a b) :
    Sub (applyMasks all a) (applyMasks chosen b) := by
  intro j hj
  obtain ⟨ha,full⟩ := (applyMasksSpec _ _ _).mp hj
  exact (applyMasksSpec _ _ _).mpr ⟨allowed j ha,fun g hg => full g (included g hg)⟩

theorem scanCandidates {α : Type} (allowed : Nat) (key : α → Nat) (ok : α → Bool)
    (xs : List α) (acc : Nat) :
    xs.foldl (fun a x => if allowed.testBit (key x) && ok x then a ||| (1 <<< key x) else a) acc =
      ((xs.filter ok).map key).foldl (push allowed) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    cases hx : ok x <;> cases ha : allowed.testBit (key x) <;>
      simp [hx, ha, push]

private theorem pushPresent (a k : Nat) (present : a.testBit k = true) :
    a ||| (1 <<< k) = a := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply bool_ext
  rw [Nat.testBit_or, Bool.or_eq_true_iff, singleBit]
  constructor
  · rintro (already|rfl)
    · exact already
    · exact present
  · exact Or.inl

theorem scanFresh {α : Type} (allowed : Nat) (key : α → Nat) (ok : α → Bool)
    (xs : List α) (acc : Nat) :
    xs.foldl (fun a x => if allowed.testBit (key x) && !a.testBit (key x) && ok x
      then a ||| (1 <<< key x) else a) acc =
      ((xs.filter ok).map key).foldl (push allowed) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    cases hx : ok x <;> cases ha : allowed.testBit (key x) <;>
      cases hp : acc.testBit (key x) <;> simp [hx, ha, hp, push, pushPresent]

/-- One list of prospective modular anchors for each possible cofactor. -/
def anchorGroup {α β γ : Type} (ranks : α → Option β) (orbit : List γ)
    (key : α → γ → Nat) (valid : β → γ → Bool) (u : α) : List Nat :=
  match ranks u with
  | none => []
  | some r => (orbit.filter (valid r)).map (key u)

/-- The original candidate-mask update, including its early exit. -/
def orbitStep {α β γ : Type} (ranks : α → Option β) (orbit : List γ)
    (key : α → γ → Nat) (valid : β → γ → Bool) (allowed found : Nat) (u : α) : Nat :=
  if found=allowed then found else
    match ranks u with
    | none => found
    | some r =>
      orbit.foldl (fun acc x =>
        if allowed.testBit (key u x) && !acc.testBit (key u x) && valid r x then acc ||| (1 <<< key u x) else acc) found

theorem orbitStep_eq {α β γ : Type} (ranks : α → Option β) (orbit : List γ)
    (key : α → γ → Nat) (valid : β → γ → Bool) (allowed found : Nat) (u : α) :
    orbitStep ranks orbit key valid allowed found u =
      step allowed found (anchorGroup ranks orbit key valid u) := by
  by_cases h : found=allowed
  · simp [orbitStep,step,h]
  · cases hr : ranks u with
    | none => simp [orbitStep,step,anchorGroup,h,hr]
    | some r =>
      simp only [orbitStep,step,anchorGroup,if_neg h,hr]
      exact scanFresh _ _ _ _ _

theorem orbitFold_eq {α β γ : Type} (ranks : α → Option β) (orbit : List γ)
    (key : α → γ → Nat) (valid : β → γ → Bool) (allowed : Nat) (us : List α) (acc : Nat) :
    us.foldl (orbitStep ranks orbit key valid allowed) acc =
      (us.map (anchorGroup ranks orbit key valid)).foldl (step allowed) acc := by
  induction us generalizing acc with
  | nil => rfl
  | cons u us ih =>
    simp only [List.foldl_cons,List.map_cons]
    rw [orbitStep_eq,ih]

theorem restrict_zero (groups : List (List Nat)) : restrict groups 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply bool_ext
  simp [restrictSpec]

end Owner36Anchor

namespace Owner36Sparse
open Owner36Anchor

/-- Cofactors whose index has not been eliminated by a certified arithmetic row. -/
def exceptions {α : Type} (xs : List α) (rejected : Nat) : List α :=
  (List.finRange xs.length).filterMap fun i =>
    if rejected.testBit i.val then none else some xs[i.val]

theorem exceptions_full {α : Type} (xs : List α) : exceptions xs (2^xs.length-1) = [] := by
  simp [exceptions,Nat.testBit_two_pow_sub_one]

theorem alive_mem {α β : Type} (xs : List α) (rejected : Nat) (test : α → Option β)
    (bad : ∀ i (hi : i < xs.length), rejected.testBit i = true → test xs[i] = none)
    {u : α} (hu : u ∈ xs) (alive : test u ≠ none) : u ∈ exceptions xs rejected := by
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hu
  have bit : rejected.testBit i = false := by
    cases b : rejected.testBit i with
    | false => rfl
    | true =>
      have no := bad i hi b
      rw [eq] at no
      exact False.elim (alive no)
  unfold exceptions
  apply List.mem_filterMap.mpr
  refine ⟨⟨i,hi⟩,?_,?_⟩
  · simp
  · simpa [bit] using congrArg some eq

/-- Removing certified failures preserves every possible anchor of the original orbit fold. -/
theorem restrict_to_exceptions {α β γ : Type} (rank : α → Option β) (orbit : List γ)
    (key : α → γ → Nat) (fit : β → γ → Bool) (xs : List α) (rejected allowed : Nat)
    (bad : ∀ i (hi : i < xs.length), rejected.testBit i = true → rank xs[i] = none) :
    Sub (restrict (xs.map (anchorGroup rank orbit key fit)) allowed)
        (restrict ((exceptions xs rejected).map (anchorGroup rank orbit key fit)) allowed) := by
  intro a member
  apply (restrictSpec _ _ _).mpr
  obtain ⟨ha,group,hg,has⟩ := (restrictSpec _ _ _).mp member
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  have alive : rank u ≠ none := by
    intro h
    simp [anchorGroup,h] at has
  exact ⟨ha,_,List.mem_map.mpr ⟨u,alive_mem xs rejected rank bad hu alive,rfl⟩,has⟩

end Owner36Sparse
namespace A325480Modular

open private checkOwnerSeed ownerSeed ownerRemainder siftMask nextMaskStates stateMask
  tablesFor divisorChoices remainingGap candidateMask remainingChoices checkedRanks prepareTest PreparedTest PreparedTest.factor PreparedTest.modulus PreparedTest.deltaInverse PreparedTest.period PreparedTest.table PreparedTest.mk calculateRank
  cachedTable A325480Modular.period setAnchor from OMAReductions.R_oeis_a325480_R1_H3_R2

namespace AnchorCertificate
open Owner36Anchor

private abbrev State := List (Nat × Int)

private def knownPart (state : State) (pivot : Nat × Int) : Nat :=
  ((state.filter (fun a => a.1 != pivot.1)).map
    (fun (q,y) => q^(pivot.2-y).natAbs.factorization q)).prod

private def testsAt (N : Nat) (state : State) (pivot : Nat × Int) : List PreparedTest :=
  (state.filter (fun a => a.1 != pivot.1)).filterMap
    (fun (q,y) => prepareTest N pivot.1 q (pivot.2-y))

private def anchorPeriod (p : Nat) : Nat :=
  match cachedTable p 47 with
  | some (_,t,_) => t
  | none => A325480Modular.period p 47

private def anchorOrbit (p : Nat) : List (Nat × Nat) :=
  (List.range (anchorPeriod p)).map (fun e => (e,p^e % 47))

private def rankFit (T : Nat) (ranks : List (Nat × Nat)) (point : Nat × Nat) : Bool :=
  ranks.all fun (t,r) => point.1 % T.gcd t == r % T.gcd t

private def residue (state : State) (pivot : Nat × Int) (u : Nat) (point : Nat × Nat) : Nat :=
  (((point.2 * (knownPart state pivot * u % 47) : Nat) : Int) - pivot.2) % 47 |>.toNat

private def listsAt (N : Nat) (state : State) (pivot : Nat × Int) (unknown : List Nat) :=
  unknown.map (anchorGroup
    (fun u => checkedRanks (knownPart state pivot*u) [] (testsAt N state pivot))
    (anchorOrbit pivot.1) (residue state pivot) (rankFit (anchorPeriod pivot.1)))

private theorem candidate_eq (N : Nat) (state : State) (pivot : Nat × Int)
    (unknown : List Nat) (allowed : Nat) :
    candidateMask N state pivot unknown allowed = restrict (listsAt N state pivot unknown) allowed :=
by
  let check := fun u : Nat => checkedRanks (knownPart state pivot*u) [] (testsAt N state pivot)
  have fold := orbitFold_eq check (anchorOrbit pivot.1) (residue state pivot)
    (rankFit (anchorPeriod pivot.1)) allowed unknown 0
  change _ = (unknown.map (anchorGroup check (anchorOrbit pivot.1) (residue state pivot)
    (rankFit (anchorPeriod pivot.1)))).foldl (step allowed) 0
  rw [← fold]
  unfold candidateMask
  apply congrArg (fun f : Nat → Nat → Nat => unknown.foldl f 0)
  funext found u
  unfold orbitStep
  dsimp only
  split
  · rfl
  · cases h : check u with
    | none =>
      dsimp only [check, knownPart, testsAt] at h
      rw [h]
    | some rs =>
      dsimp only [check, knownPart, testsAt] at h
      rw [h]
      apply congrArg (fun f : Nat → (Nat × Nat) → Nat => (anchorOrbit pivot.1).foldl f found)
      funext acc pair
      cases pair
      rfl

private def familiesAt (N : Nat) (s : State) (rem : List Nat) (pivot : Nat × Int) :=
  listsAt N s pivot (remainingChoices N s pivot.2 rem)

private def partialMask (N : Nat) (s : State) (rem : List Nat) (pivots : State) (a : Nat) :=
  pivots.foldl (fun mask p => if mask=0 then 0 else
    candidateMask N s p (remainingChoices N s p.2 rem) mask) a

private theorem partial_eq (N : Nat) (s : State) (rem : List Nat) (ps : State) (a : Nat) :
    partialMask N s rem ps a = applyMasks (ps.map (familiesAt N s rem)) a := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    have hp : (if a=0 then 0 else candidateMask N s p (remainingChoices N s p.2 rem) a) =
        restrict (familiesAt N s rem p) a := by
      by_cases h : a=0
      · simp [h,restrict_zero]
      · simp [h,candidate_eq,familiesAt]
    change partialMask N s rem ps _ = applyMasks (ps.map (familiesAt N s rem)) _
    dsimp only
    rw [hp]
    exact ih _

private theorem full_sub_selected (N : Nat) (s : State) (rem : List Nat) (chosen : State)
    (members : ∀ p ∈ chosen, p ∈ s) {a b : Nat} (hab : Sub a b) :
    Sub (stateMask N s rem a) (partialMask N s rem chosen b) := by
  change Sub (partialMask N s rem s a) (partialMask N s rem chosen b)
  rw [partial_eq,partial_eq]
  apply selectPivots _ hab
  intro g hg
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
  exact List.mem_map.mpr ⟨p,members p hp,rfl⟩

private def choosePivots {α : Type} : List α → Nat → List α
  | [], _ => []
  | x :: xs, c =>
    let rest := choosePivots xs (c/2)
    if c%2=1 then x :: rest else rest

private theorem choose_mem {α : Type} (xs : List α) (c : Nat) :
    ∀ p ∈ choosePivots xs c, p ∈ xs := by
  induction xs generalizing c with
  | nil => simp [choosePivots]
  | cons x xs ih =>
    intro p hp
    by_cases active : c%2=1
    · simp only [choosePivots,if_pos active,List.mem_cons] at hp
      rcases hp with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ h)
    · simp only [choosePivots,if_neg active] at hp
      exact List.mem_cons_of_mem _ (ih _ _ hp)

private def parameters : Nat → Nat
  | 2 => 0xb10001044200082110001004020801f1000103c20008351000101c10010131000101420008291000100c08020271000100c200083d10001034100101b10001064200083110001004040402f1000105c20008051000102c10010231000103420008391000100408020371000102c200080d10001004100102b10001004200080110001000000003f1000107c20008151000103c10010331000105420008091000101c08020071000104c200081d10001014100103b1000102420008111000100c040400f1000101c20008251000100c10010031000107420008191000101408020171000106c200082d10001024100100b10001044200082110001004020801f1000103c200083510001
  | 3 => 0x2c1440107c510040506c0309851004221440104c1b00c0e144010dc510040100c1b0d4510040d144010441b00c4a14401118510040406c03134510044014401014090243e14401130510040b06c0307451004191440101c1b00c3b1440112451004010240911c510043a144010381b00c41144010f4510040106c030a45100401144010000000050144010a0510041a06c030505100410144010341b00c17144010285100408024090205100416144010501b00c38144010d0510041006c03014510041314401010090241114401010510041706c0302c5100407144010281b00c4414401070510040200c1b0685100443144010201b00c2f144010ac510041606c030c8510042514401
  | 5 => 0x12064051c87d004481f4010ac7d004791f40105419014451f40110c7d004581f4011947d004010141918c7d004571f4011b07d004061f40104c190144f1f40101c7d004671f4011587d00411064050247d0044d1f4011247d0045b1f401034190140e1f4010bc7d004121f4010547d00401064051787d0042a1f4010fc7d004011f401000000007c1f4010f87d004531f40107c7d00418064051a07d0046b1f4011387d0046f1f40103019014221f4010d07d004301f4011d07d004080640509c7d004161f4011d87d0042e1f40101819014771f4010447d004261f4010687d00404014190607d004251f4010e87d004381f40101019014041f4011487d004351f40102c7d0040706405
  | 7 => 0x301c0703431004030c40105c31004130c40104831004160c4010080701c140c40104431004020c4010bc31004200c401074310040501c0706c310041f0c401078310041a0c4010b831004240c4010100701c220c4010b431004090c401014310040b0c4010ac310040101c070a4310040a0c40109431004210c40106431004010c40100000000300c40106031004100c40103031004270c401020310040601c0701831004260c4010b031004280c401010310040f0c40100c0701c0d0c40100c31004170c40104c31004120c401058310040201c0705031004110c401008310042f0c401080310041d0c4010140701c1b0c40107c310041e0c401068310042e0c401090310040401c07
  | 11 => 0x531e401164790040402c0b15c79004521e4011d479004601e40103479004091e401038790045c1e4011d079004641e4010180b02c621e4011cc79004331e40112879004391e4010d479004711e401068790041c1e4011bc790040102c0b1b4790041b1e4011a879004341e40119479004611e40116c79004511e4010f479004011e40100000000781e4010f079004281e40107879004181e40105079004451e40103c790045e1e401030790040a02c0b028790045d1e40117c79004081e40111079004401e4010bc79004461e40101879004171e4010140b02c151e401014790041d1e4011ac79004701e4011b079004191e40101079004271e401088790040702c0b08079004261e401
  | 13 => 0x1d2a401014a9004292a401094a90043c2a4010f8a9004232a40128ca9004902a40101c0d0348e2a401288a9004932a401248a9004a12a401174a9004592a4010bca90040a2a401128a90047c2a401274a9004010340d26ca90047b2a401044a90045e2a401250a9004912a401234a9004222a4011fca9004712a401154a9004012a40100000000a82a401150a9004382a4010a8a9004872a401070a9004182a401054a90044b2a401260a90042e2a401038a90040c0340d030a90042d2a40117ca90049f2a4011e8a9004502a401130a9004082a40105ca9004162a40101ca90041b2a4010180d034192a401018a9004862a4011aca90046d2a401210a9004802a401290a90048c2a401
  | 17 => 0x1004840102411044fe48401461210041c484011a9210040a4840107d21004b6484012f521004b94840145521004584840117121004ea4840127d21004d54840144521004010441143d21004d4484010f921004594840142521004b8484010752100501484013f5210047c484013c5210043a4840136521004c14840124521004014840100000001204840124121004604840112121004e7484010c121004a54840109121004204840141121004694840106121004c84840138d210044d48401049210041004411041210044c4840120921004374840131521004c948401031210046848401191210046b484014092100517484012dd210050548401025210042348401020110442148401
  | 19 => 0xc45a40137d69004ba5a40113d69004c65a40157569004f95a4013d5690046b5a4011f569004825a401569690049d5a40145d69004565a40155d690040104c1355569004555a40127969005515a40120569004fa5a40152d69004c55a40151569005415a4014f169005025a4014b569005215a40143d69004f15a4012d569004015a40100000001685a4012d169004785a40116969004485a4010f169004675a4010b569004285a40109169004a45a401079690046f5a4013a169004185a40132d69005145a401051690041204c1304969005135a40114969004cc5a40103d69004e75a4013b169004fe5a4011d169004705a40103169004a35a40146969004af5a40122969004a55a401
  | 23 => 0x189844016161100601844013e211005008440130a11004498440159e110046284401752110047f844017ee110040105c177e6110047e8440148e110056a8440124e11004f9844017c21100584844012f611005978440179611005e1844010d611005268440173e110057a844016e6110046a8440163611005618440142611004018440100000002108440142211004b08440121211005a78440116211004978440110a11004eb844017721100430844010b2110047a84401552110048d844010861100518844015fa11004a7844013ba110059384401062110041605c1705a1100592844010f611005af844012aa11005c88440153e110051184401466110041084401232110048884401
  | 29 => 0x331d240175b4900433d24012e34900670d2401cb749004010741dcaf490066fd2401ba349005d7d2401c9b4900500d24017c74900721d2401c7f4900698d240180b4900463d24015c34900711d2401c374900687d2401c0f4900499d2401bd749004bbd2401b8349006d1d2401af749006a1d24019df4900631d24016974900401d24010000000348d24016934900518d240134b49004a8d24012334900478d24011a7490068ed240115349006b0d240111b49004c2d24010f34900438d240176749006e6d240151f49004b1d24010ab4900428d24015634900649d240108f4900572d240118749004dad240107b490041c0741d07349004d9d2401a474900716d24015cf4900418d2401
  | 31 => 0x293f04016a3c1004e9f0401e8fc10040107c1fe87c1004e8f040119fc1004b2f0401097c10055af0401e67c100649f0401cfbc10070af0401e47c10065ff040142fc100750f0401e17c100781f040133bc10044af0401dc7c1006bbf0401d87c100616f0401d27c10059cf0401c87c100701f0401b47c100681f0401787c100401f040100000003c0f0401783c100540f04013c3c1004c0f0401283c100625f04011e3c1005abf0401183c100506f0401143c100777f0401bcfc100440f04010f3c100471f0401adbc100562f04010c3c1004b7f040120fc100578f04010a3c100667f0401e73c10070ff0401d6bc1006d9f0401083c10041e07c1f07bc1006d8f0401867c10052ef0401
  | _ => 0

private def rankIndex : Nat → Nat → Nat
  | 2, modulus => match modulus with
    | 3 => 0
    | 5 => 1
    | 7 => 2
    | 9 => 3
    | 11 => 4
    | 13 => 5
    | 17 => 6
    | 19 => 7
    | 23 => 8
    | 25 => 9
    | 27 => 10
    | 29 => 11
    | 31 => 12
    | 49 => 15
    | 81 => 16
    | 121 => 17
    | 125 => 18
    | 169 => 19
    | 289 => 20
    | 361 => 21
    | 529 => 22
    | 841 => 23
    | 961 => 24
    | _ => 255
  | 3, modulus => match modulus with
    | 2 => 0
    | 4 => 1
    | 5 => 2
    | 7 => 3
    | 8 => 4
    | 11 => 5
    | 13 => 6
    | 16 => 7
    | 17 => 8
    | 19 => 9
    | 23 => 10
    | 25 => 11
    | 29 => 12
    | 31 => 13
    | 32 => 14
    | 49 => 17
    | 64 => 18
    | 121 => 19
    | 125 => 20
    | 169 => 21
    | 289 => 22
    | 361 => 23
    | 529 => 24
    | 841 => 25
    | 961 => 26
    | _ => 255
  | 23, modulus => match modulus with
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 5 => 3
    | 7 => 4
    | 8 => 5
    | 9 => 6
    | 11 => 7
    | 13 => 8
    | 16 => 9
    | 17 => 10
    | 19 => 11
    | 25 => 12
    | 27 => 13
    | 29 => 14
    | 31 => 15
    | 32 => 16
    | 49 => 19
    | 64 => 20
    | 81 => 21
    | 121 => 22
    | 125 => 23
    | 169 => 24
    | 289 => 25
    | 361 => 26
    | 841 => 27
    | 961 => 28
    | _ => 255
  | 11, modulus => match modulus with
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 5 => 3
    | 7 => 4
    | 8 => 5
    | 9 => 6
    | 13 => 7
    | 16 => 8
    | 17 => 9
    | 19 => 10
    | 23 => 11
    | 25 => 12
    | 27 => 13
    | 29 => 14
    | 31 => 15
    | 32 => 16
    | 49 => 19
    | 64 => 20
    | 81 => 21
    | 125 => 22
    | 169 => 23
    | 289 => 24
    | 361 => 25
    | 529 => 26
    | 841 => 27
    | 961 => 28
    | _ => 255
  | 13, modulus => match modulus with
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 5 => 3
    | 7 => 4
    | 8 => 5
    | 9 => 6
    | 11 => 7
    | 16 => 8
    | 17 => 9
    | 19 => 10
    | 23 => 11
    | 25 => 12
    | 27 => 13
    | 29 => 14
    | 31 => 15
    | 32 => 16
    | 49 => 19
    | 64 => 20
    | 81 => 21
    | 121 => 22
    | 125 => 23
    | 289 => 24
    | 361 => 25
    | 529 => 26
    | 841 => 27
    | 961 => 28
    | _ => 255
  | 5, modulus => match modulus with
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 7 => 3
    | 8 => 4
    | 9 => 5
    | 11 => 6
    | 13 => 7
    | 16 => 8
    | 17 => 9
    | 19 => 10
    | 23 => 11
    | 27 => 12
    | 29 => 13
    | 31 => 14
    | 32 => 15
    | 49 => 18
    | 64 => 19
    | 81 => 20
    | 121 => 21
    | 169 => 22
    | 289 => 23
    | 361 => 24
    | 529 => 25
    | 841 => 26
    | 961 => 27
    | _ => 255
  | 7, modulus => match modulus with
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 5 => 3
    | 8 => 4
    | 9 => 5
    | 11 => 6
    | 13 => 7
    | 16 => 8
    | 17 => 9
    | 19 => 10
    | 23 => 11
    | 25 => 12
    | 27 => 13
    | 29 => 14
    | 31 => 15
    | 32 => 16
    | 64 => 19
    | 81 => 20
    | 121 => 21
    | 125 => 22
    | 169 => 23
    | 289 => 24
    | 361 => 25
    | 529 => 26
    | 841 => 27
    | 961 => 28
    | _ => 255
  | 17, modulus => match modulus with
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 5 => 3
    | 7 => 4
    | 8 => 5
    | 9 => 6
    | 11 => 7
    | 13 => 8
    | 16 => 9
    | 19 => 10
    | 23 => 11
    | 25 => 12
    | 27 => 13
    | 29 => 14
    | 31 => 15
    | 32 => 16
    | 49 => 19
    | 64 => 20
    | 81 => 21
    | 121 => 22
    | 125 => 23
    | 169 => 24
    | 361 => 25
    | 529 => 26
    | 841 => 27
    | 961 => 28
    | _ => 255
  | 19, modulus => match modulus with
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 5 => 3
    | 7 => 4
    | 8 => 5
    | 9 => 6
    | 11 => 7
    | 13 => 8
    | 16 => 9
    | 17 => 10
    | 23 => 11
    | 25 => 12
    | 27 => 13
    | 29 => 14
    | 31 => 15
    | 32 => 16
    | 49 => 19
    | 64 => 20
    | 81 => 21
    | 121 => 22
    | 125 => 23
    | 169 => 24
    | 289 => 25
    | 529 => 26
    | 841 => 27
    | 961 => 28
    | _ => 255
  | 29, modulus => match modulus with
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 5 => 3
    | 7 => 4
    | 8 => 5
    | 9 => 6
    | 11 => 7
    | 13 => 8
    | 16 => 9
    | 17 => 10
    | 19 => 11
    | 23 => 12
    | 25 => 13
    | 27 => 14
    | 31 => 15
    | 32 => 16
    | 49 => 19
    | 64 => 20
    | 81 => 21
    | 121 => 22
    | 125 => 23
    | 169 => 24
    | 289 => 25
    | 361 => 26
    | 529 => 27
    | 961 => 28
    | _ => 255
  | 31, modulus => match modulus with
    | 2 => 0
    | 3 => 1
    | 4 => 2
    | 5 => 3
    | 7 => 4
    | 8 => 5
    | 9 => 6
    | 11 => 7
    | 13 => 8
    | 16 => 9
    | 17 => 10
    | 19 => 11
    | 23 => 12
    | 25 => 13
    | 27 => 14
    | 29 => 15
    | 32 => 16
    | 49 => 19
    | 64 => 20
    | 81 => 21
    | 121 => 22
    | 125 => 23
    | 169 => 24
    | 289 => 25
    | 361 => 26
    | 529 => 27
    | 841 => 28
    | _ => 255
  | _, _ => 255

private def rankTable (p m : Nat) : Nat × Nat :=
  let entry := (tablesFor p).getD (rankIndex p m) (0,0,0)
  entry.2

private def options : Nat → Nat → List Nat
  | 3, gap =>
    if gap ≤ 4 then [1]
    else if gap ≤ 6 then [1, 5]
    else if gap ≤ 10 then [1, 7, 5, 35]
    else if gap ≤ 12 then [1, 7, 5, 35, 11, 77, 55, 385]
    else if gap ≤ 16 then [1, 7, 5, 35, 13, 91, 65, 455, 11, 77, 55, 385, 143, 1001, 715, 5005]
    else if gap ≤ 18 then [1, 17, 7, 119, 5, 85, 35, 595, 13, 221, 91, 1547, 65, 1105, 455, 7735, 11, 187, 77, 1309, 55, 935, 385, 6545, 143, 2431, 1001, 17017, 715, 12155, 5005, 85085]
    else if gap ≤ 24 then [1, 19, 17, 323, 7, 133, 119, 2261, 5, 95, 85, 1615, 35, 665, 595, 11305, 13, 247, 221, 4199, 91, 1729, 1547, 29393, 65, 1235, 1105, 20995, 455, 8645, 7735, 146965, 11, 209, 187, 3553, 77, 1463, 1309, 24871, 55, 1045, 935, 17765, 385, 7315, 6545, 124355, 143, 2717, 2431, 46189, 1001, 19019, 17017, 323323, 715, 13585, 12155, 230945, 5005, 95095, 85085, 1616615]
    else if gap ≤ 28 then [1, 19, 17, 323, 7, 133, 119, 2261, 5, 95, 85, 1615, 35, 665, 595, 11305, 25, 475, 425, 8075, 175, 3325, 2975, 56525, 13, 247, 221, 4199, 91, 1729, 1547, 29393, 65, 1235, 1105, 20995, 455, 8645, 7735, 146965, 325, 6175, 5525, 104975, 2275, 43225, 38675, 734825, 11, 209, 187, 3553, 77, 1463, 1309, 24871, 55, 1045, 935, 17765, 385, 7315, 6545, 124355, 275, 5225, 4675, 88825, 1925, 36575, 32725, 621775, 143, 2717, 2431, 46189, 1001, 19019, 17017, 323323, 715, 13585, 12155, 230945, 5005, 95095, 85085, 1616615, 3575, 67925, 60775, 1154725, 25025, 475475, 425425, 8083075]
    else if gap ≤ 30 then [1, 29, 19, 551, 17, 493, 323, 9367, 7, 203, 133, 3857, 119, 3451, 2261, 65569, 5, 145, 95, 2755, 85, 2465, 1615, 46835, 35, 1015, 665, 19285, 595, 17255, 11305, 327845, 25, 725, 475, 13775, 425, 12325, 8075, 234175, 175, 5075, 3325, 96425, 2975, 86275, 56525, 1639225, 13, 377, 247, 7163, 221, 6409, 4199, 121771, 91, 2639, 1729, 50141, 1547, 44863, 29393, 852397, 65, 1885, 1235, 35815, 1105, 32045, 20995, 608855, 455, 13195, 8645, 250705, 7735, 224315, 146965, 4261985, 325, 9425, 6175, 179075, 5525, 160225, 104975, 3044275, 2275, 65975, 43225, 1253525, 38675, 1121575, 734825, 21309925, 11, 319, 209, 6061, 187, 5423, 3553, 103037, 77, 2233, 1463, 42427, 1309, 37961, 24871, 721259, 55, 1595, 1045, 30305, 935, 27115, 17765, 515185, 385, 11165, 7315, 212135, 6545, 189805, 124355, 3606295, 275, 7975, 5225, 151525, 4675, 135575, 88825, 2575925, 1925, 55825, 36575, 1060675, 32725, 949025, 621775, 18031475, 143, 4147, 2717, 78793, 2431, 70499, 46189, 1339481, 1001, 29029, 19019, 551551, 17017, 493493, 323323, 9376367, 715, 20735, 13585, 393965, 12155, 352495, 230945, 6697405, 5005, 145145, 95095, 2757755, 85085, 2467465, 1616615, 46881835, 3575, 103675, 67925, 1969825, 60775, 1762475, 1154725, 33487025, 25025, 725725, 475475, 13788775, 425425, 12337325, 8083075, 234409175]
    else [1, 31, 29, 899, 19, 589, 551, 17081, 17, 527, 493, 15283, 323, 10013, 9367, 290377, 7, 217, 203, 6293, 133, 4123, 3857, 119567, 119, 3689, 3451, 106981, 2261, 70091, 65569, 2032639, 5, 155, 145, 4495, 95, 2945, 2755, 85405, 85, 2635, 2465, 76415, 1615, 50065, 46835, 1451885, 35, 1085, 1015, 31465, 665, 20615, 19285, 597835, 595, 18445, 17255, 534905, 11305, 350455, 327845, 10163195, 25, 775, 725, 22475, 475, 14725, 13775, 427025, 425, 13175, 12325, 382075, 8075, 250325, 234175, 7259425, 175, 5425, 5075, 157325, 3325, 103075, 96425, 2989175, 2975, 92225, 86275, 2674525, 56525, 1752275, 1639225, 50815975, 13, 403, 377, 11687, 247, 7657, 7163, 222053, 221, 6851, 6409, 198679, 4199, 130169, 121771, 3774901, 91, 2821, 2639, 81809, 1729, 53599, 50141, 1554371, 1547, 47957, 44863, 1390753, 29393, 911183, 852397, 26424307, 65, 2015, 1885, 58435, 1235, 38285, 35815, 1110265, 1105, 34255, 32045, 993395, 20995, 650845, 608855, 18874505, 455, 14105, 13195, 409045, 8645, 267995, 250705, 7771855, 7735, 239785, 224315, 6953765, 146965, 4555915, 4261985, 132121535, 325, 10075, 9425, 292175, 6175, 191425, 179075, 5551325, 5525, 171275, 160225, 4966975, 104975, 3254225, 3044275, 94372525, 2275, 70525, 65975, 2045225, 43225, 1339975, 1253525, 38859275, 38675, 1198925, 1121575, 34768825, 734825, 22779575, 21309925, 660607675, 11, 341, 319, 9889, 209, 6479, 6061, 187891, 187, 5797, 5423, 168113, 3553, 110143, 103037, 3194147, 77, 2387, 2233, 69223, 1463, 45353, 42427, 1315237, 1309, 40579, 37961, 1176791, 24871, 771001, 721259, 22359029, 55, 1705, 1595, 49445, 1045, 32395, 30305, 939455, 935, 28985, 27115, 840565, 17765, 550715, 515185, 15970735, 385, 11935, 11165, 346115, 7315, 226765, 212135, 6576185, 6545, 202895, 189805, 5883955, 124355, 3855005, 3606295, 111795145, 275, 8525, 7975, 247225, 5225, 161975, 151525, 4697275, 4675, 144925, 135575, 4202825, 88825, 2753575, 2575925, 79853675, 1925, 59675, 55825, 1730575, 36575, 1133825, 1060675, 32880925, 32725, 1014475, 949025, 29419775, 621775, 19275025, 18031475, 558975725, 143, 4433, 4147, 128557, 2717, 84227, 78793, 2442583, 2431, 75361, 70499, 2185469, 46189, 1431859, 1339481, 41523911, 1001, 31031, 29029, 899899, 19019, 589589, 551551, 17098081, 17017, 527527, 493493, 15298283, 323323, 10023013, 9376367, 290667377, 715, 22165, 20735, 642785, 13585, 421135, 393965, 12212915, 12155, 376805, 352495, 10927345, 230945, 7159295, 6697405, 207619555, 5005, 155155, 145145, 4499495, 95095, 2947945, 2757755, 85490405, 85085, 2637635, 2467465, 76491415, 1616615, 50115065, 46881835, 1453336885, 3575, 110825, 103675, 3213925, 67925, 2105675, 1969825, 61064575, 60775, 1884025, 1762475, 54636725, 1154725, 35796475, 33487025, 1038097775, 25025, 775775, 725725, 22497475, 475475, 14739725, 13788775, 427452025, 425425, 13188175, 12337325, 382457075, 8083075, 250575325, 234409175, 7266684425]
  | 4, gap =>
    if gap ≤ 4 then [1]
    else if gap ≤ 6 then [1, 5]
    else if gap ≤ 12 then [1, 7, 5, 35]
    else if gap ≤ 16 then [1, 7, 5, 35, 13, 91, 65, 455]
    else if gap ≤ 18 then [1, 17, 7, 119, 5, 85, 35, 595, 13, 221, 91, 1547, 65, 1105, 455, 7735]
    else if gap ≤ 24 then [1, 19, 17, 323, 7, 133, 119, 2261, 5, 95, 85, 1615, 35, 665, 595, 11305, 13, 247, 221, 4199, 91, 1729, 1547, 29393, 65, 1235, 1105, 20995, 455, 8645, 7735, 146965]
    else if gap ≤ 28 then [1, 19, 17, 323, 7, 133, 119, 2261, 5, 95, 85, 1615, 35, 665, 595, 11305, 25, 475, 425, 8075, 175, 3325, 2975, 56525, 13, 247, 221, 4199, 91, 1729, 1547, 29393, 65, 1235, 1105, 20995, 455, 8645, 7735, 146965, 325, 6175, 5525, 104975, 2275, 43225, 38675, 734825]
    else if gap ≤ 30 then [1, 29, 19, 551, 17, 493, 323, 9367, 7, 203, 133, 3857, 119, 3451, 2261, 65569, 5, 145, 95, 2755, 85, 2465, 1615, 46835, 35, 1015, 665, 19285, 595, 17255, 11305, 327845, 25, 725, 475, 13775, 425, 12325, 8075, 234175, 175, 5075, 3325, 96425, 2975, 86275, 56525, 1639225, 13, 377, 247, 7163, 221, 6409, 4199, 121771, 91, 2639, 1729, 50141, 1547, 44863, 29393, 852397, 65, 1885, 1235, 35815, 1105, 32045, 20995, 608855, 455, 13195, 8645, 250705, 7735, 224315, 146965, 4261985, 325, 9425, 6175, 179075, 5525, 160225, 104975, 3044275, 2275, 65975, 43225, 1253525, 38675, 1121575, 734825, 21309925]
    else [1, 31, 29, 899, 19, 589, 551, 17081, 17, 527, 493, 15283, 323, 10013, 9367, 290377, 7, 217, 203, 6293, 133, 4123, 3857, 119567, 119, 3689, 3451, 106981, 2261, 70091, 65569, 2032639, 5, 155, 145, 4495, 95, 2945, 2755, 85405, 85, 2635, 2465, 76415, 1615, 50065, 46835, 1451885, 35, 1085, 1015, 31465, 665, 20615, 19285, 597835, 595, 18445, 17255, 534905, 11305, 350455, 327845, 10163195, 25, 775, 725, 22475, 475, 14725, 13775, 427025, 425, 13175, 12325, 382075, 8075, 250325, 234175, 7259425, 175, 5425, 5075, 157325, 3325, 103075, 96425, 2989175, 2975, 92225, 86275, 2674525, 56525, 1752275, 1639225, 50815975, 13, 403, 377, 11687, 247, 7657, 7163, 222053, 221, 6851, 6409, 198679, 4199, 130169, 121771, 3774901, 91, 2821, 2639, 81809, 1729, 53599, 50141, 1554371, 1547, 47957, 44863, 1390753, 29393, 911183, 852397, 26424307, 65, 2015, 1885, 58435, 1235, 38285, 35815, 1110265, 1105, 34255, 32045, 993395, 20995, 650845, 608855, 18874505, 455, 14105, 13195, 409045, 8645, 267995, 250705, 7771855, 7735, 239785, 224315, 6953765, 146965, 4555915, 4261985, 132121535, 325, 10075, 9425, 292175, 6175, 191425, 179075, 5551325, 5525, 171275, 160225, 4966975, 104975, 3254225, 3044275, 94372525, 2275, 70525, 65975, 2045225, 43225, 1339975, 1253525, 38859275, 38675, 1198925, 1121575, 34768825, 734825, 22779575, 21309925, 660607675]
  | 5, gap =>
    if gap ≤ 4 then [1]
    else if gap ≤ 6 then [1, 5]
    else if gap ≤ 16 then [1, 7, 5, 35]
    else if gap ≤ 18 then [1, 17, 7, 119, 5, 85, 35, 595]
    else if gap ≤ 24 then [1, 19, 17, 323, 7, 133, 119, 2261, 5, 95, 85, 1615, 35, 665, 595, 11305]
    else if gap ≤ 28 then [1, 19, 17, 323, 7, 133, 119, 2261, 5, 95, 85, 1615, 35, 665, 595, 11305, 25, 475, 425, 8075, 175, 3325, 2975, 56525]
    else if gap ≤ 30 then [1, 29, 19, 551, 17, 493, 323, 9367, 7, 203, 133, 3857, 119, 3451, 2261, 65569, 5, 145, 95, 2755, 85, 2465, 1615, 46835, 35, 1015, 665, 19285, 595, 17255, 11305, 327845, 25, 725, 475, 13775, 425, 12325, 8075, 234175, 175, 5075, 3325, 96425, 2975, 86275, 56525, 1639225]
    else [1, 31, 29, 899, 19, 589, 551, 17081, 17, 527, 493, 15283, 323, 10013, 9367, 290377, 7, 217, 203, 6293, 133, 4123, 3857, 119567, 119, 3689, 3451, 106981, 2261, 70091, 65569, 2032639, 5, 155, 145, 4495, 95, 2945, 2755, 85405, 85, 2635, 2465, 76415, 1615, 50065, 46835, 1451885, 35, 1085, 1015, 31465, 665, 20615, 19285, 597835, 595, 18445, 17255, 534905, 11305, 350455, 327845, 10163195, 25, 775, 725, 22475, 475, 14725, 13775, 427025, 425, 13175, 12325, 382075, 8075, 250325, 234175, 7259425, 175, 5425, 5075, 157325, 3325, 103075, 96425, 2989175, 2975, 92225, 86275, 2674525, 56525, 1752275, 1639225, 50815975]
  | 6, gap =>
    if gap ≤ 6 then [1]
    else if gap ≤ 16 then [1, 7]
    else if gap ≤ 18 then [1, 17, 7, 119]
    else if gap ≤ 28 then [1, 19, 17, 323, 7, 133, 119, 2261]
    else if gap ≤ 30 then [1, 29, 19, 551, 17, 493, 323, 9367, 7, 203, 133, 3857, 119, 3451, 2261, 65569]
    else [1, 31, 29, 899, 19, 589, 551, 17081, 17, 527, 493, 15283, 323, 10013, 9367, 290377, 7, 217, 203, 6293, 133, 4123, 3857, 119567, 119, 3689, 3451, 106981, 2261, 70091, 65569, 2032639]
  | 7, gap =>
    if gap ≤ 16 then [1]
    else if gap ≤ 18 then [1, 17]
    else if gap ≤ 28 then [1, 19, 17, 323]
    else if gap ≤ 30 then [1, 29, 19, 551, 17, 493, 323, 9367]
    else [1, 31, 29, 899, 19, 589, 551, 17081, 17, 527, 493, 15283, 323, 10013, 9367, 290377]
  | 8, gap =>
    if gap ≤ 18 then [1]
    else if gap ≤ 28 then [1, 19]
    else if gap ≤ 30 then [1, 29, 19, 551]
    else [1, 31, 29, 899, 19, 589, 551, 17081]
  | 9, gap =>
    if gap ≤ 28 then [1]
    else if gap ≤ 30 then [1, 29]
    else [1, 31, 29, 899]
  | 10, gap =>
    if gap ≤ 30 then [1]
    else [1, 31]
  | 11, _ => [1]
  | _, _ => []

-- The concrete finite tables preceding this block are generated from the
-- upstream rank words and 35-point geometry. All uses below have a proved
-- fallback to the original arithmetic outside the verified finite domain.
private abbrev PrepFields := Nat × Nat × Nat × Nat × Nat
private abbrev PairRow := Nat × Option PrepFields

private def pivotOwners : List Nat := [2,3,23,11,13,5,7,17,19,29,31]
private def pivotOffsets : List Int := (List.range 71).map fun (n : Nat) => (n:Int)-35

private def fieldsOf (x : PreparedTest) : PrepFields :=
  ⟨(PreparedTest.factor x),(PreparedTest.modulus x),(PreparedTest.deltaInverse x),(PreparedTest.period x),(PreparedTest.table x)⟩

private def ofFields (x : PrepFields) : PreparedTest :=
  PreparedTest.mk x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

private theorem ofFields_fieldsOf (x : PreparedTest) : ofFields (fieldsOf x) = x := by
  cases x
  rfl

private def sourcePair (p q : Nat) (d : Int) : PairRow :=
  (q ^ d.natAbs.factorization q, (prepareTest 36 p q d).map fieldsOf)

private def cachedPair (p q : Nat) (d : Int) : PairRow :=
  let word := parameters q >>> (30 * (d + 35).toNat)
  let g := word % 1024
  let m := (word >>> 10) % 1024
  let inv := (word >>> 20) % 1024
  let (t,table) := rankTable p m
  (g, if t = 0 then none else some ⟨g,m,inv,t,table⟩)

private def cachedOwners : List Nat := [2,3,23,11,13]

private def pairRowOK (p : Nat) : Bool :=
  cachedOwners.all fun q => pivotOffsets.all fun d =>
    d == 0 || cachedPair p q d == sourcePair p q d

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairRow_pass_2 : pairRowOK 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairRow_pass_3 : pairRowOK 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairRow_pass_23 : pairRowOK 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairRow_pass_11 : pairRowOK 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem pairRow_pass_13 : pairRowOK 13 = true := by decide +kernel

private theorem pairRow_pass (p : Nat) (hp : p ∈ cachedOwners) : pairRowOK p = true := by
  simp only [cachedOwners, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact pairRow_pass_2
  · exact pairRow_pass_3
  · exact pairRow_pass_23
  · exact pairRow_pass_11
  · exact pairRow_pass_13

private theorem pivotOffset_mem (d : Int) (ha : -35 ≤ d) (hb : d ≤ 35) :
    d ∈ pivotOffsets := by
  apply List.mem_map.mpr
  refine ⟨(d+35).toNat,List.mem_range.mpr (by omega),?_⟩
  omega

private theorem cachedPair_correct {p q : Nat} {d : Int}
    (hp : p ∈ cachedOwners) (hq : q ∈ cachedOwners)
    (ha : -35 ≤ d) (hb : d ≤ 35) (hn : d ≠ 0) :
    cachedPair p q d = sourcePair p q d := by
  have h := List.all_eq_true.mp (pairRow_pass p hp) q hq
  have v := List.all_eq_true.mp h d (pivotOffset_mem d ha hb)
  simpa [hn] using v

private def safePair (p q : Nat) (d : Int) : PairRow :=
  if p ∈ cachedOwners ∧ q ∈ cachedOwners ∧ -35 ≤ d ∧ d ≤ 35 ∧ d ≠ 0
  then cachedPair p q d else sourcePair p q d

private theorem safePair_eq (p q : Nat) (d : Int) :
    safePair p q d = sourcePair p q d := by
  unfold safePair
  split
  · rename_i h
    exact cachedPair_correct h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  · rfl

private theorem safeFactor_eq (p q : Nat) (d : Int) :
    (safePair p q d).1 = q ^ d.natAbs.factorization q :=
  congrArg Prod.fst (safePair_eq p q d)

private theorem safeTest_eq (p q : Nat) (d : Int) :
    (safePair p q d).2.map ofFields = prepareTest 36 p q d := by
  rw [safePair_eq]
  unfold sourcePair
  cases h : prepareTest 36 p q d with
  | none => rfl
  | some t => simp [ofFields_fieldsOf]

private def sourceChoices (remainder : List Nat) (gap : Nat) : List Nat :=
  divisorChoices (remainder.map fun q => (q,Nat.log q gap))

private def optionsOK : Bool :=
  (List.range 12).all fun len => (List.range 36).all fun gap =>
    decide (len < 3) || (options len gap == sourceChoices (pivotOwners.drop len) gap)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem options_pass : optionsOK = true := by decide +kernel

private def safeChoices (len gap : Nat) (remainder : List Nat) : List Nat :=
  if 3 ≤ len ∧ len < 12 ∧ gap < 36 ∧ remainder = pivotOwners.drop len
  then options len gap else sourceChoices remainder gap

private theorem safeChoices_eq (len gap : Nat) (remainder : List Nat) :
    safeChoices len gap remainder = sourceChoices remainder gap := by
  unfold safeChoices
  split
  · rename_i h
    obtain ⟨h0,h1,h2,rfl⟩ := h
    have h3 := List.all_eq_true.mp options_pass len (List.mem_range.mpr h1)
    have h4 := List.all_eq_true.mp h3 gap (List.mem_range.mpr h2)
    simpa [Nat.not_lt.mpr h0] using h4
  · rfl

private def quickKnown (N : Nat) (state : State) (pivot : Nat × Int) : Nat :=
  if N=36 then ((state.filter (fun a => a.1 != pivot.1)).map
    (fun (q,y) => (safePair pivot.1 q (pivot.2-y)).1)).prod
  else knownPart state pivot

private def quickTests (N : Nat) (state : State) (pivot : Nat × Int) : List PreparedTest :=
  if N=36 then (state.filter (fun a => a.1 != pivot.1)).filterMap
    (fun (q,y) => (safePair pivot.1 q (pivot.2-y)).2.map ofFields)
  else testsAt N state pivot

private def quickChoices (N : Nat) (state : State) (pivot : Int) (rem : List Nat) : List Nat :=
  if N=36 then safeChoices state.length (remainingGap 36 state pivot) rem
  else remainingChoices N state pivot rem

private theorem quickKnown_eq (N : Nat) (s : State) (p : Nat × Int) :
    quickKnown N s p = knownPart s p := by
  unfold quickKnown
  split
  · simp only [safeFactor_eq,knownPart]
  · rfl

private theorem quickTests_eq (N : Nat) (s : State) (p : Nat × Int) :
    quickTests N s p = testsAt N s p := by
  unfold quickTests
  split
  · rename_i h
    subst N
    simp only [safeTest_eq,testsAt]
  · rfl

private theorem quickChoices_eq (N : Nat) (s : State) (p : Int) (rem : List Nat) :
    quickChoices N s p rem = remainingChoices N s p rem := by
  unfold quickChoices
  split
  · rename_i h
    subst N
    rw [safeChoices_eq]
    rfl
  · rfl

private theorem originalPeriod {p : Nat} (hp : p ∈ Owner36OrbitWords.owners) :
    anchorPeriod p = Owner36OrbitWords.period47 p := by
  simp [Owner36OrbitWords.owners] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private def cofactorWord (N : Nat) (s : State) (p : Nat × Int) (u : Nat) : Nat :=
  let value := quickKnown N s p*u
  match checkedRanks value [] (quickTests N s p) with
  | none => 0
  | some rs =>
    let c := value%47
    let bits := Owner36OrbitWords.intersectRanks p.1 c (Owner36OrbitWords.period47 p.1)
      rs (Owner36OrbitWords.word p.1 c 1 0)
    Owner36OrbitWords.rotate47 bits (p.2%47).toNat

private def wordCandidate (N : Nat) (s : State) (p : Nat × Int) (xs : List Nat) (allowed : Nat) : Nat :=
  if p.1 ∈ Owner36OrbitWords.owners then
    Owner36OrbitWords.joinWords allowed (cofactorWord N s p) xs 0
  else candidateMask N s p xs allowed

private theorem wordCandidate_sound (N : Nat) (s : State) (p : Nat × Int) (xs : List Nat) (allowed : Nat) :
    Sub (candidateMask N s p xs allowed) (wordCandidate N s p xs allowed) := by
  unfold wordCandidate
  split
  · rename_i known
    have owner := known
    have periodEq := originalPeriod owner
    rw [candidate_eq]
    intro a included
    obtain ⟨live,g,hg,has⟩ := (restrictSpec _ _ _).mp included
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
    apply Owner36OrbitWords.join_contains (cofactorWord N s p) xs u hu live _ 0
    cases hr : checkedRanks (knownPart s p*u) [] (testsAt N s p) with
    | none => simp [anchorGroup,hr] at has
    | some rs =>
      simp only [anchorGroup,hr] at has
      obtain ⟨pt,hpt,eq⟩ := List.mem_map.mp has
      obtain ⟨mem,fit⟩ := List.mem_filter.mp hpt
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
      have bound := List.mem_range.mp he
      rw [periodEq] at bound
      have fits (t r : Nat) (inside : (t,r) ∈ rs) :
          e%(Owner36OrbitWords.period47 p.1).gcd t = r%(Owner36OrbitWords.period47 p.1).gcd t := by
        rw [← periodEq]
        exact beq_iff_eq.mp (List.all_eq_true.mp fit (t,r) inside)
      let c := (knownPart s p*u)%47
      have hc : c<47 := Nat.mod_lt _ (by decide)
      have initial : (Owner36OrbitWords.word p.1 c 1 0).testBit (((p.1^e%47)*c)%47)=true := by
        simpa only [Nat.mod_one] using Owner36OrbitWords.word_mem owner hc
          (show 1 ∈ Owner36OrbitWords.divisors by decide) bound
      have full := Owner36OrbitWords.intersect_contains rs owner hc bound initial fits
      rw [←eq]
      simp only [cofactorWord,quickKnown_eq,quickTests_eq,hr]
      unfold residue
      dsimp only
      rw [Owner36OrbitWords.translated_index]
      exact Owner36OrbitWords.rotate_contains _ _ _ (by omega) (Nat.mod_lt _ (by decide)) full
  · exact sub_refl _

private def sparsePivot (o : Owner36Mask.Oracle) (v : Owner36Mask.Authentic o)
    (N : Nat) (s : State) (rem : List Nat) (p : Nat × Int) (allowed : Nat) : Nat :=
  if allowed = 0 then 0 else
    let us := quickChoices N s p.2 rem
    let reject := A325480Modular.Cert.rejectedChoices o v s.length us.length p.1
      (quickKnown N s p) (quickTests N s p) us
    if reject = 2^us.length-1 then 0 else
      wordCandidate N s p (Owner36Sparse.exceptions us reject) allowed

private theorem sparsePivot_sound (o : Owner36Mask.Oracle) (v : Owner36Mask.Authentic o)
    (N : Nat) (s : State) (rem : List Nat) (p : Nat × Int) {a b : Nat} (hab : Sub a b) :
    Sub (restrict (familiesAt N s rem p) a) (sparsePivot o v N s rem p b) := by
  let us := remainingChoices N s p.2 rem
  let rejected := A325480Modular.Cert.rejectedChoices o v s.length us.length p.1
    (knownPart s p) (testsAt N s p) us
  have bad (i : Nat) (hi : i < us.length) (hit : rejected.testBit i = true) :
      checkedRanks (knownPart s p * us[i]) [] (testsAt N s p) = none :=
    A325480Modular.Cert.rejectedChoices_sound o v _ _ _ _ _ _ i hi hit
  have reduced := Owner36Sparse.restrict_to_exceptions
    (fun u => checkedRanks (knownPart s p*u) [] (testsAt N s p)) (anchorOrbit p.1)
    (residue s p) (rankFit (anchorPeriod p.1)) us rejected b bad
  apply sub_trans (restrict_mono _ hab)
  unfold sparsePivot
  simp only [quickChoices_eq,quickKnown_eq,quickTests_eq]
  split
  · rename_i zero
    simpa [zero] using restrict_sub (familiesAt N s rem p) b
  · change Sub (restrict (listsAt N s p us) b)
        (if rejected = 2^us.length-1 then 0 else
          wordCandidate N s p (Owner36Sparse.exceptions us rejected) b)
    split
    · rename_i full
      have empty := Owner36Sparse.exceptions_full us
      rw [full,empty] at reduced
      exact reduced
    · apply sub_trans _ (wordCandidate_sound N s p _ b)
      rw [candidate_eq]
      exact reduced

private def sparsePivots (o : Owner36Mask.Oracle) (v : Owner36Mask.Authentic o)
    (N : Nat) (s : State) (rem : List Nat) (ps : State) (b : Nat) : Nat :=
  ps.foldl (fun mask p => sparsePivot o v N s rem p mask) b

private theorem sparsePivots_sound (o : Owner36Mask.Oracle) (v : Owner36Mask.Authentic o)
    (N : Nat) (s : State) (rem : List Nat) (ps : State) {a b : Nat} (hab : Sub a b) :
    Sub (applyMasks (ps.map (familiesAt N s rem)) a) (sparsePivots o v N s rem ps b) := by
  induction ps generalizing a b with
  | nil => exact hab
  | cons p ps ih => exact ih (sparsePivot_sound o v N s rem p hab)

private def projected (N : Nat) (s : State) (rem : List Nat) (allowed code : Nat) :=
  sparsePivots Owner36FullChecks.packedOracle Owner36FullChecks.allAuthentic
    N s rem (choosePivots s code) allowed

private theorem projected_sound (N : Nat) (s : State) (rem : List Nat)
    (code : Nat) {a upper : Nat} (h : Sub a upper) :
    Sub (stateMask N s rem a) (projected N s rem upper code) := by
  apply sub_trans (full_sub_selected N s rem _ (choose_mem s code) h)
  rw [partial_eq]
  exact sparsePivots_sound _ _ _ _ _ _ (sub_refl _)

end AnchorCertificate
end A325480Modular
namespace A325480Modular
open private checkOwnerSeed ownerSeed ownerRemainder siftMask nextMaskStates stateMask
  from OMAReductions.R_oeis_a325480_R1_H3_R2

namespace AnchorCertificate
open Owner36Anchor A325480Modular.Cert

private theorem empty_of_sub {a : Nat} (h : Sub a 0) : a=0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  cases ht : a.testBit j with
  | false => simp
  | true => have := h j ht; simp at this

private def DoneUnder (N : Nat) (rem : List Nat) (s : State) (upper : Nat) : Prop :=
  ∀ actual, Sub actual upper → stateMask N s rem actual = 0 ∨
    siftMask N rem [(s,stateMask N s rem actual)] = []

private theorem expandUnder {N p : Nat} {rem : List Nat} {s : State} {b upper : Nat}
    (h : ∀ x ∈ offsets N, valid N s x = true → DoneUnder N rem ((p,x) :: s) upper)
    (hb : Sub b upper) : siftMask N (p :: rem) [(s,b)] = [] := by
  rw [siftMask_cons,siftMask_split]
  intro t ht
  simp only [nextMaskStates,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.mem_filterMap] at ht
  obtain ⟨x,hx,hx2⟩ := ht
  split at hx2
  · rename_i hv
    split at hx2
    · cases hx2
    · rename_i hne
      cases hx2
      rcases h x hx hv b hb with zero | done
      · exact absurd zero hne
      · exact done
  · cases hx2

def nextChoice (c : Nat) : Nat × Nat :=
  (if c % 2 < 1 then (4,c/2) else (if c % 4 < 2 then (if c % 8 < 4 then (if c % 16 < 8 then (16,c/16) else (if c % 32 < 16 then (if c % 64 < 32 then (if c % 128 < 64 then (7,c/128) else (13,c/128)) else (9,c/64)) else (if c % 64 < 32 then (if c % 128 < 64 then (if c % 256 < 128 then (10,c/256) else (if c % 512 < 256 then (if c % 1024 < 512 then (11,c/1024) else (if c % 2048 < 1024 then (if c % 4096 < 2048 then (24,c/4096) else (15,c/4096)) else (3,c/2048))) else (14,c/512))) else (6,c/128)) else (5,c/64)))) else (1,c/8)) else (if c % 8 < 4 then (if c % 16 < 8 then (12,c/16) else (2,c/16)) else (8,c/8))))

def choice (c : Nat) : Nat := (nextChoice c).1

def advance (c : Nat) : Nat := (nextChoice c).2


/-- Each token selects the pivots needed to bound this node. -/
private def checkUnder (N : Nat) : List Nat → State → Nat → Nat → Option Nat
  | [], s, upper, stream =>
    if projected N s [] upper (choice stream)=0 then some (advance stream) else none
  | p::rem, s, upper, stream =>
    let bound := projected N s (p::rem) upper (choice stream)
    if bound=0 then some (advance stream) else
      chkKids N p (fun child data => checkUnder N rem child bound data) s (offsets N) (advance stream)

private theorem checkUnder_sound (N : Nat) : ∀ (rem : List Nat) (s : State)
    (upper stream tail : Nat), checkUnder N rem s upper stream = some tail →
    DoneUnder N rem s upper
  | [], s, upper, stream, tail, h => by
    rw [checkUnder] at h
    split at h
    · rename_i zero
      intro actual bound
      have hb := projected_sound N s [] (choice stream) bound
      rw [zero] at hb
      exact Or.inl (empty_of_sub hb)
    · cases h
  | p::rem, s, upper, stream, tail, h => by
    rw [checkUnder] at h
    split at h
    · rename_i zero
      intro actual bound
      have hb := projected_sound N s (p::rem) (choice stream) bound
      rw [zero] at hb
      exact Or.inl (empty_of_sub hb)
    · intro actual bound
      apply Or.inr
      apply expandUnder _ (projected_sound N s (p::rem) (choice stream) bound)
      exact chkKids_sound (fun child data tail hchild =>
        checkUnder_sound N rem child _ data tail hchild) _ _ _ h

private def checkSpan (N p : Nat) (rem : List Nat) (i lo hi c : Nat) : Bool :=
  (chkKids N p (fun s data => checkUnder N rem s (2^47-1) data) (seedSt N i)
    ((List.range' lo (hi-lo)).map fun (j : Nat) => (j : Int)-((N-1 : Nat) : Int)) c).isSome

private def span (N p : Nat) (rem : List Nat) (i lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → j < hi → valid N (seedSt N i) ((j : Int)-((N-1 : Nat) : Int)) = true →
    DoneUnder N rem ((p,(j : Int)-((N-1 : Nat) : Int)) :: seedSt N i) (2^47-1)

private theorem span_of {N p : Nat} {rem : List Nat} {i lo hi c : Nat}
    (h : checkSpan N p rem i lo hi c = true) : span N p rem i lo hi := by
  intro j lh hh hv
  obtain ⟨tail,ht⟩ := Option.isSome_iff_exists.mp h
  exact chkKids_sound (fun s d e he => checkUnder_sound N rem s _ d e he) _ _ _ ht _
    (List.mem_map.mpr ⟨j,List.mem_range'_1.mpr ⟨lh,by omega⟩,rfl⟩) hv

private theorem span_append {N p : Nat} {rem : List Nat} {i lo mid hi : Nat}
    (a : span N p rem i lo mid) (b : span N p rem i mid hi) : span N p rem i lo hi := by
  intro j low high hv
  by_cases h : j<mid
  · exact a j low h hv
  · exact b j (by omega) high hv

private theorem finishSeed {N p : Nat} {rem : List Nat} {i : Nat}
    (order : ownerRemainder N = p::rem) (all : span N p rem i 0 (2*N-1)) :
    checkOwnerSeed N i = true := by
  unfold checkOwnerSeed ownerSeed
  by_cases zero : (i : Int)-((N-1 : Nat) : Int) = 0
  · simp only [zero,if_true,siftMask_nil,List.isEmpty_nil]
  · simp only [zero,if_false]
    rw [order]
    have every (x : Int) (hx : x ∈ offsets N) (hv : valid N (seedSt N i) x = true) :
        DoneUnder N rem ((p,x) :: seedSt N i) (2^47-1) := by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact all j (Nat.zero_le _) (List.mem_range.mp hj) hv
    exact List.isEmpty_iff.mpr (expandUnder every (sub_refl _))

end AnchorCertificate
end A325480Modular

namespace A325480Modular.AnchorCertificate
private abbrev Covers36 := span 36 23 [11,13,5,7,17,19,29,31]


private theorem order36 : ownerRemainder 36 = 23 :: [11,13,5,7,17,19,29,31] := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_0_4 : Covers36 25 0 4 :=
  span_of (c := 0x33199cf3cd720e5400025dfdbedbffbedbedb7ff7f3a9ffffffffff7dbedf7ffffffffe97efffbedbeff6fb6fffdffffd4ffffffffefbffb6db7ffffffff49fdfffff7fb6fffdf7ffefffffba69fffffffedf7fffff7ffffffffe9527bf77fffffb7dbfdb7fbfeefffff3498a4a69299293fffd7fbedb6db6db6ffffe3d209a40031cd1c873cf2663e4c4800639504873cf3cf23b2b) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_4_10 : Covers36 25 4 10 :=
  span_of (c := 0x301801c8e40c3999bffffffffedb6db6dfefffffc1d9189006198e5cb90729200e04980c00e4721c819998f95e990198cce79e6fffffbbffffedf6dfffffdff7ffffd72037200fff17fbedb6db6da7ff7f1dcc587359339e79e5406e401c091498f93933e57fff77fffffb6db7ffffbfeefffff20e54800c09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_10_13 : Covers36 25 10 13 :=
  span_of (c := 0xe1c47ffffe3edfffffdfedfffff8fe30711ffffdf9fffffbfdbfffff7e7ffb900391c80ffff77fdfadb6db6ff6873f0391cffffffffffffff7dfffffffffe00ecdf8000000004d95dfff8f1ffdfffb7dff8ffff1e3c7c01d9199cf3cc9720e46003027f01cd64ce79e797203711fdfffff5fefb6dfedffffffe01802c59) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_13_17 : Covers36 25 13 17 :=
  span_of (c := 0xe70e0190039063ffffffffffffaff7ffffe7efc00cc85d9b276599bbbb3f3e7c603c7fff8fffbfffdffdf7fffbfeefff38fb99cf3cd970593005dddd893f27c0593599cf3cf2a40600000000000595b4c8c07ffffff8fffff7ff7dfffeff8f1ff83801c8e40c7fffefffffffffb7fffffffff801d9bb2bb5e99) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_17_20 : Covers36 25 17 20 :=
  span_of (c := 0x3fe7ff31ffc5888888888888ffdfff6dbedefffffffff3835d888d8888888fffbfffdb6defffffffff0037003198181d93bb23e6cf4cfe3fe4cfb8666c8c478fbffff7ffeffff7ff7bffdffe00039e6f23034902eeeeeeef4cf73870180060c703b3bb5d95e99) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_20_23 : Covers36 25 20 23 :=
  span_of (c := 0x199111111111111b6db6da344444444444ff3fccddcccc66676237622362222222016db43fffbfe000ccc67cf3c9a4e64cc0cbbbb2766ccd8f4c9f33fff18cce48cccc9933088888888888888dddd9cb6da3ffff000067cf27c8c7642c5ddd9bb37777624cf9ffffb3cc646764b33111bb1111bbbb1bbbffbffedbff7ffb80003373cf222222222223ffffbb9ffb7bf7fff00039181ac0597659) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_23_26 : Covers36 25 23 26 :=
  span_of (c := 0x1fcc9f33fccd762222223c44222222234468888888888f1e39c7ccc67623776222222222222296db40ee39c00cf327647cf2724cc2222222222222221c16db4ee000019981daeec679ccd9b3b589a4f99f110884444444688db6da22344422222222110884444444688db6da223444222223fb99fe3e7c666622222222222222222016da0fff3f00033319f3c99866616bbbbbb3b5ddde99) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_26_27 : Covers36 25 26 27 :=
  span_of (c := 0x333771999fe333e6665dddd8dddddddd888889c168003ffffffffff926611111111111111111112c0a0007000e3198888888888888888889405a001c003c939230632c01c00007001cc09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_27_28 : Covers36 25 27 28 :=
  span_of (c := 0x67cfcff33e667cc677777777777622222222116db4001c0032eeeeeeeeeeeeec44444205a000ffffffffffe931111b11b111111111b1bb014001c0038ccf9198888888888888888888402d001c003a4998c4909000c09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_28_29 : Covers36 25 28 29 :=
  span_of (c := 0x39f148f99f92e326bbbbbbbbb11111111110b6da000000ccc31b11bbbb11b111b11bbb00a001c0039cd91f23e444444444442111111005a030e001ce4c444444444444000000e001c318b1800fc000140070c09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_29_31 : Covers36 25 29 31 :=
  span_of (c := 0x71919b3b19e632663b3e33633339276bb2667676760000016d07efff77fffbff98490b3efff73fffdbfdbfffffefdffff999b336bd33ccc3fcccccccccec6665dddd8dddddddd88888805a003bffffffffff3e4ecf9331111111111111111111002807fddffefffee3111111111111110200003ffffffffffffff64eeec1a4800ff9fffedb6df6dfffbf9fffcc09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_31_33 : Covers36 25 31 33 :=
  span_of (c := 0x177eeeccffbbbf7776323b1360000005a01fffffffffffffff49d93e4ccec8c666060666663e566cdf1938cfe676666327dcced777777777777760800003fffffffffffffcc9810001002807fffffffffffffff33e46660000002d03ffffffffffffffff266306120066409) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_33_34 : Covers36 25 33 34 :=
  span_of (c := 0xcf000500000e5dd8cddfe6000000000003ddd9dd80000005a01fffffffffffffff24ccf91998000000b403fffffeffbbffffe49c918349000c09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_34_37 : Covers36 25 34 37 :=
  span_of (c := 0x58cd800000000cc9dd8cf19bb000000000000d66ecc6666765c999c9318ccc2c81b930f90919e322cddddfe321919f763364931f20000000a05ddffffffffffffffcccc0000005a07fffffffffffffffe4c0000016da1fffffffffffffffcc60c6007fffffffedb6db6dffffffffffcc09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_37_39 : Covers36 25 37 39 :=
  span_of (c := 0x7eeeec998cdfbf766cf80000116db401fffffffffff3a4d99b3cf3c9ac998000040b6da07fffffffffffff24cc62484801644dd8cdddddddd9b3f7777cccc6600002ec2da01ffffffffffffff3e79a4666000000b6d00fffffffffffff24f323001ffffbafffffefe7fffffffffff98c00309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_39_42 : Covers36 25 39 42 :=
  span_of (c := 0xbe32bf633633ece9333e330e9e693319980008888885b6db441fffffffffeee4998c18c004b99fbbbbb3319ef7f8ccccec666600002220b6da02efffffffffff18c630ffffffffffffffffffffffffffffffe603b2613676763263276336b199f199c9e791f26666319987ffffffffffffffffffffffffffffffe60666609) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_42_45 : Covers36 25 42 45 :=
  span_of (c := 0x1633eeeecd7480005b6db6da2008887ffff52198cc00bb111111111b6da222222222223ffffffffa69f4f330f8c66030313676195867fe7dcc7f8002eeec4444446eda22222362236223f8fffff4d34d2e3f4f27ffe18c0b233eef9ddf3b0000000000efd67fccfff4fa4cf9998c6303019d9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_45_48 : Covers36 25 45 48 :=
  span_of (c := 0x39dd93f66ff331ccd4d3dfd3ccc3e0cf81826ee9ccd8cdfb0002db56db6d00444447ffffe0008888446db6db688888444447fffffc67ff53e9e7f8f9f7ff987166e9b0000005002cecdb8c98000844446db6db4444444444447ffffe633319d34d34d349f386ff81859) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_48_50 : Covers36 25 48 50 :=
  span_of (c := 0xecddddf19bf19bd34fa69a69eff98c044442222111111b688d1111111111ffffcffff81d9ba690000000004c9ddf37f4802c44444236db68db44444222223fffffb02c23622111b6db6d1111111111111ff8f119a7fa40bbbbbb11111bb6db6d11bb11111111ffffffa69f4f7f498042222222344688da2223444222223ffffd3fd2311fffffffff1f7db7fffffffffffcc759) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_50_54 : Covers36 25 50 54 :=
  span_of (c := 0x176327f9f3022222111b6db6db6db444444444447899a4a9f4ff4d3fff4f31f3e319fe27d9016db6db6db6db6d00889bbf3333a45d8888d8d8d8db6db6dbb6c4446c44444444e9a7fa69a7d3e9e31b84444444444444446db6d1111111111111111a993ffbfb3cf86666749c9e7d34d34d369b4d34d2663e724cce1aec64fdccccc7e9a69a69efe9e31b8111110888d11111ab4468888888888ffff3e63e709) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_54_58 : Covers36 25 54 58 :=
  span_of (c := 0x5f30f99ffe9534fa7fa69f4d34bf719f31f3037fe97a7d267d2a69a69a798ccc444444444688db6db6da2222222222193cc279fe4cdfff4d2f4d3cd3e9a79a7fe6e1111111111b6db6db6db6d11111111111f18cec8cf044446db46db6db6db6d11111111e7718e9534f534d34d34d34d364c66724e93d9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_58_60 : Covers36 25 58 60 :=
  span_of (c := 0xe222a36db6db6db6db6da22088f10888db6db6db6db6db6888888899fffd34d2a54fa69f4bff4fa4dcccc2444236db6db6db6db6db468885ee4f1362222236db6db6db6db6d11111111e7d8888888db6db6db6db6da222222227c9aa65f9fcb9e6eeeeeeeeeeeedb6db6db77777777623cf3776377777776edb6db6dbbbb1bbbb11e79e5c9888888888db6db6db6db6da2222222e79110888db68db6db6db6db68888889c89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span25_60_71 : Covers36 25 60 71 :=
  span_of (c := 0x19b9fa69a69a7fbbbbbbbbbbb6db6db6db777777776a7df4d3fd3e9f4f3e359) (by decide +kernel)

private theorem seed25 : checkOwnerSeed 36 25 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append span25_0_4 span25_4_10) (span_append span25_10_13 (span_append span25_13_17 span25_17_20))) (span_append (span_append span25_20_23 (span_append span25_23_26 span25_26_27)) (span_append span25_27_28 (span_append span25_28_29 span25_29_31)))) (span_append (span_append (span_append span25_31_33 (span_append span25_33_34 span25_34_37)) (span_append span25_37_39 (span_append span25_39_42 span25_42_45))) (span_append (span_append span25_45_48 (span_append span25_48_50 span25_50_54)) (span_append span25_54_58 (span_append span25_58_60 span25_60_71)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_0_3 : Covers36 26 0 3 :=
  span_of (c := 0xe4331b90e4e792cf3c8033024b26e5c87273c9cf3401c97ffff7dffdbfdb7df7fbfffdc12331b90e4e7929e7fbbfeffffff6df7fbfff77fdfa039a5fffefbffbefb6dbeff7fff859) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_3_4 : Covers36 26 3 4 :=
  span_of (c := 0x1fff6fb6ffefb6fb6fffdfcea7ffd6fbedbfdb6dbedf7fe1e91dcffffefb6ff6dbfdfebffffa7fffffffffffffb6fbfffffffff243ffffffffeff7df7dfffffffffb92534fffffffffdb6df7fffffffffffe914bfffffffffdb7df7dbfffffffff269fffffffffb7fb6fbeffffffffee9a5fffffffff7ff7ff7fffffffffdc924fefffb7db6db6db7df7dbfffca409) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_4_9 : Covers36 26 4 9 :=
  span_of (c := 0x1ffffffffffffffffffffffffffff3e43372e43939e4a79ffffffffffffffdf7fffffffffffcd32019acb2030f939e79495e7931cf23e43198699032c99679e5cb9e79e453c8f90c661a6419dffffffffbfdf6fbfffffffffff7fffffffffbefbefffdfffffffff0767972e79bc8e7973c8618090c3339e4d5cf3cf224f2e74c8618699) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_9_11 : Covers36 26 9 11 :=
  span_of (c := 0x3f033b2c9aeffbfffff9efffdfedfefffffce06bfffffbddfffff6db7fffffdeeffe00e4e6c97f8fffbbffeffedb7ffeffdffff8023fbffffe7f7fffdf6ff7ffffb70e40936b20901fffffffffffffffffffffffffffffe7339e7972e79e4c1f23fffffb9fffffb7dbffffffcfff06e4e648699) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_11_13 : Covers36 26 11 13 :=
  span_of (c := 0x70008ffc79f9ffbefbedbff7771ff7e4b3c87cf2e5cf3cff63fdfffffeeffbfffffbfeffffff60723f11fddfffcfeff6ffedffffffe039b2127259ff803800000125dd90018764e79e5caf2660fffffffffffffffffbfffffffffff00618764589) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_13_16 : Covers36 26 13 16 :=
  span_of (c := 0x3f007ffffffffffffffffffffffffffffffe7a43b39e797ffffffffffeefffffffddfffffeff0072e6ccc1ac9965daec25c19e066619b9721c9c8a7fffffffffffffffffffffffffff80490164eeeec4987c0ec996791b90e4ffffffffffffffffffffffffffffc073c9ffffffffffffffffdfffffffffff80330066bb699) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_16_19 : Covers36 26 16 19 :=
  span_of (c := 0x73066e60623ffffd8feffffedfefffffdfbffffe0b261d972e40c338ffff1fff77ffdffdf7ffdff00019fffffffffffffffffffffffff000e40bbbbb376278e6e03b261964030498cffe23fbffffe7f7fffff6f7fc007205d800000070077777a647e70372c99cf3cb973f9866bb2c319b5d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_19_22 : Covers36 26 19 22 :=
  span_of (c := 0x3fe7fffcc7f9965243339e6c844444444444447ffddfff7de7ffdfe0000c66638ffff7ffbbffdffbefffb800033093bbbbbbb5db4cffcffe7cccf833bbbb1b11111111fffffff6dbffffffff7fc0064cccd7cf3c835996762eed77776d32e1f9c0d7ffffffffffffffffffffffffffffffce067339e7972333149b99c0000000000c866b589) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_22_24 : Covers36 26 22 24 :=
  span_of (c := 0x1cf999fff9d270e4d88888d8888888888872db687fff7e381d24cc44444444444444446ec716d0fffe0000b2493199d90cc3bbbbbbbbb19266ed6247cff3319999f066237762362222222202db6d2fffffffe70127933b2927cf2672431766d60bb5dd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_24_25 : Covers36 26 24 25 :=
  span_of (c := 0x1f0cf30888888f111a22236db68d1111111111fc7fe6a4cccc0e4dd88dd888d888d888880b6d07ff9f80019888888888888888888d8e1683ffc0000cc9f29266724ccffffffffffffffffffffffffe0000199766c176777609) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_25_27 : Covers36 26 25 27 :=
  span_of (c := 0x18444446db6db6db6db6db44444479c444421111b6db6db6db468d110888899f33b0cfe4ce598c999822222222222222222222c003b81c000c444444444444444444470283b81c002c8c444444444444444444702d0ee07000198765f3602ed609) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_27_28 : Covers36 26 27 28 :=
  span_of (c := 0x1f3331ffc4444444444442236db6db6d11111111080c66633333335ddddddddddddd88888884168003ffffffffffa4331110888888444442221000007000e31998888888888888888888016800e001d24444444444444444442016d00380075931111111111107002801c0038ccc1d9198619809) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_28_29 : Covers36 26 28 29 :=
  span_of (c := 0xcc679fe3fd76222222222221111b6db6da22222221038ccc7cf99986433308888888888888888888880000380070ccc4444444444444444444016801c0039c88888888888888000001c0038767764598ec125d859) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_29_31 : Covers36 26 29 31 :=
  span_of (c := 0xcecc444444468db6db6db6db6d1a22210f9fe663be3e7ce9358724cccec4444444444422080000ffffffffffffffdc919b377645d8cc30ec0499f33e7ff3fce959ff9f31321f263b2622222222222222040000ffffffbfeeffffff53366000000503ffffffffffffff66762cd9599659809) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_31_32 : Covers36 26 31 32 :=
  span_of (c := 0x2fdf73193feeece4f372eeccccc0400040000ffffff7fffffffff33301000100003dfffffffffffffff998f900001fffffffffffffffffffffffff9d90c1cffbbff7ff7dfffeffbbfffdfff839fffffffffffffffffffffffffffff200f32ffffefbffb7ff6dbfff7fff9c09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_32_33 : Covers36 26 32 33 :=
  span_of (c := 0x76016db6db6db6db6d006326fffb5ddd8800116db6da00007191f937ececc02000200003ffffffffffffffff335902000200002efffffffffffffffcccc0000005a0ffffffffffffffff7cc93333076473ffffffffffffffffffffffffffffb333ffffeffbff7dbeff7ffddffefff32c9859) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_33_34 : Covers36 26 33 34 :=
  span_of (c := 0x1ceeecececf9aeefdac33333b233333e400040016d0ffffffffffffffffccc33039fffffffffffffffffffffffffffffe67c80337209) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_34_36 : Covers36 26 34 36 :=
  span_of (c := 0x719f77763b19fceeeeffb3300000016807fffbdffefffee63330000000007fffffffffffffffe799000000000f7ffffffffffffffe764000000500fefffeeefddff7fff24ec80001ffffff7ffffffffffffffffffd9998331986734809) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_36_37 : Covers36 26 36 37 :=
  span_of (c := 0x59f763bb3eec6466ccc66cb198000001681dfffffffffffffff4999acccec80000016d1dfffffffffffffffc000000b6d0fffffffffffffffe665981ff7ffbfffdffdf7fffbfef7fffeffe7c9fffffffffffffffffffffffffffffff9803ccb909) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_37_39 : Covers36 26 37 39 :=
  span_of (c := 0x1674f3191919bbbbb19ee6336676400b0011d6d0e3ffffffffffffff49cf36333300000816db4e1ffffffffffffe4999d9830ccb259309b3bb58000000001c66cceffbccd8cac33b193e40000002d0bbbbbbbfeffffffeeffb330000001680bbffffffbfeeffff8ef9b2619999b7e7e3ffffdbfdfffffdbfbfffff77fd800dc89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_39_42 : Covers36 26 39 42 :=
  span_of (c := 0xf6336b3b19be33632727983b33e693199d98cc330cffe2533ffffffedfefffffedfdfffffb30024eeec32633766fdfb3e7c33333a4c66667c9986619ffffffffffffffffffffffffffffff8004fbb3319bb00100000001f9fbbe319e666b249c919d9300001105b6da03fbffffffffffc9d9333167ff8ffddfff7ff7dffff7fffbfffd99861de99) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_42_45 : Covers36 26 42 45 :=
  span_of (c := 0x2ee9e25fd9bb5d2619999fa7d3ccdccff26660111111111111b6db6db444447f1ffffffe60c3ffffffffffffffffffffffffff966eff1f19319bfe939266733a69a693199fe666730ccc026ec64644ddb977cdc0000888888db44444444444447ffffffffc0000844468db42222211111ffffffffffccef4ffcf999f7e60c3fffffffffffffffffffffffffffe709) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_45_49 : Covers36 26 45 49 :=
  span_of (c := 0x2eecf6761b999bd34fa69a69e6fff3e7ffcc1bf11fc7fffff6df7ffffe23f8f72f763b33be63e4c29a693a7d3d66333331ce30919bbbbe33ed66fcc00088888888db6d1111111111111ffffff139e9a693e7ff3333fff033fc47f1fffffdbfdfffff88fe3ff339bbb190cf1919b3a599333e149d349980004444444446db688888888888fffffffe6667c60677fffffffffffffffffffffffffcc09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_49_50 : Covers36 26 49 50 :=
  span_of (c := 0x3d3c0000000004c8cd8cf0011108db6db6db688888888884788d2fe900b111108db6db6da221108f1e223f8f93de9fe9e780588888d88ddb6db688d8ddddddd8fffff4800dd8888dd8db6db6dd8888d8888dfffff4d2fe9fc00888888888db6db6da22088888fffffc04444444444444446da2222222222223ffffd3e9fc23f8ffffbc7ff7dbede3ff1fff7fc7f89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_50_54 : Covers36 26 50 54 :=
  span_of (c := 0x58cdfe79f3e3a7a9e7e9e7fd33e9e66e6333e667ecd9bb33efcd48cd2a78cff4f3ffa7804444444446d1b6db6db444444446c788f37a4cc222222221a222236db6d111111110f1e227cff3fc4bfe7f8f8ce91ffce9a785ddd8ddddddddddddb6eeeeeeec6ec446fffe9f4d266333e08822222222236db6d11111a111111fc7c9319f026eccc0800014000619fc660044422346db6db6da2222211111fffe6633a69f4d34fa7d3cf99f3e4ffe63d9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_54_58 : Covers36 26 54 58 :=
  span_of (c := 0xe7cf9867fd3de9fe9bed34a933e3f4f27c4f33ee667ce9a69e7da69a69a69bbbbbbbbbbbbbbbb6db6dbbbbbbbbbbb111a69a4ce6e6667c4d9999b9f31d34a9fcd34d34fa7fa798f9d22222222234688db6db6da222222221e27c3137c67b9808888446db6db6db6da2222211111e7f9a9a69f4bd34d34d27e9e333333330f9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span26_58_71 : Covers36 26 58 71 :=
  span_of (c := 0x1f31d34bff4fbed34d3fd34d3ff3fcf89e648667e9a7ff4f34d34d3fd34fa69ee7f998970ccfd274a9a79a7d34f53fff4f19f333e4f8844446db6db6db6db6da22222223533c08d1b6db6db6db6db4442210e5cdf5d8888888db6db6db6db6d111111111937761111bb6db6db6db6da344444447912f4c9a6f9e577777777777776db6db6ddddddddddd8897e788884446d1b6db6db6db6d1111111192111108d11b6db6db6db6da221088d9e64e64222223688db6db6db68da222221e6489) (by decide +kernel)

private theorem seed26 : checkOwnerSeed 36 26 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append span26_0_3 (span_append span26_3_4 span26_4_9)) (span_append span26_9_11 (span_append span26_11_13 span26_13_16))) (span_append (span_append span26_16_19 (span_append span26_19_22 span26_22_24)) (span_append (span_append span26_24_25 span26_25_27) (span_append span26_27_28 span26_28_29)))) (span_append (span_append (span_append span26_29_31 (span_append span26_31_32 span26_32_33)) (span_append (span_append span26_33_34 span26_34_36) (span_append span26_36_37 span26_37_39))) (span_append (span_append span26_39_42 (span_append span26_42_45 span26_45_49)) (span_append (span_append span26_49_50 span26_50_54) (span_append span26_54_58 span26_58_71)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_0_4 : Covers36 27 0 4 :=
  span_of (c := 0x92000073c8390c6efffbeffeffedb6fffdfffefc09000039f7fff7effb6db6db6ff7fffefffc83939490d320000e790593913272b000179e41c9ca93ffffffff6ff6db7dbfffffff9699) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_4_5 : Covers36 27 4 5 :=
  span_of (c := 0xffbfffff7fb7fffffeff5ffe4ca487ffffffffdf6ffffb7fffffffffd2a69a6fdfffdffeffb7fbeff7effffdfeba5dffeeffbfffb6df6dfffffddfbffd36a5487fffffffffffdffdfefffffffffd2b7ffffffffffffb7ff7fffffffff9f7efffffdb6db6fbffbfd7ffff4ffdfff7dfedb6fb7dfffbfffce4cbfffffffffff6fbfffffffffff927effdb7db7dbedb6fb7fbfb89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_5_11 : Covers36 27 5 11 :=
  span_of (c := 0x18c0dc80061c30932da67f21c7bfefffbeffeffffbefffbffdec8000062406366412699018c3918006066319965640c61cb9003903e40cf0d6418c0dc801c819867c0486eeffdffdf7fbebdfef7ffffff30e46005ffffffffffb6dfedfffffffffffd21cd93ac359) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_11_13 : Covers36 27 11 13 :=
  span_of (c := 0x1807ff8f7fdfff7dffdffff7bfefffefcb88fe3ffff9fdffdffdbfbffffe039092d32007fffffffffffffffbfffffefffff80247ffffff7ffbff7dffff7ffdfffc013ffffffffffffffffffffffffffe00efdcffbdf6db7ff7dff8e01ff00380070039125de9931987fc7bfefffbeffeffffbdff7fff73000029e40c30933259) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_13_17 : Covers36 27 13 17 :=
  span_of (c := 0xeee01f8ffff1e3ff7ffdf7ff7fff9ffefff06fffe23f8ffffe7f7ffffe7fffff800c0dc8000765866d7777f86fc0c00009260658657777a64c3730fffffffffffffffffffffffffffffffc60000198186b2d765c00c61c60018fffffffff3fbffb7fb7fbffff801986b35d909) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_17_21 : Covers36 27 17 21 :=
  span_of (c := 0x31bf18e063031800c2f9066ef977a6433b98c1fffffe23f8fffff6ff7ffffefddfffc0e00009324164319c9a679bf7e54f0300001982c0038000000595977627ffc638770a460092077630000000000c64bbb) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_21_23 : Covers36 27 21 23 :=
  span_of (c := 0xe3c7888888888db6db6da2344444447fe67ffe6ee6618cec446ec6c46eeec46efffffffffffffffc0000cc7c9800c2ecddd8cd6337a64ff733a467f9866764044444444446c446eeeffffff7fffffffe0000c2c8c0fffffffffffefff7bffbffe000030596b000000000ccdd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_23_25 : Covers36 27 23 25 :=
  span_of (c := 0x1f33e3fec6467ccc1b1b1111111111111102b6da0fffeff9c03b1930303318bb0590eeeec00000000b2093e79f33bfff373eb311bb111b1111111110eb6db47ffffffe0018888d8d8d8d888888872db68ffffc000181818607fffffffeffffffffffffff80000ec5aed77777609) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_25_28 : Covers36 27 25 28 :=
  span_of (c := 0x188888db6db6db6db6db6da22208c99c933733fff319949e66eeeeeeeeeeeeec444444e1681dc000030b148c62cd82c86b000001c007b2091933111111111b6db6db6db6db444444444f9fe6621111111111108db6db6db444444223f9ff37319f1f24c9859018c5d80cb59609) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_28_29 : Covers36 27 28 29 :=
  span_of (c := 0x5219fecfe67f98c9f3efcc1bbbbbbbbbbbb11b1b111105a000ffffffffffc64cec6ec446ec446ec6ec446ec00001c0038666cc998444221111111110f005a007000e59590581996bb25909) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_29_30 : Covers36 27 29 30 :=
  span_of (c := 0xe3733fcff3bbb1111111111111111b6db6d111111111039eeeec46c442222222346db46d1110888881c7333e63265ddddddddddd8d8888888882d00077ffbfffb9999988888888888888888888880003fffffffffffffff98ec9ad640606618cc309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_30_31 : Covers36 27 30 31 :=
  span_of (c := 0x1c633e7cf99e64ceeeeeeeeeec444444444446db6888888840003e7cccc88888888888888888888880a001c003bac9988888888888888888888880003fffffffffffffff98ccec48c160665acc309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_31_32 : Covers36 27 31 32 :=
  span_of (c := 0xff7e4f88888884222236db6db6db4442201ccf9ddd8888888888884446db6db4444440006667c6724bbbbbbbbbbbbbb111111102d001cffffff3f1888888d88d8888888888405007fffffffffffffc6666764cc0000002d0ffffffffffffffffff230184932cbffdffbeff6db6dbefffdfff77e665909) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_32_33 : Covers36 27 32 33 :=
  span_of (c := 0xf7c6464040b6db6db6db6d000efa9f604000db6db6da0001eec3277c5ddddddddddd80400001cfffffffff3bb3060000000141fffffffffffffffff318c5980c3664b209) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_33_34 : Covers36 27 33 34 :=
  span_of (c := 0x3f19feeccccffffdfff326664c0800080000fff7ffbbfffbffcce48e4f260000001687fffffffffffffffff9000003feffbbffffffffffffffffe06640cc92ffffffffff6db6dbffffffffffb9e64309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_34_37 : Covers36 27 34 37 :=
  span_of (c := 0x6563364eeeff19f6337cddd9980000005a039fbffffffffffe3364cc654998c8000000b68fffffffffffffffff96406199b218cc31366c66e49ddd8c8c8cdfbf66eef8ee4980000200001fffffffffffffffff300000000a0fffffffffffffffff98d641c9018633fffffffffff7ff6ffffffffff9209) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_37_39 : Covers36 27 37 39 :=
  span_of (c := 0xbbb19cc9f00000000007767777f9f193e33309206318330187209b31933333bbbb33e7646466c33920600000005b477fffffffffffffff318c72e3fffffddfffffbfdbfffff7f77ffff980c3491fff7dbfdb6db6dfffbfffde489) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_39_41 : Covers36 27 39 41 :=
  span_of (c := 0x2f8cf33bb19bbbff999b99800000885b403fffffffffffffe666663333180303063b3774d8cdddddddffc66edf98cccc00000882d0b1ffffffffffffffe400000882d0bbbbbbfffffffffffffc8c00000882da38bbffffffffffffe666b180fffefffefffbffbeffff7fddfffef981831989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_41_45 : Covers36 27 41 45 :=
  span_of (c := 0xbbbbb00000000059bbbbe6b1b833f4fa4303180cc009a433d66eef8c9ffcc6ffa9f4d267f999f3e7c0c02cdd9bbbbb0000000000337eec66eccc6e674f7fcdff318c7e030b3cefdddacd9f64eccf80000442236d11110444447fe3dffe3cfb32600001110b6d1c3ffffffffffffd2606063183301809) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_45_50 : Covers36 27 45 50 :=
  span_of (c := 0xbb326cec6466f99ffc353ffa7d239c6ff83e59bbbbf767f9f33f6467fd3e9f4d3c7f86ff8e62cd9f19e000000a002cac77ccce6653499d3dcc7318c19809bbbbbe79fbb30cbbb8ff0001111111111b6d111111111111fffffffffa7adf8df98e60b2777777776337ff33399f534d3cf8ccff001088822236db6da22211fffffffffe60390359) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_50_53 : Covers36 27 50 53 :=
  span_of (c := 0x3ac64ecff3331933ba7d34d34d3cfd3cc7ccd7cc7f64d4f33fccf999fe7bf3a7d274d266330022222222236db6db688888888888ffff33f25c0766eec67d800b6db6db6db4002223c669a69e4c980088888888db6db46888888888888fffffc02ec422346db6db6da22222e223ffff9334fa69a69a7d3fd3e93a4002222222236db6db44444222223ffffff247c1f89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_53_58 : Covers36 27 53 58 :=
  span_of (c := 0x5f333e6333fe9fcda5e9bed34b8ff0c7c7c111b6db6db6db6db6da222208f77333e77762222362236db6db6db6888d88888888fa7bd34d34bd2a69337333f25f89e7ce90111111b6db6db6db6da222222211331f33934d3cd3f9a69a69f4fa430e31ac9fee67ccf98c9d3cfa69a69b4d274d2663333e63166f80000500071933e7f9980444444446db6db6db4444444444447f1e7269a7d3e9a69f4fff8f9f18389) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_58_59 : Covers36 27 58 59 :=
  span_of (c := 0x11111b6db6db6db6db6da2222f27f08888836db6db6db6db68d08088422222236db6db6db6da22222222222e4444444446db6db6db6db68d1111108d9e79f76362222236db6db6db6db6222222363cdddd888888db6db6db6db6d8888888d8c9e6eeeeeeeeeeeeeedb6db6ddddddddddd8dd3cf49bbb5ddddddddddb6db6dbbbb777777777cdddddddddddddddb6db6dbbbbbbbbbbbbbe4264f33c98888444446db6db6db6db6d1111110f21111111111b6db6db6db6da22222222324c4444423468db6db6db6db444422222622108d1b68db6db6db6da221110f3c420d11b6db6db6db688d1a0b909) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span27_59_71 : Covers36 27 59 71 :=
  span_of (c := 0x39f33f4d3ce9ffd369a7ffe9a7d2674f33e24e93393c444446db6db6db6db6db44444444e9a69a69a7fa7d34fa69f777763777776edb6db6db7777637774d34d27e067644444446db6db6db68db46888888889f222222236db6db6db6db6888888888f3fe9a4e9f4d34d34d3e9a69f4f7e7e764df9b9ffffa69a69a69a7fa69e2236222236db6db6db6db46c444443f9f199f189) (by decide +kernel)

private theorem seed27 : checkOwnerSeed 36 27 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append span27_0_4 (span_append span27_4_5 span27_5_11)) (span_append span27_11_13 (span_append span27_13_17 span27_17_21))) (span_append (span_append span27_21_23 (span_append span27_23_25 span27_25_28)) (span_append span27_28_29 (span_append span27_29_30 span27_30_31)))) (span_append (span_append (span_append span27_31_32 (span_append span27_32_33 span27_33_34)) (span_append span27_34_37 (span_append span27_37_39 span27_39_41))) (span_append (span_append span27_41_45 (span_append span27_45_50 span27_50_53)) (span_append span27_53_58 (span_append span27_58_59 span27_59_71)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_0_5 : Covers36 28 0 5 :=
  span_of (c := 0x60606b0e79e790e40676ffbff7dbedb6df6dbfffefff99e99030e5c853e690e407cc67a64187230e4ef21c839ffffffffefb7fbefbffffffffe33b361872e439e79e439019f26b3a641ac00120e5c863ffffffff7fb6db7dbfffffff9699) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_5_6 : Covers36 28 5 6 :=
  span_of (c := 0x7f6df7df7fb6df7fbeffc297ffffffffdb6db7dafffffffffa43fffffffffdb7fbefbffffffffff8cbffffffffffbffbfdbffffffffffd34a917efffefff7eedbefffdfbffff7ffbf4a95203bf7ffffeff6df7dbfdfeffffbe2669a5c05b6db6db6dbedb68394bfe7f7ffedb6fb6dffffebbfe6ffbff7dffff6ff6fbfffefffc909) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_6_12 : Covers36 28 6 12 :=
  span_of (c := 0x7ffffffffffffffffffffbfffffff33180000fe3fffff3fbfff6db7ffffffddfe0e0198c72091818590e5c873cf343909366ed77a640667fffffffffffffff7fffdffffffff860dc801c83918c59048198c0003901b9523904839366c837200180c66320c121ffdfff7df6dfffb7dfffbffeee460001c83919872699) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_12_14 : Covers36 28 12 14 :=
  span_of (c := 0x1c0067fffffffffffffffdffffffffffff0f64c1b90029031d958000000003934c9fffc7ffffffffffffffffffffc61fffffffbfffff7fb7ffff773fffd90ffffffffffffffffffffffffffffc0072e4391bfc7fffff77fdfffffedf7fffffbbe0727fffffffffffffffedfffffffffff81c802ecd9b9bb) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_14_17 : Covers36 28 14 17 :=
  span_of (c := 0xfffffffffffdbfffffffffff3e0661f88fffffffefffffdfedfffffbf3fe1818721ffff7fff7efffefff7ffffbffdfbfc00e42cf27f88ffffffbf7ffffeff6ffffefc00523fffffffffffffffffffffffff0000ccdd8cddde99e1cc0c0c3972033a4182eeeeeef4c8c00cccc591801990359ac59b59) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_17_19 : Covers36 28 17 19 :=
  span_of (c := 0x1fbb8008fffffffefffffffffffffffefffff9d9911fffffffdffffffffffffffffffc007cc591800c06bbbbbbbbbbd33ddc0078ffff1e3ff7ffdf7ff7fff9ffefff39d9983720002dfffc0380000005aed60000000059589) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_19_22 : Covers36 28 19 22 :=
  span_of (c := 0xfdfbb80199f20c60032ed66eed6bbbbb1233f0e67ca40c395819890b20bb277667a647e07ff38f1fffe3ffe7ffdffdf7ffffffbbfe38c0c39180c7fffffffffffffffffffffffffe03838720331d9989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_22_24 : Covers36 28 22 24 :=
  span_of (c := 0x67f9fe33fdfbf311111111111111111fffffdb7ffffffffffe700ec99866e408888888888888888fffb9d6fffffff0000003c7fffbbffdffeeffdfff00000c2eeeeeced77762422223c44446db6db6d1b44444788f7efcdfbf33339260cc736764c331ffffffffffffffffffffffff000030b0700000000019dddd989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_24_26 : Covers36 28 24 26 :=
  span_of (c := 0xccc667f888888222222236db6db6da2211111ffbf3ff8cccccceeeeeeeeeeec4444444416db43fffbfe7003392e4ccf933e4444444444444444444702d3fff81c0039331d9932b2c1993bb59893eff9fe6619f3f4988dd888d88888888888eb6db47ffffffe70066633e4f9126724cc3b262ecddd8766ceecd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_26_27 : Covers36 28 26 27 :=
  span_of (c := 0x84446db6db6db6db6db688888f3e6e7cc667f9d27f9993377777777777762222222716d07ff8000063b3c88888888888888888888965807ff81c0039888888888888888888889c007fff07000e392622222222222222222380b4fff038007e444444444444444447fffffffffffff0380073319dd8582ecdd95d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_27_29 : Covers36 28 27 29 :=
  span_of (c := 0x38888846db6db6db6db6db4442233331fe2222222222222236db6db6da2222222223c1fec4444444444444446db6db6d1111111111e3b99f19f3333bbbbbbbbbbbbb1111088845b4038e7000ec88888888888888888888884140ee070003199999f26221111088888884420169dc0e001dc998ecd981824999ac989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_29_31 : Covers36 28 29 31 :=
  span_of (c := 0x73e6724ccf98ce498f9999c9333593e4cc760182d6631609333fc9e64cff3493331acceeeeeeeeeeeeec444442220a000380039324c444444444444444444444400001c003863b318ec815320b5d8c7209) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_31_32 : Covers36 28 31 32 :=
  span_of (c := 0xccf9888888882236db6db6db6d1111080cf9fe266eeec4444444444444446db46d11111100019dddddd8dd8888888888888db68888888800031b9fbbbbbbbbbbbbb11b11111105a001ffffffffff9dddddddddddddd888d888882d000fffffffffffd364cc66331f20180c6631fffffffff6dfffb7ffffffffff209) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_32_34 : Covers36 28 32 34 :=
  span_of (c := 0x3ddfe63bbb5ffcf7eceeec9866b26660000002d1fffffffffffffffffe67246666060333349313ce9e7cccccff33337199ddddddddddddd88888884416800effffffffff4dddddddddddddd8888888882d001dffffffffff99d911111111111111111111110003fffffffffffffffbc9593198f900c0633189209) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_34_36 : Covers36 28 34 36 :=
  span_of (c := 0x3333e79919b19e6ff98ef999e64ec9d9302000200003f3f7fffff9fbffc3318000000b47fffffffffffffffff803018fffdfbffffbfdbefffff7f3fffff6491fffffffffeff7fb7ffffffffff209) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_36_38 : Covers36 28 36 38 :=
  span_of (c := 0x5fb3bbccd8cf19b599daf9f330000002d01fffffffffffffffcc000000501ffffffffffffffff9d91998cd64c0301b93664722467ddd93b277633c66eccd66eccccc64c000000001fffffffffffffffff198ec8c00100016d1fffffffffffffffffe40920b23318fffffffffb6dfedfffffffffe09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_38_40 : Covers36 28 38 40 :=
  span_of (c := 0x1dfb3b58cd91958cdfbe4ce9e67664acf26666000004416d1cfd7fdffffffddff66660000220b6db5dfffffffffffffffcd93199d903019989fc64fdac66cd9193ffd9dffccf320000010503bfffffffffffffff98cec999999c933199985901999e99) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_40_42 : Covers36 28 40 42 :=
  span_of (c := 0x2efdf190000000000efd8cd8cfb331b98000022222da01fffffffffffffc90000044445b403f3f7fffff9e9318cc18c0180c6189f777c66f99d8caec67bbf30000022216808fcfdfffffe7e66663a4c663b201fffffffffffffffffffffffffffffff980c66309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_42_45 : Covers36 28 42 45 :=
  span_of (c := 0x5ddd8cfbbbb33b333319999d274d3cf83fcc0a401f3c66c0140000007eeccc0000000001c65ff73e6600002222222234444444444447ffffffffffff99d26667e9e6667dcccc0164fd8cd9bbf4ddf3beb1f3fc67fee3733b333181c47f1ffffedfefffffc478ffffffdd99f03059) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_45_48 : Covers36 28 45 48 :=
  span_of (c := 0x7ec64ece337fd2633e749d34fa7998ccf9f00444444444444444688888888888fffffffe6663fcc389b33bb377c336633e6619fcce9f4f3fc773f8183d9ef766d60000000001d6e32619862669a693e3ff9980088888888888db6db444447ffffffffff3300444444444446db6db688888ffffffffff39f0e59) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_48_51 : Covers36 28 48 51 :=
  span_of (c := 0x77776327ee665800d8888446db6db444444444447fffffc7e9a6953e9fcf8c999f33e323fcc137777eeeef98c67f333fe9a7d34d27cffe33f71f166eeecc64bbe3fc3b33fe97a7ffdcf800444444236db6db68888447ffffff98044442211111111b46888888888fffffffe7f19b859) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_51_52 : Covers36 28 51 52 :=
  span_of (c := 0xefe9e002adb6db6db680084648005b6db6db6da002223e9a54800442222236db6db444442111111111e3c002222222236d1b68d111111111111fffff9816bbb11036db6db68888888888f11e2234fa69a69a6d34d34d34d200222222111b68db6d1111111111b11fc7f00044444446db6db688888888888ffffff8004444446db6db6da2204447fffffc1c3c47fffffc7fb7ffff1fc47ffff59) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_52_57 : Covers36 28 52 57 :=
  span_of (c := 0x1dcf98f9a9fff7a7de7fe69a5cfbf3e7f84f193e7c0444468db46db6db6da2221110888f2674fe674f7a79e69a7d34d3cf871b96464633cf900888446db6db6db6d111108444479f3e3a45ddd8888846db6db6d1a2211111088fe3a54d3d4d34d34d2183982cdd8cdd8cf27ccc0088888888db6db6db4444444444447fe3247ca9f4d3f9a7ffdc38c1c4dddfb30016db6db6db6d00211199fe333329a69f4d34fa7fe6ee371fd9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_57_59 : Covers36 28 57 59 :=
  span_of (c := 0x1c111111b6db6db6db6db688888888c9e7b9fcc9f762222222236db6db6db6d11b11111b11b3776222222236db6db6db6d11111111111267939fcfe79e499e79721111111111b6db6db6db6d1111111111e4f9308888888888db6db6db6db44444444444c4444444446d1b6db6db6db4444444444c422222236d1b6db6db6db444444444f8823688d1a36db6db6d11b441fc8888888d1b68db6db6d1a2222223cc48c98cdf3333e6ffd34d34fa7fa69f48cff307c) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span28_59_71 : Covers36 28 59 71 :=
  span_of (c := 0x7cf99fa69a69a69a69f7d3fd34fa69a466eb27cccf4d34d274d34f5274fb4f534b9bff678f98c4444436db6db6db6db6d1110889e8fffe9f4fa69fe9a69333e666764fc9333ef49d34d34fa69f4fa69fddcce63b27cf9888888888db6db6db6db6d11111111111fe7e9a4f9a54fa5cd27e9ee6731989) (by decide +kernel)

private theorem seed28 : checkOwnerSeed 36 28 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append span28_0_5 (span_append span28_5_6 span28_6_12)) (span_append span28_12_14 (span_append span28_14_17 span28_17_19))) (span_append (span_append span28_19_22 (span_append span28_22_24 span28_24_26)) (span_append span28_26_27 (span_append span28_27_29 span28_29_31)))) (span_append (span_append (span_append span28_31_32 (span_append span28_32_34 span28_34_36)) (span_append span28_36_38 (span_append span28_38_40 span28_40_42))) (span_append (span_append span28_42_45 (span_append span28_45_48 span28_48_51)) (span_append (span_append span28_51_52 span28_52_57) (span_append span28_57_59 span28_59_71)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_0_4 : Covers36 29 0 4 :=
  span_of (c := 0xc6667fffffb6db6db6db6db6fffffffe7972ffdfbbbbbbbb6db6db6eeeeefddddddf2e69e5cb9e79e7907499b904d8cec99814f252e4e791fffffb6db6db6db6db6dfff5d9fffffedb6db6df6db6db7ffdecccc6095e6461cfbbbf77776db6db6dbb777777eeeef973cb9e79e79e41f367323304d9fcfe79e5cb9734f2a5cf3cf3c8f777776db6db6db6db6db6eeeeee4f3cbfffdb7db6db6db6db6dbfffcf959) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_4_6 : Covers36 29 4 6 :=
  span_of (c := 0x33ffffffffedfedbfdfffffffffe63b2667cbfffddddddb6db6db6ddb6eeeeeeeeec7213cf2e47c9b907dffeffdb6db6db6db6dfffffba90f904863333e43973c9cade7ffeeeeeeddb6db6db6db6eeeeeeeeedc893f9fbdb6db6db6db6db6feffacec9fffbff7db6db6db6db6dfdfb8c59) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_6_8 : Covers36 29 6 8 :=
  span_of (c := 0x18c0cc672e793e797327913cf2199d9198662433fbffefbffbfdb6dbfff7ffff132cc9fffffffdb6db6db6db6fffffffe132fffffbfb6db6db6db6dfffeff89214d4cbffffbbbbbbbbbb6db6dddddddddddddddd9334a9d33ffffddddddddddb6db6eeeeeeeeeeeeeeee9a499a5ff7ffdfb6db6db6db6dbfffed776a47fffffffedb6db6db6db7ffffee524cffffffff6db6db6db6db6dffffc92ffffffb6db6db6db6db6ffffe494909) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_8_12 : Covers36 29 8 12 :=
  span_of (c := 0x618c67fffffffffffb6db6db6ffdfbfe0390e5cf27219fe3fffffefdedb6db6dbffff9c00c3fffffffffb6db6db6db6ffff00764c604b9f18198c373effffffeeeeeeeeeedbbbbbbbbbbbbbbbbb0e79e791d3c9d9866663bb59bd3267c61c98ce5cf3cf3cb9a4cccc33331fff8eb56db6db6db6d001accf4cf0c2cd64e5cf3cf273279e79e4b3fffffffffedb6db6db6dffffffe166c9865d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_12_13 : Covers36 29 12 13 :=
  span_of (c := 0x1967ffffffffffffffffffffffffffdcbffff3ffeffefbfffefffbbffdff20765ffffffffffff6db6dbefffffffe003973ffbffffffbbbbbbbbbb7777777777777776073fffffffff777776eeedddddddfbbbbbbbb01cf2fffffbf5ddddddb6db6dbbbb5aeeeec0e47888fffdfee5b6db6db6fffdfbbbb0b7367ffffffffffffdf6db6dbfffffbb0071fff77ffbff6dbedb6fffbff601cd973cfffffffffff6db6db6db7ffff0059fff7e0b6db6db6db680072e44dddde99) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_13_17 : Covers36 29 13 17 :=
  span_of (c := 0x600330d764ccf972e5cf2634933b17766bb377a647fffffffffffffffffffffffffc7b0c2cdffffffffffffff6db6ffffffffc0018ce5cf3cf363926661d9d9dddaef912187f8c0ecac9cb9e4f9e47ffffffffffffffb6db6dfffffdd805b327fffffffffffef6db6db7defdf80066593bb2766337676240199ffffffffffffffffffffffffffff80c66667cb972e79e46b27c983b36619bb09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_17_20 : Covers36 29 17 20 :=
  span_of (c := 0x3830f9f3033181f23ffffffffffffffffffb6fffffdc0000666660cc640000000001b9ccacec4ffc1867c6164c61cf23b233b2662f93a6eeed7627d2003e0fffffffffffffffffffffffdfffc0061bffffffffffffef6db7d7efff0000c7ffffffffffffbfb6dbff7fdc00033e439726199d9b365e66ec9ddddd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_20_23 : Covers36 29 20 23 :=
  span_of (c := 0x18e7fcf81f19c8ffe3c7fff8fffbbffdffbdff7e000072619f3bb36b3e4c6576bbb1231b807c6618cf3233c872fffffffffffffffffffefffffff0000194aec98d7777776000000002cdd849b8c0fc6618cce93e5c8dc98dc9ddd9bbbccdd9ddddde99) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_23_26 : Covers36 29 23 26 :=
  span_of (c := 0xee33333f66777622222222222222236db6da2222223fffffe7ee6667246666666766663335dddf3764b3bbbb3b04f39b8fffcc7f9f03111111111111111111bbffffffffffff000003590c764cc726ecdc9b0c98cd9bbb3776327a678ff3fccddf9863b26633e79591999847ffffffffff016da000000cb3e6cdddd8000014000066eeecddde99) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_26_27 : Covers36 29 26 27 :=
  span_of (c := 0xeb1f33e666763e666633b3b272793111111111111111111113801ff000000ec444444444444444447fffffffffffc000000eceec7777cddaecc000000000bbb589) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_27_28 : Covers36 29 27 28 :=
  span_of (c := 0x7dcc6663622222222222236db6db6da222222223f82622222220888888db6db6db444442223f82267ff319f35ddddddddddd88888888882da207ffcfc00291c93308888888888888888888884007e000000cc4444444444444444444442003f0000006666222222222222222223fffffffffff0000001998c193b3060000000000ccc7609) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_28_30 : Covers36 29 28 30 :=
  span_of (c := 0x60dcff926667d777777762362222222211a36d11110445c7380ccf9ddddddddddddd88888888442d03b8e000e311111111111111111111111000ee0000199333333e4c44444444444444444444014e000000e5766c22fffeeff800000002eecd77cd9b36b3cc9dd9d9589) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_30_31 : Covers36 29 30 31 :=
  span_of (c := 0x1d205b6db6db6db6db6db408999d9d8022db6db6dab6db408884e46619aceeeeeeeeeeeec0056db6d022081c3fe4666724c33e46359acdac9f27762eccc7602db6db6db6db6db68e0ec89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_31_32 : Covers36 29 31 32 :=
  span_of (c := 0x1f3333f6005b6d5b6db6db681100667319dddddddddddd8012db6da0440383fe7dddddddddddddd8016db408807001d2674e6433e466460000007eefccf7777777777777777776333198073f0fffb6db7ffffefd7777777777766c999c9999b9b21989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_32_33 : Covers36 29 32 33 :=
  span_of (c := 0xcc02b6dab6db6db6db6d02e66676010b6db6db6db6db4081cb986633bbbbbb1bbbbb0042db6d020003fe4666724cb266618c000007efddffefeeeeeeeeeeeeeeeeeec67600007fff5b6ffffefffbbbbbbbbbbbbb339267643b26ffbffdfdb6db6db6dbefffbffd76a4661989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_33_34 : Covers36 29 33 34 :=
  span_of (c := 0xcc056adb6db6db6db6db40666633c8ccbbbb5d8016db6db6da0000663f246667777777777777777776200a003bffffffffff39219ac9247c99d91c9039ffff9fff6db6fffffdfaeeeeeeeeeeccecd939ccbffffffffedb6db6db6ffffffffd776666330e4d9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_34_36 : Covers36 29 34 36 :=
  span_of (c := 0xb922c337669b33bbbbb0000b6d5a00000c66d7667724616001600007ffffffffffffffffe49d9330000000003fffffdf9fffffee66600000000ffff777777777777777777766600000fffffffffffff777777777777777777cb3266923392307ffffffffb6db6db6db6fe7ffffd72463ffffedb6db6db6db6fb7fffffc09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_36_38 : Covers36 29 36 38 :=
  span_of (c := 0xb319b193b0000000001cdf3b00000000000066c33626cc66cccd66630d600003bf3deefc77f7efff777effb5918cccecd8063024eecbb1d8eeccecd4d8c9dd2333b267724ccf9664073fffffffffffffffffffffffffffff7ecc6667efffffbfbfffffb7fbfffff3fbfff05998609) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_38_39 : Covers36 29 38 39 :=
  span_of (c := 0x600142800033b3bbbbb360000000001000cdaeeeccccccc666000000001777ffffffffffffffe6180000102db47fffffffffffffffe766b2003f1fffffffffffffffffffffffffff2663300c609) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_39_40 : Covers36 29 39 40 :=
  span_of (c := 0x3000000001d76323bb33193bb191998c0000005005ffffffffffffffe676666666676000011fffffdbffffffffffffffffffcd64c09cfdfffffb7df7dff8ffbdffeeefdf31ffeeffbffefbffbfffddff7fffbf6b3e40fffffffff6db6ff6fffffffffffc9d909) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_40_41 : Covers36 29 40 41 :=
  span_of (c := 0x2c000000000caeed6464ec66c66ced993000000b6d01108888ffffffffffe319999999d26600008447ffffb6ffffffffffffffffff924c3187e3fffffbfdfffffdbfdfffff9fd80e499d9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_41_42 : Covers36 29 41 42 :=
  span_of (c := 0xb300000000066f336766ec9ddd36b3cca49c99261c900000016815dddfffffffffffff31860000222205b6887ffffffffffff3331807e3c47f7ffdf7ff7ffff7ffdffffbe67302959) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_42_45 : Covers36 29 42 45 :=
  span_of (c := 0x336bb5d91933ccd9f263333a4674999999f33e7fe18c00919bbb2c8ec8e4d999800005b6db681111111ffffffff98ccccc6749999999f331811ffffffffffffffffffffffffffffffe30c389b1900000000099bb3b353376613376327c8ccc0000016d0111111ffffffffffffe61998c37e4001111111111111b6d11111ffffffffffff0dcc330389) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_45_47 : Covers36 29 45 47 :=
  span_of (c := 0x1776bbbb1933be6ccccccf933a54d34999f267e930022222223c4788888888f1e223ffffffffe63338c024ec66eec6732335980000b6d5b40023ffffffc32600000b6db684111111fffffffff926667499c800000b6da1044446fffffffffffa46e6e002111e2223c6db6da23c4788fe3fffffe0dcf8f859) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_47_51 : Covers36 29 47 51 :=
  span_of (c := 0xb58195866666323a69a7900bbbbbbbbbbbb6db6dbbb5888888ffffffd2a69a4ccccff3e7cc7184dde64523b3333333199f2a54d3498ccccff011e22222223c468db444478f111fffffffc8cce026d777632b36772464c64c66674d2a69a4cccccc67998cce30c4d9ddd8cdddd9b7193700000b6db6d0111111ffffffff98ccf9001776bbbbbbbbb6dbbbbb111111fffffffffe4a4cddcc67dc6663e59) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_51_52 : Covers36 29 51 52 :=
  span_of (c := 0x60000000029060005b6db6db6da00223ff000b6db6db6db6d0111111ff86666663a69a69a54d349980002db6db6db4088888fffffcce933333fc08ffff1e3fff7ffefbff1fffe23f8f9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_52_53 : Covers36 29 52 53 :=
  span_of (c := 0x64334dd8002db6db6db6db40222223ffa4c000b6db6db6db40444447ffc6900016db6db6db40444447fe223c0005b6db6db6d008888fff88d201605b6db6db6d008888fff88980b5dd82db6db6db40444447ffc46902eeeeec2db6db6ad010888ffc7f9205ddddddddddddb6db6dbbbbb111111fff11a6902ed7777777776db6db6eeec222223ffe234d2a548c805ddddddddddb6db6dbbbbb111b11fff11f480002db6db6db68111111fff11190000b6db6db6da0444447ffc479334fa7822223c44446888db6da234444478fffff4d2fc2223c444444444444444444444478888f09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_53_56 : Covers36 29 53 56 :=
  span_of (c := 0x14800051400067336679931926c8e9353cd34d3494d26b27199d64ef33667c00b6db6db6db6db404444479b93874dd97777777777776db6db6dbbbbbbbbb11fffe54f34d34d22931bf527dc624eeccc64c00b6db6db6db6db4044444798cc32605aeec16db6db6db40444447ffc47ca9a69a69a4a4cc67199bb989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_56_58 : Covers36 29 56 58 :=
  span_of (c := 0x580b6db6db6db6db6d0060662c0b56db6db6db6d04222223d4d34f26a5c94d34a9a69000b6db6db6db6db42111111fccccc222222222346db6db6db6d111111111e7cce24336602db6db6db6db6db681111133333059760b6db6db6db6d02222223f99a9a79525ddddddddddddddddb6dbbbbbbbb1bbbbb1feda69a4a4cc6e7ccfbd9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_58_59 : Covers36 29 58 59 :=
  span_of (c := 0x1cd82db6db6db6db6db6dae0aa640b6db6db6db6db6db42088f3244802db6db6db6db6da02271e465d82db6db6db6db6da104444445ddaeeeed776db6db6db6dbbbbb08888d4cf2e79bbbbbbbbbbbbbbbbb6db6dddddddddddddddf2e6eeeeeeeeeeeeeeeeedb6dbbbbbbbbbbbbb11e6eeed777777777776db6dbbbbb7777777623cddddddddddddddddddb6db6eeeeeeeeeeeec6e99272005b6db6db6db6da1044446f9920016db6db6db6db6842222226e222111111b46db6db6db6da222222226110888db6db6db6db6db6d111088971111a3446db6db6db468d11108b89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span29_59_71 : Covers36 29 59 71 :=
  span_of (c := 0x16db6db6db6db6db6db40e49d99f2a6929e54d37777777777776eeeddddddddbbbbbbbaa69a69a6939cc9323094906a79a693bbbbbb6eeeedb6db6db77777765dd34d34d2a69a79a69532693333a691203194d374d34d2a69a54d2a4e9333333312ccc9333b05b6db6db6db6db6da0223c8e92eeeeeeeeedb6db6db6db6dbbbbb111a6dcf3254d34d34d273e9e61f1266666727999494d35cd3e9a691498c3712490c66674d34d3cd2a69a54d2a69333333333e6) (by decide +kernel)

private theorem seed29 : checkOwnerSeed 36 29 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append span29_0_4 (span_append span29_4_6 span29_6_8)) (span_append (span_append span29_8_12 span29_12_13) (span_append span29_13_17 span29_17_20))) (span_append (span_append (span_append span29_20_23 span29_23_26) (span_append span29_26_27 span29_27_28)) (span_append (span_append span29_28_30 span29_30_31) (span_append span29_31_32 span29_32_33)))) (span_append (span_append (span_append (span_append span29_33_34 span29_34_36) (span_append span29_36_38 span29_38_39)) (span_append (span_append span29_39_40 span29_40_41) (span_append span29_41_42 span29_42_45))) (span_append (span_append (span_append span29_45_47 span29_47_51) (span_append span29_51_52 span29_52_53)) (span_append (span_append span29_53_56 span29_56_58) (span_append span29_58_59 span29_59_71)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_0_6 : Covers36 30 0 6 :=
  span_of (c := 0x18e4cf9e79e79e79a79e79e797219998ecac890b2393b3cf3cf3cf23a79e79e465c9333316418e79e4f9e79e79e79e69e69e5c9cd2666e4624b263164e6924f3c8e5cb9e77b56db6db6db6db6f7ebb318d642460f9e4eeeeeeedb6db6db6db6db6eeeeefd37777777776db6db6dbb7777777eeee4b9e79a69e79e797224f27991fffff6db6db6db6db6db7ffff1893efedb6db6db6db6db6dbfffc31c87c9cf3c8e5cf3c98c6189) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_6_7 : Covers36 30 6 7 :=
  span_of (c := 0x1800ecf3cd3cf34f3cc9a5c9f2e4b3fbf71edb6db6adb6dfc3fe0cd9e47cac89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_7_8 : Covers36 30 7 8 :=
  span_of (c := 0x7fffbfdffffedbfbfffffcea5fffffffff6db6dfedfffffffffa43ffffffff6db6db6db6dfffffffc52ffffffffdb6db6db6db7fffffff14ff7ffb7fedb6db6db6dbfffdff092134d2a69a54d2ccd23ffffffffedb6db6db6dbfffffbb14fff9ffffdb6db6db6db7d7fffb148f7ffbff6db6db6db56fffbfe127ffc71edb6db6db6db681c53fffffffff6db6db6db6dffffdc1fffbf7f7db6db6db6db7d77e333fffef7b6db6db6db6db7ffdc133ff7fedb6db6db6db6db7dff8cc8e2db6db6db6db6db6814d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_8_12 : Covers36 30 8 12 :=
  span_of (c := 0x1cccc3318e4e7929e4c7233923590d3206630c0e4e7ffffffdddddddddddb6eeeeeeeeeeeeeeec393ffffffdddddddb6db6db6eefaeeeeeec393e418ccc635d848e7661d9181272243ffffffbbbbbbb6db6db6df77777777776bbe7916564ffffffffffdb6db6db6dbfffffe0358d60014500005e990cc6181c9cf2b279e47233b2e465909) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_12_13 : Covers36 30 12 13 :=
  span_of (c := 0x58720e473cff7ffffff7776eedb6db6ddddddddac039e7ffffffff7777776db6db6eeeeeeeeec039e79e79e7fff8fbffdaeeeedb6db6ddbbbf777776073679ffffffffbfbfdf6db6dbefffaec0027ffffffffffffdb6db6dbffffffc0039e3cfc16db6db6db6db7801cdd9e6f800000001cdac89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_13_17 : Covers36 30 13 17 :=
  span_of (c := 0x1c03fff8f1ffbffefbffbfffddff7fff73f64c3318e4e790cec9f8f1fff7ffbbdb6db6df7ffc0003b3bbb5aeef4cf00e23f8fffffeff7fffff6fefffff9f8cec987656472390ffffffffffffddedb6dbefffbd800330b26195dddddd893981800f9e79b3cf3c9f26693c8c3b3bbb3b58901f99964d6472390f93033597700000000033632b1909) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_17_19 : Covers36 30 17 19 :=
  span_of (c := 0xe903301111fffffffcffffeff6fffffdf9ff0c060f9e79e79e6c999d93e4c6593bbb2937762690330e031c8fffffffffffeeeeeeedb6eeeeeeeeec001cf3cf3ffffffffffff7777776db77777777eeec0073cac9c933ffffffffffdfbfb6db6fefff00019ad764c98c7cdd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_19_22 : Covers36 30 19 22 :=
  span_of (c := 0x67e1fffffffffffffffffbffffffffe3ffff99f0c1639e79e79e6ccffffffffffffffffffedbffff8000066667657633b37619b377a646ee01fd930cd641837330bb3003800000006bbcc97624370033330631c86618723330000000002c60000000000c65909) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_22_24 : Covers36 30 22 24 :=
  span_of (c := 0x663ea5c00eccc3359061926ced77677677777766123064c0cccc3018e79e4cffffffffffffffffbf7fffefdc0000e6c99ffffffffffffffffffdb7ffff00000ec99d9b2b36bbb191949b589) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_24_26 : Covers36 30 24 26 :=
  span_of (c := 0x39f3fff1111e23c444446db6db6db6888f11fffe227ff7199f33e6c9b931831f27fff11fdffeff816d0e000024dddddd8ceceeeed63212eff9fff8eeec4444444444444444444444444444447f1fffe73e67e4f0b239926667fffffffffffffffffffffffff800003ffffe23f8ffffffbf7f7fe70000033cc99e66ceeec77cd9b367cdde99) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_26_28 : Covers36 30 26 28 :=
  span_of (c := 0xe7de4998cf87f93e6777777777776222222222222db43fffbfe7003331999999999f266766764ccc659d9191918000050001644998e49f3f8d8888888888888db6db6db68888888ffff11193fff926676326633333b3333111111111111111fc7fffffffffffc00000e4cceeec9de64d65dd93b0000000003b37c89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_28_29 : Covers36 30 28 29 :=
  span_of (c := 0x7333ff9fc22222222222222236db6db6d111111111fce3ff0ceeeeeeeeeeec2222221111b6d11108b8fe7e703e7f9998ccc4422222222222222222222003f0000003333b349888888888888888fe3ffffffffff800000664cecd9bbb37993b30eeecda4dac89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_29_31 : Covers36 30 29 31 :=
  span_of (c := 0x6602db56db6db6db6db4088998ec0096db6db6db6db6811111eb27776005b6db6db6db6811111e0c6661d26677777776b1bbbbb0045b68110b8e700e724cc6666666724eccecde66ec4998cb33b31dace99) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_31_33 : Covers36 30 31 33 :=
  span_of (c := 0x19d2763267c8c99a49d98c666667724c6666b267260039f9ff7f6dbffeffbbfbbbbbbbbbbbf24ec591f266b196424cccccfd266777776040b6db6db6db40201d24ccc633e724eeeeeeeeeeeeeeeeeeeec200000e001c3bbbbbbbbbbbbbbbbbbbbbb0000ffffffffffffffffcd99318ccb3243b26391d9338efffb6db6db6db7ffffffffff318c309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_33_34 : Covers36 30 33 34 :=
  span_of (c := 0x199f3333bb0105b6db6db6db6d0003330cdddddddd8016db6db6d00001e64c63e777777777777777776080b4003ffffffffff19bbbbbbbbbbbbbbbbbb08050007fffffffffe677777777777777777777600001fbfffffcfdfa4980100010000fffffffffffffffffffcc66330f32664ec8fc7fcfffef6db6db7dfffffff777777761d9b3ff7fffffdb6db6df6dbfffffffff779918c309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_34_36 : Covers36 30 34 36 :=
  span_of (c := 0x1999999d8082db6db6db6db6800333e6bbbbbbb002db6db6db40003dddddddd8006db6db6da000033318cccceeeeeeeeeeeeeeeeeeec00007fddffefffee3b2663198cc330cec8fc7ffbfeef6dbedb7dffffffebbbbbbb0ffbf3fffdb6db6dbff7efffffddfb593318c309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_36_37 : Covers36 30 36 37 :=
  span_of (c := 0x1939376676767658002db6db6da00006577760002db6db680000eecc6bb264cdddddddddddddd9600000ffffffffffffff99998000000007ffffffffffffffffff33198cc3301cffffffffffedb7ffffffffeeeeeeeeeeeeccec8fddffeffbdb6db6db7dffffffebbbbbb0cccc632c89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_37_38 : Covers36 30 37 38 :=
  span_of (c := 0x1777666b27c9dddd83266323366326000000001ffffffffffffffff98cccccccccc0000fffffffffffffffffffffffffffe46767320603b2663ffffffbfdbedbedfffffffff09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_38_39 : Covers36 30 38 39 :=
  span_of (c := 0x19b19b000000000f6327c9f399b00002000000019b3b0c8c64cc0002c00a002fffffffffffffe93e6c8cc66b20000040b68ffffffffffffffffff200effffdffffffffffffffffffffffffffe60b2337fffffffffb6db6dffffffffffdcc5909) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_39_40 : Covers36 30 39 40 :=
  span_of (c := 0x59b3b23367676600000000000ec646466d6b33300058002801fffffffffffffff333923e4663300c1c8ecbffffffffedb6db6fffffffffffcc189) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_40_41 : Covers36 30 40 41 :=
  span_of (c := 0x763366323b276b3b148000005b4001fffffffffe66660000005a011111ffffffffffffe00000014017ffffffffffffff998c66926666600017e3ffef6dffffffffffffffffffe46661fffffffffffffffffffffdffffffffe6060e3fffeffedb6db6dffdf7ffffff99989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_41_42 : Covers36 30 41 42 :=
  span_of (c := 0x6b000000000632b5ddac8000000000006464b3000000b680207f1fff1e3ffe4cccc63198ccc0000222216da0bffdfff7effffdffccc000447f1fffb6dbfffffffffffffffeef91e64cc0c1fffffffffffffffffbfffffff99989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_42_45 : Covers36 30 42 45 :=
  span_of (c := 0x5ddd8cdddd9bbbbe5998000016db681088f1fc7ffc78ffccccc0001605b68e1108fffffffffffcccc3333333e66601ffffffffffffffffffffffffffff8cf81804d9b36663267cddd864c64c6339324cccc663319f07018cd26cd9bbbbbb3bbb3bbb3b18ccc000000b40444447ffffffffffff998c307cf8060b233759) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_45_49 : Covers36 30 45 49 :=
  span_of (c := 0x17cd9d93b00000000003366c64c00016db6db6da01088ffff113333319f26334d34d233198cc030177766332b1d98600000b6db6880878fffffffffe64c000b02db6da2022223fffffffffcce952e4cccce499f330dc0c127777777764cc66ecccc666774999f2335b8c03018f9b58c8cd97676336619f266663527cf9999fe61b81809) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_49_53 : Covers36 30 49 53 :=
  span_of (c := 0x19bb33b1d9f2b3c86774d34a9a6972600005b6db6db6808888ffff113333333331999ff64c6749b9cc998e90cc02d6b05b6db6da0111e3fffffe67cf34d3cd2a4ccce93001111111111b6db6da222222223fffffe667e48c7c5935ddd866cc6466633001760b6db6db40223c7ffff1fe4d2334a9a69526333333e725cccc04da9beb58c8cd999acf9333a6952b333333fecf32fdc3d9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_53_54 : Covers36 30 53 54 :=
  span_of (c := 0x176000000000cd8c80000000006464002db6db6db6da0041f4800b6db6db6db6da00888fe4c80016db6db6db6d00888888ff480005b6db6db6d0088888888f1a46748177777616db6db6d004478ffff1a69a69534d3494d200016db6db6db4408888fe3f8fa40002db6db6db6808847f1fc6919004222222236db6db6d11111e223fffc7804444444446db6db6db444444447fff8fe1fffffffffedbedb6fffffffff8986789) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_54_57 : Covers36 30 54 57 :=
  span_of (c := 0x16336764ccc002db6db6db6db402223c4466333e54a9a69a693a69e4000b6db6db6db6d011111ff998cdcf80919b3765600b6db6db6db6db68711111392724d48cd4a9a79e69a4cc33198c0888888d11b6db6db6db44444447ffff072bb19199f3498000b6db6db6db4022223fffccc05d82db6db6db6d008888fe3f99a9734d34d34f34f23319b9806) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_57_58 : Covers36 30 57 58 :=
  span_of (c := 0xb3319999985816db6db6db6db40844447f353269e4734f34d34d34d2000b6db6db6db6da0846ec7f3319b9809) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_58_59 : Covers36 30 58 59 :=
  span_of (c := 0x16016db6db6db6db6da024816db6db6db6db6db68208980b6db6db6db6db6da08223cf2002db6db6db6db6d3822fff2005b6db6db6db6da0822223c65aeec16db6db6db6db41044447f2bbbbbb0b6db6db6db6da082211fcaeeeeeeeeeeeedb6db6dbb6dddddd88888f1cc9e79e44f2bbbbbbbbbbbbbbbbb6db6eeeeeeeeeeeeeeef9e79727c800b6db6db6db6db42044479800b6db6db6db6db402223c0016db6db6db6db4108888fe64844444411a36db6db6d1b444442223f9e2222208db46db6db6db6d110447f3ff1111e3446db6db6db468d111e3f9699) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_59_64 : Covers36 30 59 64 :=
  span_of (c := 0x31998eec2db6db6db6db6db6d00f34d2e6eeeed7777776db6db6dddddddaeeee9a4ba79a69a69a69a56666660b6db6db6db6db6db6d027ec8c9933331d348e9a6952a69a69a695348c1f312526667c99f2a79a795229ba69a4f919acdcec9899331ac0b6db6db6db6db684023cccd4d3494d3cd34d34d3c9b93333300b6db6db6db6db6da04444f88888888db6db6db6db6db44444444f989726633333353cd34a953cd274d34d348cc663e09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span30_64_71 : Covers36 30 64 71 :=
  span_of (c := 0x1999f34f34d34a9a69a548a79a4e9a69198f9333331ddddddddb6db6db6db6edb6eeeeef9a695377777777776dbb6db6db77777777774f2734f34d34f3776bbbbbbbb76db6db6dddbbbbbbb3e7952674999d9) (by decide +kernel)

private theorem seed30 : checkOwnerSeed 36 30 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append span30_0_6 (span_append span30_6_7 span30_7_8)) (span_append (span_append span30_8_12 span30_12_13) (span_append span30_13_17 span30_17_19))) (span_append (span_append (span_append span30_19_22 span30_22_24) (span_append span30_24_26 span30_26_28)) (span_append (span_append span30_28_29 span30_29_31) (span_append span30_31_33 span30_33_34)))) (span_append (span_append (span_append (span_append span30_34_36 span30_36_37) (span_append span30_37_38 span30_38_39)) (span_append (span_append span30_39_40 span30_40_41) (span_append span30_41_42 span30_42_45))) (span_append (span_append (span_append span30_45_49 span30_49_53) (span_append span30_53_54 span30_54_57)) (span_append (span_append span30_57_58 span30_58_59) (span_append span30_59_64 span30_64_71)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_0_5 : Covers36 31 0 5 :=
  span_of (c := 0x16564d65cf3c9f3cf3cd3cc9fefddddddbbbb6db6db77776eeeeefdd9d3cd3cf3c9cc9333331f22418c1f2e6973cf3cd34f3cb9e79a7931bf16db6db6db6db6db6da0e4cc4998dc89a793a79e69e4f9e69a79e7939a79e4ec99f16db6d5b6db6db6db6d03312e5b6db6db6db6db6db6d01b91cf23a5cf34f3cf3cf2e79e69e6918f8b6db56db6db6db6db68493123737cf27cf3cd3cd3cdf34f3cf2727cd9f2799189) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_5_8 : Covers36 31 5 8 :=
  span_of (c := 0x3318cc613cf3cd34f3cf3cd2279e69e79e43fffff8b6db6db6db6db680149ffffeeb6db6db6db6db6d001d9331989318cc633e69e79e79a79a79a69e79e7ffefddddddb6db6db6db6ed777777777c86666724d64c4bf3dfffb6db7dbfffffb7f7e1c918ccf9e79e79e792679e69a79a7ff77777776db6db6db6db76bbbbbbbbe4b399b3fffc55b6db6db6db6db400666e2db6db6db6db6db6db681d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_8_9 : Covers36 31 8 9 :=
  span_of (c := 0x8ffffffdf7fbfdfffbeffff1f483ffffeef6db6db6db6d7fffefc1ffffff96db6db6db6db687014bffffffadb6db6db6db6d000a499524cd2ffffeeeeeeedbbbb6db776dddddddddd853ffffddddddddddddb6dbbbbbbbbbbbbbbbb29a69a69266926449ffffffcb6db6db6db6db417614fffffff2db6db6db6db6d38b0a7ffffff96db6db6db6db6800a444016db6db6db6db6800a7fffffcab6db6db6db6da000cd3ffff96db6db6db6db6db40064ff96db6db6db6db6db680a780b6adb6db6db6da0199016db6db6db6db6da029b09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_9_12 : Covers36 31 9 12 :=
  span_of (c := 0x3998c7fffffffcb6db6db6db6f0000dc8a7973cb9e4cf9333493ffffffe2db6db6db6db680049337fc055b6db6db6db4003189b3127b3590631cf2e697367cf3c998ceec9ad7660050b400059123331812ffffffe5b6db6db6db6d00018b3cb9e5cfffffeeeeeeeeeeedb6dddddddaeeeeeeec53cf3cf3c98ccec98c6000a00001cd989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_12_13 : Covers36 31 12 13 :=
  span_of (c := 0x73cf2e4097ffffffff96db6db6db68000591cf2fffffffeeeeeeed7776eeeeeed77777776073cb9fffffffeeeeeeeedb6db6dddddddddddd81cffffffff76bb5db6db6dbb7777776bb03993cf3cfffffffff8b6db6db6da000071fff7ff8b6db6db6db68001cd9fffff82db6db6db6daa001cffffff85b6db6db6db6d000fffe02db6db6db6da0007726f800000001640000000012000140002cd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_13_15 : Covers36 31 13 15 :=
  span_of (c := 0xf9ac892b1cf2fffffffffbbbbbbbb6db6dddddddaeeec039e57499d93e47ffffffff16db6db6db6d0000eecc66eeec80000000166cec61fbfffff47dfffffdbfdfffff87f198c66b2e6e9a79e79e79e69fffffffffe16db6db6d0bbbbbb01cdfff8ffffff8b6db6db6da0bb00b33330cceceeecddd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_15_17 : Covers36 31 15 17 :=
  span_of (c := 0x3e63063149b9e5cffffffffffff8b6db6db4176000666666fffffffff16db6db6db6800033bbe780140000001aeeeece66c8e1498c6631ffffffffffbb16db6db680000e4f9e79e79e4e49999bfffffffff8b6db6db6da0001c964eecddddddd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_17_19 : Covers36 31 17 19 :=
  span_of (c := 0x3f03033591d91847ffffffffffbe2db6da00000727cd3cf3fffffffffffff8b6db685ddddd8003933264cfffffe3fffffe2db6db6d000006767fffffffe02db56da0000492cdddddddddd89e01f98c18c5f2e691d3647fffffffffffc55b6db40000b1d8d99b3ff800000000199b3bb580000000166cd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_19_21 : Covers36 31 19 21 :=
  span_of (c := 0xc0067cac8318e4d6648e49d933bb319b0000000002ca79ccd9aeec989fc061cc198c7cf27cf3c999ffffffffffffffcf6db6d000000c47ffffffffff0f56db6800000cccecffffffffc05b6db6d700009273ff000000000066cf260000000003b1989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_21_23 : Covers36 31 21 23 :=
  span_of (c := 0xff307033723fffffffffffffffeef7dfff7700001adcfffffffffffffffdd8b680000006764fffffffffffffffff16da0580001cf364f326677c9d4cdaeeeeecceeec4b8c0066631fffffffffffffffcb6da00000037fffffffffffffff2db68000000c198cd4e64f933bbb3bbbe0000000001d9ddddd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_23_24 : Covers36 31 23 24 :=
  span_of (c := 0x399f070e637ffffffffffffffffffbfffffff80000cdfffffffffffffffff2da0000000dc999d326c99d3ffffffffffffff0b6db400000e44c9bccdddddddd9d9dddd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_24_25 : Covers36 31 24 25 :=
  span_of (c := 0x18dc6003be3fffffffffffffffffffffffffffff387318ffffffffffffffffff2d000000037fffffffffffffffff96800000018ffffffffffffffffff1681600000661fff1fffe3c7ffdffe2da00000018ccecd9b364eceeec6732b36336000280002cd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_25_26 : Covers36 31 25 26 :=
  span_of (c := 0x330cff3fe66633e46bbbbbbbbbbbbb111111fcfffefdffe0000391231999c9e4fffffffffffffffff16da00000033fffffffffffffc05a0000003b3cc998cdaef33764ec9dd9d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_26_27 : Covers36 31 26 27 :=
  span_of (c := 0x319f111ff888db6db6db6db6d1ff8888f3e7e931f867ccf932c44446ec44444444446effff800000001a48372631fc47fffffdf802d000000493bb3b365766677677644ddd9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_27_28 : Covers36 31 27 28 :=
  span_of (c := 0x733319fe7c67ce49f3bbbbbbbbbb1111111111111111a2222223fffffe700660e48c6222222222222222222222100000000033932793fffffffffffffff00000000b19c9ccdc9927678000000000072199d98cd99cc89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_28_29 : Covers36 31 28 29 :=
  span_of (c := 0x39fe7f933a44444444444444446db6db6da22222223ff7e3dcccccf99ddddd8ddddd888888888888888888888888ffdff001498c7642222222110888888888440000000006b276444444444444444444447ffff00000000927fffffffffffffffffe2d000000b1667fbfffbbffc00000000b0ecdd99d9a99b1800000000033366cec933995989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_29_30 : Covers36 31 29 30 :=
  span_of (c := 0x2db6db6db6db6db6db689266666b2677243333e4ceccc63bbbbbbbbbbbbbbbbbbbbbb1001f80000018c66622222222222222222223ffff8000b0b0162993cf377766600e0055b680005ddddd9807002d5b68038177777679e0e005b6db6d00017777caeeeec99805ab6db6db6db6800602dab6db6db6db6800dcd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_30_32 : Covers36 31 30 32 :=
  span_of (c := 0x16db6db6db6db6db6da06666663333190ccceeeeeeeeeeeeec03adb6d011171ce01999998dc9ac8e4988888888888888888888ffffe00058005819d9df000e00280058bbbbbbbbbbb3b3cc980700156da00017777766676be6ecd933a4ee4d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_32_33 : Covers36 31 32 33 :=
  span_of (c := 0x1998cce49f3c9aeeeeeed6016db6db6db40403a93331c999dddddddddddddddddd803da0203ffffffffffa4ceeeed777777777776bbbb000007000e198cc39b21348c00e71dcb6db439cbbbbbbbbbbbbbb33333b26392666631893cc89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_33_34 : Covers36 31 33 34 :=
  span_of (c := 0x1764c6072db6db6db6db6db68033b01cb6db6db6db6daa00335d8075b6db6db6db6d000666bbbbbbbb005b6db6db6d000e73bbbbbbbbb002db6db6da001c0ec8e4cceeeeeeeeeeeeeeeeeec00b4001fffffe7e33339201600160003fffffffffffffffffff1d9066e001c0fff2d01cbbbbbbbbbbbbbbbbbbe64ac8039c1f96db680177777777777776666073f3ffcb6db6dae017777777777633319d9926631fe5b6db6db6db6db6db681c9989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_34_36 : Covers36 31 34 36 :=
  span_of (c := 0x59307b6db6db6db6db6db6d0a460e2db6db6db6db6db6803e4cec002db6db6db6db680033ccaa64ccc19d99233777777777776bbbbbbb000007000e19ddddddddddddddddddddd80003fffffffffffffff998d2419800381ff0b40e2eeeeeeeeeeeeeeeeec69201cffbfff96db68e05ddddddddaeeee933333b23b27993318e49989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_36_37 : Covers36 31 36 37 :=
  span_of (c := 0x18499dd930000b6db6db6da0001d93192ccce4c9333318c6000000001fffffffffffffffffff999e67930ce48e4e64ecf7ffffffffff6db6db6fffffffffdafdd8198ccfffffb6db6db6db6db6dffffff3189) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_37_38 : Covers36 31 37 38 :=
  span_of (c := 0x59b00b6db6db6db6db6d00d799b33b319b927766cb33b33316001600003ffffffffffffffffe666000000001ffffffffffffffffffcc000000001ffffffffffffffffffcc19acc66764ccc3b3cd26631d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_38_39 : Covers36 31 38 39 :=
  span_of (c := 0x313267640000000001dd9b3326433ccdd9b31900000016804447fffffffffffff92633e46392600000205a3fffffffffffffffffccc00001ffffffffffffffffffffffffff8199ce64eefff7fdeffeffff77fdfffefbfee43fffbffffbedb6dbfff7f3ffffea4c3189) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_39_41 : Covers36 31 39 41 :=
  span_of (c := 0x19c9b3bbbb000000000049b3666eeeeececcc0000005a01111fffffffffffffe9333198c1986331860c674826c9e65676760000000000b3600000000000c00000000000cc9dd9b5d933300000016804447fffffffffffff3932732b2630661b931860c666359) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_41_42 : Covers36 31 41 42 :=
  span_of (c := 0x3666ec9d9b9b33264b379992000000b4008ffffffffffecc93000b0005b402223ffffffffffffcc0000005a01111fffffffffffffcd646631999998330ccc06609) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_42_43 : Covers36 31 42 43 :=
  span_of (c := 0x1dd99dd93bb59bb2ccec000005b6da022223fffffffffff26666b20000000a022223ffffffffffffff36319999983a4e7ff1e3ff1fffbeffeffff1e3ff1fffe3c03309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_43_44 : Covers36 31 43 44 :=
  span_of (c := 0x1dd8cccec000014000059be432600000000200ffff64c000002d6db68e1111ffffffffffdc8000002db4084447fffffffffffcc000000b6810888fffffffffffff333926e690000000b6821111fffffffffffff64730df8c0e309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_44_45 : Covers36 31 44 45 :=
  span_of (c := 0xbbbbbbb33bbbb924cd980000016db6804447ffffffffff726000000b6d00888ffffffffffff980001605b680423fffffffffffe666633183fdc66e01bffffffffffb7fffff7ffffffe99) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_45_47 : Covers36 31 45 47 :=
  span_of (c := 0x17799ccdddddd9dd8cacccccccc0002ec16db6b81111ffffffffffccdc8cc633e7cc7e1f3e04dacec9d9d80000000001764ec199800000b6db4e0888fffffffffffc9e664960005d82db69c1111fc7ffffffffcdcb9318ccf998fc331809) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_47_48 : Covers36 31 47 48 :=
  span_of (c := 0x58000280003b0cdd919b0000000000591935c93339333a4f9e40005ddddddddddb77eeeec4447ffffffffff2e4c60cf8c66e009) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_48_49 : Covers36 31 48 49 :=
  span_of (c := 0x1777777625c9dd800016db6db4007fc788e64b2600000b6db6802223fffffe3f89800002db6db402223fffffffff24000b02db6db402223ffffffffe7724f9723000002db6da162237ffffffffe6b19f3330667e609) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_49_51 : Covers36 31 49 51 :=
  span_of (c := 0x177677776b2767990e498005d82db6db6d00888ffffffffcf3cf3cf2a46631999f30661f313776bb3b19bb260000b6db6db6da01111ffffc649998000b02db6db680447ffffffffc7cf34d3cf3a646633f33bf1809) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_51_54 : Covers36 31 51 54 :=
  span_of (c := 0x2d7767761998333e79e79a69723318cf9f307fffffff8ffffffffffffffffe3dc4daceeceec000b6db6db6da0017fc67c9ac999f3cd3cd365cb9b2923b33e63f7e24d666666198000b6dab6db6d00888ffffe72400005b6db6db402223ffffffc66600b5dd82db6db6d00888fffffffe79e69a79723e4600002db6db6da02223ffffffcccf9f0661989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_54_55 : Covers36 31 54 55 :=
  span_of (c := 0x5dd232000000000320000a0000064005b6db6db6db400454c8005b6db6db6db4008f4800b6db6db6db6da00888ff4800f6db6db6db6db402ffff240016db6db6db6da01111fffa40002db6db6db6d008888888f1a49205aeec16db6db6db402223ffffd205ddddd85b6db6db540221ffffe9a40bbb2eeed776db6db6ddad77777ffffd205ddddddddddddb6db6dbbbbbbb1111ffffe9a6919a6900002adb6db6da2ec46efffeee90000b6db6db6da162237fffee90000b6adb6db6d01111ff8f1a69a40005b6db6db6da02223ffffd34980888888888db6db6db6d1111111fffff81111111111b6db6db6db4444447fffffc2909) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_55_57 : Covers36 31 55 57 :=
  span_of (c := 0xf32323a4cce49aa64e4980bbbbbbbbbbbbb6db6db6dddddddddddfffb9e79a4f9e7973240005b6db6db6db6821111fff31cfb8c4d98000014000cd8c9d998005b6d5b6db6db40444444a67c9b2a405816db6db6db6d0e2223fffcccc73cf3c82eed777777777776dbbbbbbbb5dddddffffa69e69b726317c319d9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_57_58 : Covers36 31 57 58 :=
  span_of (c := 0xb26323ccd8016db6db6db6db5402223ccccc0bb05b6db6db6db6d00888ffcf327c8e79e79a69e4edc98cf66709) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_58_59 : Covers36 31 58 59 :=
  span_of (c := 0x3912016db6db6db6db6d00240eb6db6db6db6db6db4e08802db6db6db6db6db69c111e6c8385b6db6db6db6d5382223f90016db6db6db6db69c10f39e42c0b6db6db6db6d5382223f85aeec16db6db6db6da2c11e223c977777616db6dab6db6d282223ff25ddaeeeed776db6db6ddb77777762363ff25ddddddddddddb6db6db6eddddddd8888fe1cf3cf2242d777777776db6db6db6eeeeeeeeeeeef9e79e5cf2122c9f7ffffc47dbfdb6fb6f1fffff8989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_59_61 : Covers36 31 59 61 :=
  span_of (c := 0x760b6db6db6db6db6db6d018cc016db6db6db6db6af01111332c0b6db6db6db6db6d00888c9335ddddddddddbb6db6db6db6dddddd844469e79e473c9f34f3cf3cb9318335930cf2666002db6db6db6db6dae044478cf9a4a79e69e79e4e4f2e5c98005b6db6db6db6da01111e6002db6db6db6db6da104447d2666609) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_61_65 : Covers36 31 61 65 :=
  span_of (c := 0x1b3266372e69a473cf3cf34f2279591f2319893333b33e44f26a69e6c73cd3cd37776bbbbb6db6db6db6db6eeeeeeef9e6e9739900b6db6db6db6db6db68098126799199daec16db6db6db6db6db402224f909a79e473c9f34f3c99ae4ac9f89b5324cec9760b6db6db6db6db6da01112cd324e79a79e79e79e7972005b6db6db6db6db68bb11be7918cf9989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span31_65_71 : Covers36 31 65 71 :=
  span_of (c := 0x18b6db6db6db6db6db6db41ac9f3cd3cf3caeeeeeeeeeedb6db6db6eddddddddd377777777776db6db6db6edddddddd27c8e79e4eeeeeeeedddb76db6db6dddddddda9a79a697263b2616db6db6db6db6db6db4064c2db6db6db6db6db6db68493e7973cf3ce9939e79e6eeed7777776db6db6db7777777777cd3c98cd9723302db6db6db6db6db6db683189) (by decide +kernel)

private theorem seed31 : checkOwnerSeed 36 31 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append (span_append span31_0_5 span31_5_8) (span_append span31_8_9 (span_append span31_9_12 span31_12_13))) (span_append (span_append span31_13_15 span31_15_17) (span_append span31_17_19 (span_append span31_19_21 span31_21_23)))) (span_append (span_append (span_append span31_23_24 span31_24_25) (span_append span31_25_26 (span_append span31_26_27 span31_27_28))) (span_append (span_append span31_28_29 span31_29_30) (span_append span31_30_32 (span_append span31_32_33 span31_33_34))))) (span_append (span_append (span_append (span_append span31_34_36 span31_36_37) (span_append span31_37_38 (span_append span31_38_39 span31_39_41))) (span_append (span_append span31_41_42 span31_42_43) (span_append span31_43_44 (span_append span31_44_45 span31_45_47)))) (span_append (span_append (span_append span31_47_48 span31_48_49) (span_append span31_49_51 (span_append span31_51_54 span31_54_55))) (span_append (span_append span31_55_57 (span_append span31_57_58 span31_58_59)) (span_append span31_59_61 (span_append span31_61_65 span31_65_71))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_0_3 : Covers36 32 0 3 :=
  span_of (c := 0xf8b6db6db6db6db6d5b40333e79e79b5aeedb6db6db6db6db6edddaedcd3cf3cb9a79e6eeeeeeeeeeedb6db6db7777777777774f2e69a7931998c49d893e79a5c9ddddddddbbb6db6db6edbbbbb77776e54f3c9cf3cf3cf34f3c8cc16db6db6db6db6db6db40c624ccf93e5cf3cf2bbbbb77776db6db6db6eeeeeed774d349cddddddddddb6db6db6dbbbbbbbb5b9e74cf3777776db6db6db6db6db6eeeeee9e791f2b2cc89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_3_6 : Covers36 32 3 6 :=
  span_of (c := 0x1925993e4cdc9f3ca9b261f3cff777777776db6db6db6db77777777777cf27ffe2edb6db6db6db6db41776a6cf231b9312661f267cf34d3cf34f34f2e79e79e79734f272467c2db6db6db6db6db6db412524498ccccf9e47cf3ca4f3c8a79e4ce972fc7b6db6db6db6db6db680661989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_6_8 : Covers36 32 6 8 :=
  span_of (c := 0x764667c9f3cb9a79e4279a4b3cf3ffff96b6db6db6db6db42eeeeedcf27ffff9d6db6db6db6db6d02c664ec99bf3adb6db6db6db6db6da01b931219a49999d9ffdddddddddb6db6db6db6eeeeeeeeece5cf3cf2934ffeeeeeeeeeeeeedb6db7777777777777777c9cf3cc9e6cbffc2db6db6db6db6db4176199bffc2dab6db6db6db6da00631989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_8_9 : Covers36 32 8 9 :=
  span_of (c := 0xc198ce49b9e4e79e5a679e4e797ffffd65b6db6db6db6d05ddace4cfffffee5b6db6db6db6da0029349fff72db6db6db6db6db69c0631989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_9_10 : Covers36 32 9 10 :=
  span_of (c := 0x7a47fffffff6db6db6db6dbebffffe53c7f3fffdb6db6db6db7d7ffffc53fffffe5b6db6db6db6d000133fffffe2db6db6db6db6800067ffff05b6db6db6db6d00053ffffdf16db6db6db6db40014fffff7616db6db6db6da000a7ffffbbb16db6db6db6da000ccfffff777777776db6db6ddbbbbbbbbbb0534d34a9a69a69ffffeed777776db6db6db77776bbbbbb5dd3ffffddddddddddb6db6db6ed7777777765d3ffbfeeeeeeeeeddb6db6db77777777777629a7fffffc2db6db6db6db41776b14ffffff85b6dab6db6db417609293ffe016db6db6db6db4002954cffff0b6db6db6db6db6d001c9e016adb6db6db6da00a402dab6db6db6db6800cd9320002d00004c89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_10_12 : Covers36 32 10 12 :=
  span_of (c := 0x318e4866724e9e64f3cf3c9f2e4f933fffffffc2db6db6db6da0001ffffffc2d5b6db6db6d00049339366336400000000e462431b930ccf9e793bb3cf3cd3cb9e79b3e4667991ddd95e99) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_12_13 : Covers36 32 12 13 :=
  span_of (c := 0x1d6564cffffffff8b6db6db6db400039ccfffffffbe2db6db6db6d00005ffffffdd85b6db6db6d0000e6effffff7762db6db6daa0001cf3ff1f7ffbb5daeedb6db6dbbbbbb5d8073ffffffeeeeeeeddb6db6dbb7777777601cf3cf3cfe3ffff8cddddddddb6db6dbbbb5dddddd81cf2ffffffff855b6db6db42eeeeec2dcffdc7fff85b6db6db6d05ddac0e79e44f3fffffe05b6db6db6db4000e47fefff0b6db6dab6db4001cf367fff80b6db6db6db680072000280000166cdddd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_13_17 : Covers36 32 13 17 :=
  span_of (c := 0x7fffff8fe23fff7dfe8ffffff8f01998331d99f3cf2e7fffffffffdddddddddb6dbbbbbbbbbb000e79b493cc867cdde66cdddc95aec480b18cc333e79e79a79e79e6cd24cccc7766dc0000000007776776322439983319ffffffffff16db6db6da000019f27cb9e79a54f261d9e4ccccecc6599666c480c6330ce4999f3cf3cf34d3c8cecf263a4ccecec9dd989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_17_19 : Covers36 32 17 19 :=
  span_of (c := 0x1f8018c66664cf93e79e79e6c9e64c6667fffffff805b6db6d00001766ec99dddde66eecf00318ccbbffffffffffc5b6db54000006674d9e79ba79e791fffffffffff85b6db6d05d80029b233b3b3674dd9b5dddd989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_19_21 : Covers36 32 19 21 :=
  span_of (c := 0x70cc0f98337fffffffffffffdedb6d0000003b267c9f2e648dffe23f8ffffff875b6da000002930ec9ddd9266cddddd9ddd89e730e660cc6667c9d2ffffffffffffbbbbbbbbb6eeeeeeeeec000391fffe3c7ffdffe16db682eed60001a498667fffffff805b6db6d00002499c93b29200000000031d9d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_21_23 : Covers36 32 21 23 :=
  span_of (c := 0x1f0c0ddc8cc333ffffffffffffffdd85b4000000e4f99267fffffffffffffffc2db40000003fffffffffffffff0b6da000058064c764ec66d600000000160266cd935dd9bbb121f0071ac99c99f27c999f26663b36799ffffc07000000001ddddddd8cdd989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_23_25 : Covers36 32 23 25 :=
  span_of (c := 0x60cc7c0ccc19bffffffffffffffffe5b4000000199d97ffffffffffffffffc28000000732433198caecdac64c00000005003323366ef9bbb3b224c1f180cf8b24919f2765664fff8ffff1e3ffefffe2da0000001fffffffffffffffc5b6d0000003330ecd9137799b366ef32b5d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_25_26 : Covers36 32 25 26 :=
  span_of (c := 0xc2930c0c6fffffffffff8ffffffffffffffffe0700b33fffffffffffffffffc50000000199ffffffffffffffffff80000000393b33fffffffffffffffff85a00000006726caeeecec600000000000cdd9bbbb3b189) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_26_27 : Covers36 32 26 27 :=
  span_of (c := 0x3e7c6a4ff30e724ccccc22222222222222222223fffca000000033311111111111111111111fffe00000000e4ccc767ffffffffffffffff0b68000001ca4c9bb593bb3bb3bb335d9d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_27_28 : Covers36 32 27 28 :=
  span_of (c := 0x3f773cccc6667dffe6bbbbbbbbbbbbb11111111ffffffffffffe00001866666222222222222222222223fffc0000000033e6c9ffff11fc7fffffc0280000007ca49d93e00070000000b1d8c0e00000000333cd931800000000593b189) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_28_29 : Covers36 32 28 29 :=
  span_of (c := 0x392663308d888888888888db6db6db68888888fffffff33ff8666666661111111111111111111111100000000033cc999acffffffffffffffffff85000000031d8cdfffffffffb8000000000992eec89ccd9d8777991d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_29_30 : Covers36 32 29 30 :=
  span_of (c := 0x66464c64ec072db6db6db6db6d0223ff0c66660333333121a4f26633e6dfffffffffff002a800177777777777499aecdd80002db6db68000bbbb3b30002db6db6db4002c493000b6db6db6db40005d9ddaec89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_30_31 : Covers36 32 30 31 :=
  span_of (c := 0xcc8667677608116db6db6db6db40447f07c993ccc93033193bbbb5ddddddddddd804141ffe00007333199999aec7ffc7fff8f1fff7e0000b17777777777777635d987760e002db6db680016bbbcc99dd98ceedc989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_31_33 : Covers36 32 31 33 :=
  span_of (c := 0x305b6dab6db6db6db6db5d2433333bbb002db6db6db6db6808b81aeeeeec00b6db6db6db5e845c70ce4e64077777777777777776005b6808b8e7001999d93248cccd64f937fffffffffe01edb681c5dddddddddddddd999966c987002db6db6db68502eeeeef9339266b2631989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_33_34 : Covers36 32 33 34 :=
  span_of (c := 0x16db6db6db6db6db6db683cce64c6b27c8ccd7777777776005b6db6da000e033cc9ddddddddddddddd800b6d0007000d48d24f32e7326010001000005800580333000000e00177777777777777777777667cc930039c7716db4382eeeeeeeeeeeeeec6791c933cc9ce3b8b6db6db6da00bbbbbbbb0f3266633716db6db6db6dab6db780e2db6db6db6db6db6db403189) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_34_35 : Covers36 32 34 35 :=
  span_of (c := 0xb6db6db6db6db6db6db45902db6db6db6db6db6db40c0f6db6db6db6db6db6d01e6463b263a4c6724eeeeeeeeeeeeeec00b6db4003800f932eeeeeeed776bbbb380b4003bffdfffdcc63392b324cec9800000fc005aeeeeeeeeeeeeeeeeeeee4d9e6900007ff8b6d0e0bbbbbbbbbbbbbbbb33301cfcfff156db6b83977777777777666666e7e7ff8b6db6db6da016bbbbbbb0ccec9ffe2adb6db6db6db68e0598ffe2db6db6db6db6db6de00cf91d9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_35_36 : Covers36 32 35 36 :=
  span_of (c := 0x0) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_36_37 : Covers36 32 36 37 :=
  span_of (c := 0x7643adb6d5b6db6db6db6d033b18ceeeed6705b6db6db6db6b8001ddddddd8016db6db6db400019ac99c93bbbbbbbbbbbbbbb1c0b6dae01dffffffffe4d7776f77777777776e00b400effffffffffe4ad7777777777777777777776000ffffffffffffffffffe724cccecccc00001ffe5038bbbbbbbbbbbbbbbbbbb3b3c9e66498cccccd65fffffe5b6db6dab6d5002eeccee48ccfbdb6db6db6db6db6db6d04909) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_37_38 : Covers36 32 37 38 :=
  span_of (c := 0xb264cd8ccceccd776b001cb6db6da000019b33b25aeeeeeeeeeeec00000073ffffffffec9e66e9333b3331997c8073ffffffffffb6fffffdfff777777777777726c9867266764d64b09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_38_39 : Covers36 32 38 39 :=
  span_of (c := 0x76402db6db6db6db6db40a4cc63b16002db6db6db680001998eeeeeeed60005b6800003999dd9b2a46330e00000001fffffeffffffffffff3b26000000007ffddddddddddddddddddddd999800007e7fff7effff77eeeeeeefddddfbbb26633926335930cc31d959) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_39_40 : Covers36 32 39 40 :=
  span_of (c := 0x77619ddd9b27766799b37619d4c98000000007fffffffffffffffe6764666666618001ffeffff7fefff77ffdffffbf7ff0326603931809) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_40_41 : Covers36 32 40 41 :=
  span_of (c := 0xb36732663b3b00000000002c8c02c00000000099ccac8cd9336b000000a00efffffffffff9980000005a0088fffffffffffffe6e4ce48499f33e663f09ffffffffffffffffffffffffffffff7f98673009) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_41_42 : Covers36 32 41 42 :=
  span_of (c := 0x166ec66eed676bb3bbb3b0000005a0027fffffffffe7c980000005a0088ffc78fff8ffff1e321c931999f3333164c7c9219809) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_42_43 : Covers36 32 42 43 :=
  span_of (c := 0x2ef321dd99d9bbccd919000e0000000ffffceec19999d9318000000280888ffffff8fe23ffff80000001404447fffffffffffffe66667c600078ffc7ffffbff1fff1e3fff7fffefd8ff80e6309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_43_44 : Covers36 32 43 44 :=
  span_of (c := 0x312bbb319b364c000000000003300000000003fe227660000000b6d01088ffffffffffff8000000b6808447ffffffffffff98000000b404223fffffffffffff9999980000002d036223fffffffffffff999999f73e431801b89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_44_45 : Covers36 32 44 45 :=
  span_of (c := 0x3bbcc9aec64ed763233cc998000005b6d1c1ffffffffffffe66323727c8cc000000b6d0111ffffffffffffe667ccf830cce1f09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_45_46 : Covers36 32 45 46 :=
  span_of (c := 0x5d90000000008c9daeecc0000000000b2b200000000100ff8c9d99800002db6d500447ffffffffe4d939292319f20000002db40223fffffffffffe764ccf9fe0c33387489) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_46_47 : Covers36 32 46 47 :=
  span_of (c := 0x1799bbbb9377766266cecc1d20000b02db69c088ffffe3ffffff24cf9e7900000e0b6dae5888fffffffffffcc0000016db5c088ffffffdfe37f80280005b6d0088fffffffffffcc000002db6d70447ffffffffffe6666730cf8009) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_47_49 : Covers36 32 47 49 :=
  span_of (c := 0x5ddd8cdddd9d95800016db6db4007fffff336300000b6db6da008fffffffff99326000005b6db401ffffffffffff26a5cb93352764ccccf8e730c26cdd8776766c9dd9800005b6ad001fffff113330663260001777616db560223ffffffffffd3cf3c8cccc7f8ccfcc009) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_49_51 : Covers36 32 49 51 :=
  span_of (c := 0x2ece66ceed63200000000039cd9c935f3993e794972e4f95933000016db6db68088fe3fffffe767ccc70ccb366eeec00000014059cc999d93b00002db6db6800fffff99980000b6db6db780447fffffffe4c1f34d2269a79493333337333933009) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_51_54 : Covers36 32 51 54 :=
  span_of (c := 0x59bbb19999f3ca4c9330a69a793e79e4666660002db6db6db6d0223fffff133ee61f3c2466ec313767cc9664e49873cd3c9f3c9a4980000b6db6db680447ffffe226666004444444446db6db6d1111111fffff8899cc33fc26cec93993e4f9300005b6db6db6d00447ffffe724cc39e400bbbbbbbbbbbb6db6eeeeeeec6c7fffffffa79e79e4d24ccc0000b6db6db6808ffffffffc7c330ccc09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_54_55 : Covers36 32 54 55 :=
  span_of (c := 0x2ecdacecccf9319802c0b6db6dab680223fffff3b21c80bbbbbbbbbbbbb6db6dbbbbbbbb111ffffff34f3cf3c9a4998000f6db6db6db68088fffffccccc3e4ff89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_55_56 : Covers36 32 55 56 :=
  span_of (c := 0x1d80000000148990000000000cdc90016db6db6db6db401111fe90052db6db6db6db6804447fe320002db6db6db6da01111ffff48000b6db6db6db402223c447fa40005b6db6db6da01111ffffc99300bb05b6db6db6da01111ffffe92929a40bbbbbbbbbbbbbbbbb777777777777777f8ffe9a402eeeeeeeeeedb6db6dddddddddddfffff4d2017777777776db6db6ddaeeeeeeefffffa4cc800016db6dab6d01111ffffc640005b6db6db6db40888fffff49d3c08888888888db6db6db6da22223ffffd211fc7fffde23edbfdf78ffc7ffca67fa47f89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_56_58 : Covers36 32 56 58 :=
  span_of (c := 0x1764cedcac98c0b02db6db6db6db470447ffe9a5cf34d3cdf2a46a4f91999999f3026ece640500028001e65646626480016db6db6db6d01088ffff3319df3cf3cb9723be4660005b6db6db6db682111fffe6666666389) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_58_59 : Covers36 32 58 59 :=
  span_of (c := 0x166c0000280004f36e564038b6db6db6db6da03ffff2120bb05b6db6db6db6d00447f1e45aeec16db6db6db6da0088fff973cf22eeeeeeeeeeeedb6db6db6eeeeeeec447ffcf22d777777777776eedb6eeeeedddddddddfff9e42eeeeeeeeeeeeeeeedb6eeeeeeeeeeeeeefffcadc8002d5b6db6db6d1776377ffe40016db6db6db6da176237ffb20005b6db6db6db6d008dffe48002db6db6db6db680447ffc8002db6db6db6db68088fff9b3e444442223ed1b6db6d1b6da2111ff8f399b209) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_59_60 : Covers36 32 59 60 :=
  span_of (c := 0x164000294000016db6db6db6db6da024998c6002db6db6db6db6d38111ff9196bbb05b6db6db6db6d2c088ff49b9e4cf92eeeeeeeeeeeeeeeedb6dddddddddddddddffcf22eeeeeed6bbbbbbb6db6eeeeeeed6bbbff91a9000b6db6db6db6da5ddddddffcf2000b6db6db6db6db5c088fe66002adb6db6db6db68088fe6674f3309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_60_62 : Covers36 32 60 62 :=
  span_of (c := 0x5982db6db6db6db6db6db406724332ec16db6db6db6db6da0088f2e79e5cdf3cd3cf2a5cb9cc98005b6db6db6db6db402226663267cc4d9932198016db6db6db6db69c044798016db6db6db6db6d70111e1605b6db6db6db6db5c04478d4f3c89e439e79a6913c98ec8005b6db6db6db6dae023cccccfb89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_62_64 : Covers36 32 62 64 :=
  span_of (c := 0xcc16db6db6db6db6db6da093246bb05b6db6db6db6db6b803ecf2e6eeeeeeeeeedb6db6db6db6ddddddd864f23e79a79e7952e5c9c9005b6db6db6db6db6da013333331364e486724ec9a9e79e790e79a79e7933002db6db6db6db6db68588c933e4cc4222236db6db6db6da36d111111309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span32_64_71 : Covers36 32 64 71 :=
  span_of (c := 0xc5b6db6db6db6db6db6da0ccc6e79e5cc9e5cf3cf3cf3ca972e69e4616db6db6db6db6db6db68624cc9349f3cf3cb9e69e790e6eed777777776db6db6dbbbbbb7777cddaeeddddbb76db6db6dbbbb7776a79a69e790c99989330ccf9b3cf2a79a79e439e649f3cf26333e4c48b6db6db6db6db6db6db42c82db6dab6db6db6db6d0526e47cc9734d2e69ba69e79523736633330b6db6db6db6db6db6da389) (by decide +kernel)

private theorem seed32 : checkOwnerSeed 36 32 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append (span_append span32_0_3 span32_3_6) (span_append span32_6_8 (span_append span32_8_9 span32_9_10))) (span_append (span_append span32_10_12 (span_append span32_12_13 span32_13_17)) (span_append span32_17_19 (span_append span32_19_21 span32_21_23)))) (span_append (span_append (span_append span32_23_25 span32_25_26) (span_append span32_26_27 (span_append span32_27_28 span32_28_29))) (span_append (span_append span32_29_30 (span_append span32_30_31 span32_31_33)) (span_append span32_33_34 (span_append span32_34_35 span32_35_36))))) (span_append (span_append (span_append (span_append span32_36_37 span32_37_38) (span_append span32_38_39 (span_append span32_39_40 span32_40_41))) (span_append (span_append span32_41_42 (span_append span32_42_43 span32_43_44)) (span_append span32_44_45 (span_append span32_45_46 span32_46_47)))) (span_append (span_append (span_append span32_47_49 span32_49_51) (span_append span32_51_54 (span_append span32_54_55 span32_55_56))) (span_append (span_append span32_56_58 (span_append span32_58_59 span32_59_60)) (span_append span32_60_62 (span_append span32_62_64 span32_64_71))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_0_3 : Covers36 33 0 3 :=
  span_of (c := 0xc5b6db6db6db6db6db6d01d93b3cf27cd27ca9e79e79e79e4934f36524c18b6db6db6db6db6db6db4491262db6db6db6db6db6db680e49c9e4ec89e6eeeeedbbbb6db6db6edddddddd97254f3cd34f3cf21d3cf233016db6db6db6db6db6db682644863e79e791f34f3cf3cf3cf3cf34f3cf21998b6db6db6db6db6db6db419e99) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_3_5 : Covers36 33 3 5 :=
  span_of (c := 0xecfe5b6db6db6db6db6db680339367cf274f3ca9e6f9e797253777776b76db6db6db6db6eeeed77774f363309224cc585b6db6db6db6db6d50063e6eeeeeeeedb6db6db6db6dbbbbbbbbbe79e5cf34f3cf3cf3cf3cf34f2661982db6db6db6db6db6db40662db6db6db6db6db6db6d1489) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_5_9 : Covers36 33 5 9 :=
  span_of (c := 0x6333339267cf3cf34f2a79e793e79e43ffffce5b6db6db6db6da0584933330b399123199999c9ffdd82db6db6d5b6db41603e79e69e7953cd3cf3cf3c9cc93e548b3b12633333333b37cf34c953cf3cf3cf3c874d937ff8eab6db6db6db6db401242c16db6db6db6db6db68291233b06e4e9be5cd3cf3cf3cf37cfbbbbbbbbbb6db6db6db6dbbbb5dddddf3cd3c9ffc3adb6db6db6db6db40b196624c16db6db6db6db6db6824d9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_9_10 : Covers36 33 9 10 :=
  span_of (c := 0xe18cf933b267cd3cf3cf2a79e64f2e690e4999316001450000189) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_10_11 : Covers36 33 10 11 :=
  span_of (c := 0xfffe23ffffff6dfefbffff88f1f4a4bffffefedb6db6db6db7fffbfe332ffffff2db6db6db6db6800291ffffddacb6db6db6db6d000290cd34fffff777eeeeeedb6db6db7777777776053ffffddaeeeeeedb6db6db77776bbbb029699feeeeeeeeeeeeeeeeeedb777777777777777614e99a4e97fc7ffd62db6db6db6da177777614d3fffffee2db6db6db6db417601ffffffb8b56db6db6db40b029ffffff716db6db6db6da0002669a7ffff70b6db6db6db6da0029fffee2adb6db6db6db68004cb802adb6db6db6da0013200b56db6db6db6d00524cdd8c89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_11_12 : Covers36 33 11 12 :=
  span_of (c := 0x18c0ccc18f9e79e5cfffffeeeeeed7777776ddddbbbbbbbbbbb029e79a793e4ffffffff0b6db6db6db681600f93339252000a00000198000000a07274e99) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_12_13 : Covers36 33 12 13 :=
  span_of (c := 0x1fffffffffffefffffffffffff387ffffffffdb6db6db6dbfffffff839fffffffcb6db6db6db6d000391ffffff7616db6db6d5a0001caefffffbbbb16db6db6d50000e7fbf7ffbbbbbbbbbb6db6db777777777601cf3c9cffffffddddddaeedb6db6dbbbbbbbbbbb004f3cf3f8f1fffe0ab6db6db685ddddd81cf3fffffff82d5b6db6db417600fffffffc16db6db6db681601cfffffffe0b6db6db6db400009e44f2ffffc0b6db6db6db6da0039b099226ec0005a0000489) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_13_15 : Covers36 33 13 15 :=
  span_of (c := 0xe66a42c998923e79e79734f3cfff8f1fffe05b6db6da05dac02c999d9ffffffff82db6db6db68000727ffffffc16db6db6db6d0000f93b5dd9dd9b126663033cc8b2e79a79e54fffffffbbbbbbbbbb6db6dbbbbbbbbbbbb014fffffffbbbbbbbbbb6db6dbbbbbbbbbbbb014f3cc93b27ffffffff05b6db6db6d0000a6cfffffff05b6db6db6db400092764cb193bb24c89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_15_17 : Covers36 33 15 17 :=
  span_of (c := 0x19ff2303fffffffffffff6db6db7fffffff000c18f9e79e5cffffffffffe0b6db6da177777600526764cffffffffe02db6db6da00001c9ffffffff82db6db6db6800072726ecddd9d9ddd8900c31ffffffffdfff6db6db6fffffce00493927cf3cf3cd9e54f23267930ccdf800b6db6db6da00018cd76e4050168000cc89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_17_18 : Covers36 33 17 18 :=
  span_of (c := 0x1d90c66749e66c8fffffffffddd85b6db6800000dcf34f3fffffffffeeeeeeeeeedb6eeeeeeeeeeec00721ffffffffffc16db6da0bbb5800a564ccffffffffff82db6db6da0000197fffff005b6db6db400033376cc985d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_18_20 : Covers36 33 18 20 :=
  span_of (c := 0x61fe46067241a4f3c998e9333333fffffffc016d5b6800003ffffffe02adb6db680001c99999866000000000c00000000e4e489ee1998c2c88fffffffffffffb6db6fffffffe0006291888ff7ffffff7777777776dbbbbbbbbbb00039e79e5c9c933e4cceccc679bb66464eecd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_20_22 : Covers36 33 20 22 :=
  span_of (c := 0x1c007c349b2666667cf2724f97fffffffffffffc16db40000029b266764c197e00000000004cddd9e64b1d89300198633bbfff1e3ffe3ffe5b6daa000000cccf9e79e4f9fffffffffffffc16db682ec00b072ccfffffffffffffe0b6db4000000c47ffffffffff055b6da0000033b265dd93666ec5d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_22_25 : Covers36 33 22 25 :=
  span_of (c := 0x31b8066e618cccecd9f3c9f3fffffffffffffffff0b4000000198eccec999daeeed776b5d89060cff327c0ccc595999d97ffffffffffffffb8b6d000000493cc9dd9bfffff80000000001ddd8000000000019bb3bbbbbb331271ce66303b262cb327c9f23333333b27fffc000000000049dd9bbb199d8cd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_25_26 : Covers36 33 25 26 :=
  span_of (c := 0x692300f8cca4764ccffffffffffffffffdf0a00000003333333ffffffffffffffffc168000000e4676777777633995aeeed664c89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_26_27 : Covers36 33 26 27 :=
  span_of (c := 0x60cfcf9819ffffffffffffffffff96800000018b527643fffffffffffffff05b6800b000493bbb2766e0000000000199007000000000b00000003800b19b37659989b0002d14002489) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_27_28 : Covers36 33 27 28 :=
  span_of (c := 0x3b9fe3c447fe236db6db6db6da3c7ffc7f9233370f9c667777777777777622222223ffebff7ff80000198cc444444444444444444447ffc000000003333333ffffffffffffffffc16800000092fffffffffffffc0000000006795d9b367321932766ccc2c989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_28_29 : Covers36 33 28 29 :=
  span_of (c := 0x38e7e733199f3fc333063ccf2633fffffffffe700000000019dd9d99dd993640000000000bb58c9d98c89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_29_30 : Covers36 33 29 30 :=
  span_of (c := 0xc6676004b6db6db6db6db47fffff933333319999d2333333bbbbbbbbbbbbbbbbbbbbbb1000000000180040004000000000333927c78888888888f1e22223ffe0000b000b1cc9936ccd9b3bbb26b0000b6db6db4000b5d9e64ec762ce489) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_30_31 : Covers36 33 30 31 :=
  span_of (c := 0xc667533ed76010b6db6db6db6808ffddce9bbbbbb0205b6db6db6d011ffbfe1998cccccdce9ccf2600100010000000003933333111111111111111111111fff0000b000b0392777fffffffffff0000001777777777776764eceef800016adb40002eeeecd7724cc7765d989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_31_32 : Covers36 33 31 32 :=
  span_of (c := 0x2db6db6db6db6db6adb4a418cceeec00b6db6db6db6da1ffe7e6cddddd8705b6db6db6db4047f3f493ccf399199f231999c919e66499888888888888888888888fff8002d777777776bb5ddddd9c9338007002d005ddddddddddddddddddf233180380156db6801777777777776601c00b6db6da3817777777777633332000b6db6db6db6802eeeeee4998cc0e489) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_32_33 : Covers36 33 32 33 :=
  span_of (c := 0xb6db6db6db6db6db6da0c1acf277776005b6db6db6db683b8e24eeeeeec702db6db6db6d00b8e1893392333b2777777777777776bb070b6805c70004919dddddddddddddddddddddac003b81c0038eccccce4f379933800700141c5ddddddddddddddddddd9b80070016805aeeeeeeeeeeeeeeeeef94933007000b6db400bbbbbbbbbbbbb3e6ec986000b6db6db6db68059777724c005b6db6db6db6d038bbb31d8196db6db6db6db6db6db68189) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_33_34 : Covers36 33 33 34 :=
  span_of (c := 0x0) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_34_35 : Covers36 33 34 35 :=
  span_of (c := 0xb6db6db6db6db6db6db41816db6db6db6db6db6da0666666332eeeeeed6016db6db6db4001d49aeeeeeeeeec00b6db6db4001c0cecaeeeeeeeeeeeeeec1c5b6da000e00777777777777777607156d0007001dddddddddddaeeec00b54001c0033bbbbbbbbbbbbbbbbbb002d000fdfffffffff77777777777777777760050007000e61999869364dc00381dc002d7777777777777777777631c93333b266738ee16db6db6da00bbbbbbbbb392671dc2db6db6db6da0717761f266199f27489) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_35_37 : Covers36 33 35 37 :=
  span_of (c := 0x1666666663b25dddddd8385b6db6db6d000124c724d777777777777760e16db68000006763326486660fc003800003800fc00c3199998e9cc999999f3fefffe2db6db6db680e5dddddd9dd9eefffe2db6db6db6db4382eeeccccc3fc5b6adb6db6db6db6d0149d989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_37_38 : Covers36 33 37 38 :=
  span_of (c := 0x39302db6db6db6db6db6db40ccecd992b265dddddd8016db6db6db4000526bbbbbbbbbb01cb6db6db40000466633bbbbbbbbbbbbbbbb380b6d003bfffffffff9bbbbbbbbbbbbbbbbbbb00b6801dfffffffffceeeeeeeeeeeeeeeeeeec016801dffffffffffc930ce4831f2666301cfffffffcb6db400bbbbbbbbbbbbbb3333b26666fffffffcb6db6db6db683f17777724e49d930cf96db6db6db6db6db6db407cd9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_38_39 : Covers36 33 38 39 :=
  span_of (c := 0x6b5accec58005b6db6db4000593a993b3b199f264c8e4c9000000000fcfdfffffe7efffe764ccc00000000fffbbbbbbbbbbbf77777777766666333491998c1c91bfffffedf6db6db6db6dfffffffccc09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_39_40 : Covers36 33 39 40 :=
  span_of (c := 0x59016db6db6db6db6db4033676766332ceecddddddddd80005b6800007f646777777777777600000071ffffffffe279b1600160028011ffffffffffffff9964e48000000003ffeeeeeeeeeeeeeeeeeeeeecc666663ccc9333393e4c6567ffdffb6db6db6dbedb7d7efff324989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_40_41 : Covers36 33 40 41 :=
  span_of (c := 0xb2b5ac7c8b0000000000127633766c66658000000003fffffffffffe3a46799000000000fcfdfffffe7efff3e79333333183199981998609) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_41_42 : Covers36 33 41 42 :=
  span_of (c := 0x72764c999d959966b233760000000001fffffe6b1958000000002ff8ffffffffff260000002d003ffffffffffffffcc98cccc18ccc6333331fbffffe7fffbffb7f7ffffcfeffe6018c09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_42_44 : Covers36 33 42 44 :=
  span_of (c := 0x39b30633300000000001533676764c666392666000000140211ffffffffffffffc9e4cccccc63e1bf330e67c26ceecc66c9acddaeec0000000000fff1133b23b0000005b680223ff1fffffffff1260000002d00447fffffffffffff92633330693cc6e6667c0a4609) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_44_46 : Covers36 33 44 46 :=
  span_of (c := 0xb400058000000006000000002cdd9b3bb36bccd9b19926330000002da38e3ff1fffffffff93499cf2662c666e31fffc78ffc7fffdbffbfffc47ffc7fffd99b9806b366eeeeed777533777764d6663199f26666764c630630c39f09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_46_47 : Covers36 33 46 47 :=
  span_of (c := 0x2c000140001d9ddddddd800000000007ff3277666cc8000005b6d0023fffffffffff330000005b68011fc7ffc78ffff1333939262df98df98cc0e3f88fffff7db7fffffc7f11ff89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_47_48 : Covers36 33 47 48 :=
  span_of (c := 0x166ecbb0c9980000000001e49d99d9b93b2725c9f26666000000b6da008fffffffffffccc000002db6de047ffffffffffe6666fc8630c389) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_48_49 : Covers36 33 48 49 :=
  span_of (c := 0x2eeeeeeccec0000000000e26ea66cccd26c800000b6db4008ffffffffffeb20001760b6db4008fe3ffe3c7ffcdc80005aeeeeeeeeddbbbbbbb11fffffffffff933e4000002db6d0bb11ff8f1fff1ff8000002db6d0588fffffffffff64cce933199dc009) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_49_51 : Covers36 33 49 51 :=
  span_of (c := 0x2eecbbbbccd9b339200005b6db6db79c08ffffff89d93333b264cb9e693b266000002db6dbc023ffffffffe674999b99c6704d98000000007667625766d99b199d9893a7939e4000005b6dab2eec6ffffffffff9d831f0dff19809) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_51_52 : Covers36 33 51 52 :=
  span_of (c := 0x66638000000019c931d900002db6db6db780223fffff9263319800b5ac16db6da0047fe3fffff93cf3c9c9f200000b6db6da17623ffffffff31c8ccdc666e609) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_52_54 : Covers36 33 52 54 :=
  span_of (c := 0x2eeeed6b39930002db6db6db6da03ffffe24e49d99233e79e4017777776bbbbb6db6eddddddd88ffffff89b9e44f3499f266666e67ffffffe3fffffffffffffffffe3c6e26ef32bb35d93b30000b6db6db6da0047ffffe66600070b6db6db4008ffffff8898cf9be6953cf2000016db6db45dddddffffff889f26764e480002db6db6db4047fffffc44ccc6618df89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_54_55 : Covers36 33 54 55 :=
  span_of (c := 0xbbbb2c8cc0005b6db6db6db407fffff930000b6db6db6da0047fffff993e400b02db6db6db4008ffffff98f9bb3c805dddddaeeeeedb6db77777777623ffffff4b9e4f9e4eccccf9f306309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_55_56 : Covers36 33 55 56 :=
  span_of (c := 0x2d00000000000014966b330002db6db6db6da00ffffff931933300bbbbbb0b6db6db680111ffffff3cf3cf34b9e79e79300005b6db6db6d0588fffffcccc0005b6db6db6db4088fffffccccc7c3189) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_56_57 : Covers36 33 56 57 :=
  span_of (c := 0xb4000699b266c00000500019b0005b6db6db6db6d0387ff48005b6db6db6db6d00847ff4c90002db6db6db6da0efffffd4c8000b6db6db6db40211ff8ff48000b6db6db6db40211ffffc66480b5dd82db6db6d5a0108fffff48177777616db6db6d500847fe3f981777777777776db6db6dd97777623f94cffe902ed7777777776db6db6eeed777623ffffd34817777777777776db6db6eeeeeeeeeefffff12a40177777777776db6db6eeeeeeeeeefffffa402eeeeeeeeddb6db6dbb777777777ffffd20177777777776db6db6eeeeeec6eefffffa690000b6db6db6da177637fffee900005b6db6db6da03623ffffd200016db6db6db680847ffff19cc80016db6db6db6da0847ffffa4c0016db6db6db6da088ffffe633df8ffffe3fff7dbeff7f1e3ffffff99709) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_57_58 : Covers36 33 57 58 :=
  span_of (c := 0x160001414003bccc9b36005b6db6db6db6d50e08f30005b6db6db6db6d0e08ffd640005b6db6db6db43823ff1e4c9b93a474f3ce99e4e79e4c4919f18f89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_58_59 : Covers36 33 58 59 :=
  span_of (c := 0xe40002800059bb005b6db6db6db5680048016db6db6db6d50039005b6db6db6db6d28e07b90005b6db6db6db6d1c08ffc016396db6db6db6da381111fc481760b6db6db6db6d1c08fff9cf3c82eeeeeeeeeeddb6db6db6eeeeeeeec47fff9e79e42eeeeeeeeeeeeeeeedb777777776bbbbbfffe79390002dab6db6db68bbbbbbfffe4000b6db6db6db68bbbb1bfffe4000b6db6db6db6d3aec47fff90000b6db6db6db6da023ffe0016db6db6db6db6d1047fe3264f77e3fffc7dfefb6fbe8ffc7fff989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_59_61 : Covers36 33 59 61 :=
  span_of (c := 0x2ce9bccc9b926002db6db6db6db6d3808fe24f2e6cdcf25ddddddddddddddddb6dbbbbbbbbbbbbbbbff9e69e4b3e4c52be6e279300000a000cc9c9333180bb05b6db6db6db6d0023ff93ca93e5cf22eeeeed7777777776db777777776bbbbbfff3cf349cf2660c666309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_61_63 : Covers36 33 61 63 :=
  span_of (c := 0x16db6db6db6db6db68160b6db6db6db6db6db6d01980b6db6db6db6db6db4052662c0b6db6db6db6db55c022329e5cf3cb9e79a69e4e4f931ca4f3120002d500012459e4cc5d82db6db6db6db6da03ffcd95ddddd85b6db6db56db6801793cdf3cb9e79e79a562d777777776ddb6db6db6edddddddddfe69e4ccc002db6db6db6db68011e676667f89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_63_68 : Covers36 33 63 68 :=
  span_of (c := 0x72156db6db6db6db6db6d0a41a9e79e69a79a79e5cf3cf3cc9734d3cf26666279031d9e649d34d3cf2e79e5cc9734d3cf2666616d5b6db6db6db6db6da7227939364ccdcf253cb93e5cf3269bbbb5ddddddddb6db6db777776bbbbbe79393e4c59e2793926666e6c9487cf2e79e69a791cf260c626c0b6db6db6db6db6db6de03218cf9bbbbb0b6db6db6db6db6db0389e69e499e4dcf3cb9d32a4ccccccce49b89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span33_68_71 : Covers36 33 68 71 :=
  span_of (c := 0x16db6db6db6db6adb6da0c5b6db6db6db6db6db6da0ccce9a5cf253cb9e69727777777777776db6db6db777777777cf34f21f26609) (by decide +kernel)

private theorem seed33 : checkOwnerSeed 36 33 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append (span_append span33_0_3 span33_3_5) (span_append span33_5_9 (span_append span33_9_10 span33_10_11))) (span_append (span_append span33_11_12 (span_append span33_12_13 span33_13_15)) (span_append span33_15_17 (span_append span33_17_18 span33_18_20)))) (span_append (span_append (span_append span33_20_22 (span_append span33_22_25 span33_25_26)) (span_append span33_26_27 (span_append span33_27_28 span33_28_29))) (span_append (span_append span33_29_30 (span_append span33_30_31 span33_31_32)) (span_append span33_32_33 (span_append span33_33_34 span33_34_35))))) (span_append (span_append (span_append (span_append span33_35_37 span33_37_38) (span_append span33_38_39 (span_append span33_39_40 span33_40_41))) (span_append (span_append span33_41_42 (span_append span33_42_44 span33_44_46)) (span_append span33_46_47 (span_append span33_47_48 span33_48_49)))) (span_append (span_append (span_append span33_49_51 (span_append span33_51_52 span33_52_54)) (span_append span33_54_55 (span_append span33_55_56 span33_56_57))) (span_append (span_append span33_57_58 (span_append span33_58_59 span33_59_61)) (span_append span33_61_63 (span_append span33_63_68 span33_68_71))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_0_3 : Covers36 34 0 3 :=
  span_of (c := 0x493333373cf3ca9e7929e79e79e4f9e5cf2b230b6db6db6db6db6db6da072449d916db6db6db6db6db6db406667cf3cf37777777776db6db6dbb776eeeeeeef9a7973cd3cf3cb9a79e79726616db6db6db6db6db6db40d27912667cdd3cf3cf36bbbbbbbb6db6db6ddbbb76eeeee9e5cf37cf3cb9e79e695f3c8b6db6db6db6db6db6db41ac8b6db6db6db6db6db6db4189) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_3_6 : Covers36 34 3 6 :=
  span_of (c := 0x69266764f91f3cf2a79e4e79e69e79a793666487cc9b1219f349f3679e5cf34f2e69e69e79734f292b266b27c89330b6db6db6db6db6db6d00667cb9e79e54f3c9cf3cd326eeeeeeeedb6db6db6db6dbbbbbbbbbe69e79526302db6db6db6db6db6db4a02db6db6db6db6db6db681989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_6_8 : Covers36 34 6 8 :=
  span_of (c := 0xc13246666e79e7973cf25d3cf34f24c99ac8c602db6db6db6db6db402c644983333f7763db6db6db6db6db68007eeeecb5b6db6db6db6db4007bbbb2d6db6db6db6db6d000f9e79d33cc9a5cf3cf3cf2e4f9331d930eb6db6db6db6db6db6d1dc9989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_8_10 : Covers36 34 8 10 :=
  span_of (c := 0xcc667499f2e79a7953cf273cf274ffffe05b6db6db6db6d05d83933e3ffe05b6db6db6db6d000198c6000a00000bcc890cd9933333373679e5ffbf77777777776edb6ddddddbbbbbbbbbb29e7939a79927fffc0b6db6db6db6da0bbb5927fff816db6db6db6db682ec293318c016d5b6db6db6db400c05b6db6db6db6db6805989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_10_11 : Covers36 34 10 11 :=
  span_of (c := 0x7066fffffbdb6db6db6db6d50006764dfffeeed65b6db6db6db680007c9cd3ca9e6929a467cfffffce2db6db6db6db400124c66ccaec000280001989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_11_12 : Covers36 34 11 12 :=
  span_of (c := 0xfffe23fdffff6dfeffffff88f1ffffc47fbedfedb6df7ffff11e3e914f1e22fdfdb6db6db6db55ffefc7ffffffeb6db6db6db6da000a7ffff02db6db6db6db40014ffffffb96db6db6db6da00053ffffdf716db6db6db6d000127ffffbb58b6dab6db6da00029ffffeeeec5b6db6db6db4e0014fffff777616db6db6db680003a6931fffff777eeeeeeeeeeedb77777777776bbb0534f34d3ffffdddddad776db6db6dddddddddac0a78fe2bbbbbbbbbbb6db6db6ed7777777762d4ffffffac2db6db56db42eeeeec14d325fffffee16dab6db6db4000e7ffc4016db6db6db6d000297fffee16db6db6db6db7800a7fffb82db6db6db6db6800927c005b6db6db6db400520055b6db6db6db400a4001400000e001400000e000000001337489) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_12_13 : Covers36 34 12 13 :=
  span_of (c := 0x665643ffffffffffffffb7fffffffffffdffffffffb6db6db6db6fffffffe3939fffffffc5b6dbedb6db400073fffffbf616db6db6db680007227fffff77616db6db6db6800073cf3cf3cf3cf3cb9fffffdddddad776db6db6ddddddddddd81cf3cfffffffe0b6db6db6db417600765ffefce0b6db6db6db400039b3ffff816db6db6db6ad000e526f9b720001400004d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_13_15 : Covers36 34 13 15 :=
  span_of (c := 0x18c661e64ecf93e6cb9e69e54fff8fe7e02db6db6d05d96006764cc7ffc7ffc0b6db6db6da0001cfffffff02db6db6db6d000124d6ccddd800000003976448318cc3ccffffffdf05b6db6db6d00007267cd34d3c8cf3ffffff7eeeeeeeeedb6db6eeeeeeeeeeec053cb9333926ffffffe05b6db6db6da0000ec9d219bb27764cd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_15_16 : Covers36 34 15 16 :=
  span_of (c := 0x6e330cceefffff1bbb05b6db6d5000007fffffffddd85b6db6da000007c9f3cf3cf32794933926ffffff00b6db6db6da0000ffffffee16db6db6db6800092767ffc00b6db6db6da0001d9ddddddd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_16_18 : Covers36 34 16 18 :=
  span_of (c := 0x3b8cc3ffffffffffc2db6db6d000003127cd9fffffffffbbbbb16db6da00000393674f34f2333b37fffff805ab6db6db40000c99b3ccd9dd9dd93b121ffffffffffffffffffffffffffff998331ffffffffff16db6db6da000019999f2e79e7953cd2199989ffffffe05b6db6db6da0000ecf2b35aecd989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_18_19 : Covers36 34 18 19 :=
  span_of (c := 0x1f8188fe3fffff11fc7ffff11fc7ffffe23ff260c47ffff1fc5fff6db6db7fffb9c001c9b2676797349f2264ccb26767fffffc00b6db6da000073fffff002db6db6d0000199dddddddddd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_19_21 : Covers36 34 19 21 :=
  span_of (c := 0xc01c6330ecccf9e79e4efffffffffffff816db682ec0002cfe23f8ffffff8396db68160001498cf93e6ef32766b366776766c800dc7c33ffffffffffef8eb6db68038000cfffffffffffbbb1edb6da000000f9e69e79e79ffffffffffff0eb6db682ec000198cce4987ffdf81c5b6db6d00000326663b331d989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_21_24 : Covers36 34 21 24 :=
  span_of (c := 0x1cc006319866674f274999f26a4ec9d9dddddddd9d9dddde99187c39f06633e4ccf973ca4a4e6411fffffffffe055b6da00002cb27ffff8000000700033bff8000000000066eecf33663bcc98930f81d930663339267cb93e4d2790cec9ddd9dddd9bccddddd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_24_25 : Covers36 34 24 25 :=
  span_of (c := 0x7e70318c661e66c99f327fffffffffffffffb85a0bb0000092667ffffffffffffffee16d00000024d919d9319b2b0000000000019bbb18cd9b59d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_25_26 : Covers36 34 25 26 :=
  span_of (c := 0x607ffffffffffbedb6fbfffffffffcdc06660cffffffffffffffffcb6d007000033199d919f231fffe3ffe3c7fff816da000000335f364cec49d9acc0000500000d99b20002800024d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_26_27 : Covers36 34 26 27 :=
  span_of (c := 0x31cc661ffffffec7f1fffff8dfeffffe3f8fffffc0660cc66764661ffffffffffffffffe050002c0006fffffffffffffff02da000000664f325d8c644dd98eecececdd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_27_28 : Covers36 34 27 28 :=
  span_of (c := 0x3093ce06318f8724e4999999ffffffffffffffff02d0000001c998f33666000000000000e40000000000b13364e4acccc000014001ce66c89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_28_29 : Covers36 34 28 29 :=
  span_of (c := 0x73fdd49999f07cf333331c933333199bfffffffffffff00000000049330ecd800000000000cc9f20000000000199bb2319bb1d9ccd89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_29_30 : Covers36 34 29 30 :=
  span_of (c := 0x1b8d9933199986358cc33b36764ccfffffffffffffffff02800b000b07ffffffffffffff00000b2eeeeeeeeeeeeeecfffffffffffdf8000058bbbbbbbbbbbbb3bbbb3ccf0000156da00016bbbb3300002db6db68000bbbbb200016db6db680016bb3bbbb0016db6db6db6d14006327c849d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_30_31 : Covers36 34 30 31 :=
  span_of (c := 0xcccc66333e6077777777777776002b6db47ffffffe70249999f34933333198effff9fbffdc000016177777777777767676333cc9dc9b599a48ec16db6db6db6db6db401d89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_31_32 : Covers36 34 31 32 :=
  span_of (c := 0xe49f366c072db6db6db6db4a38ffcb2bbbb070b6db6db6db6d1fffdffa4eeecb1c0b6db6db6db471ffbfe1980d77777777777601cb6db47e2e71c0737777777777777760716db471ffbfe7003333333202d6001600000000018ec9b9b279949332cf364f3260005b6db6db6da005ddddd99d9180296db6db6db6da0e176463e64989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_32_33 : Covers36 34 32 33 :=
  span_of (c := 0x5b6db6db6db6db6db6da186016db6db6db6db6db68713392764d26eeeeec702db6db6db6d0e3f9f964eeeeeeeed6016db6adb68710fce3303bbbbbbbbbbbbbbb038b6da1ffe7e700e6eeeeeeeeeed7776005b6871fcfc000cccccc00b000b0000000000cccc0ae001c00001c00381cc919d93526619999893e4d24d247664989) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_33_34 : Covers36 34 33 34 :=
  span_of (c := 0xb6db6adb6db6db6db6d0c16db6db6db6db6db6db4a61807b6db6db6db6db6da0e3cc9999aeeeec005b6db6db6da73b8e199dddddddddd802db6db6da0ee39c301dddddddddddddaec00b6d0700e00e6eeeeeeeeeeeeeeeec1c2da0ee39c009399cc99866301c003800003800700663338007000005dddddddddddddddddddd8dffffffffff803ada0717777777777777777724cc33333e5c002db6db6db6d00b5ddddd9f263300b6db6db6db6db6da700c7cbadb6db6db6db6db6db680e489) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_34_36 : Covers36 34 34 36 :=
  span_of (c := 0x0) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_36_37 : Covers36 34 36 37 :=
  span_of (c := 0x1f205b56db6db6db6db6da07498c666bbbbbb58396db6db6db680071c9bbbbbbbb002db6db6db5c00e0c724cecc9b2bbbbbbbbbbbbbbbbbb380b4003ffdf9fffe918c05800583803ffffffffffffffffff998cccccccccc0001ffe16d0e0bbbbbbbbbbbbbbbbb9326c8e499c931bf3ffc2db6db7db6da0e17777749d931c9b2616db6db6db6db6db6db41c9d9) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_37_38 : Covers36 34 37 38 :=
  span_of (c := 0x1f3993cc8d24ecaeeeeec00b6db6db6db4000e6eeeeeec00b6db6db6da00004dddddddd8016db6db6da0000633bbbbbbbbbbbb038b6db540000fcccccd777777777777777776e0168007fffffffffe631f205800580007ffffffffffffffffffe6920e001c00001c003800cccce499c9e466ca4f26666934d9b26e4cec5b6db6db6db6db6db6da1c89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_38_39 : Covers36 34 38 39 :=
  span_of (c := 0x7c8c872db6db6db6db6db6da0a4c63e4d7776b002db6db6db6d0003933199c933b2318cccccc4c933cc80001ffe168385ddddddddddddddddd9998000ffffcb6da381777777777777777c80e7fff7ff96db6f701777777777777764c9839ff7e2fcb6db6da005dddddddddd999f2667ffbffcb6db6db6db6d0e0bbbb3ffffffe5b6db6db6db6d002eec993392333309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_39_40 : Covers36 34 39 40 :=
  span_of (c := 0x2db6db6db6db6db6d000b6db6db6db6adb6804e64e4ee4d9335ddac000b6db6da0000a4ceeeeeec0002db5400000cec0cddddddddddddd8000001cffffffffff5326666666000000001fffddffefffeefff49b26330cc33e430ec9e64cc60909) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_40_41 : Covers36 34 40 41 :=
  span_of (c := 0xc05b6db6db6db6db6d0002db6db6db6db6db4019b3bb23335dac000b6db6db400039266d766eeeeeeeeec0002da0071ffffffe4d933665c8cdc9d9999998c001fffffffdb7ffffffffeeeeeeeefddddf276331fffffc7ffdfdb6db6db7f77ffbfbbbbb31ffe3ffef6db6db6db6fefff77f76749fffdfdb6db6db6dbedbff7fdc63359) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_41_42 : Covers36 34 41 42 :=
  span_of (c := 0x2cb8005280001360001400000b36799be4d67673360000000000038b196000000007fffffffffffff240000005a003fffffe3f88ffff9267c98ccc00000001dfffffffffffffffffe66724330ce480331809) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_42_43 : Covers36 34 42 43 :=
  span_of (c := 0xbb00050000033bbb2b33bbcc9dd9cc9d9c9b0000000b4071fffffffffffffcc66663b3000000050e3ffffffffffffff1e6000000168e3fffffffffffffffcccccc1f199c33009) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_43_44 : Covers36 34 43 44 :=
  span_of (c := 0xcc000000003331acec800000000003900000000000526333b3330000000b401e3fffffffffffffc90e498c000000000d8fffffffffffffff9f2724ccf8387e3fffff11feffffe23fffffff88ff7ffee619c9809) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_44_45 : Covers36 34 44 45 :=
  span_of (c := 0x1ddddd90000000000ecec99dddd893b124000000b683bfffffffffffffe264c93330000000285b888fe3fffffe23f8f92667664987c3330066309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_45_46 : Covers36 34 45 46 :=
  span_of (c := 0x160000a00033376b0000000000ec9dd9b599d98180000016d0e7ffffffffffffff93300000b02d0e71fffffffffffffccf91998000000b69ce3fffffffffffff9d9926730cf807189) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_46_48 : Covers36 34 46 48 :=
  span_of (c := 0x59b19b3bb2bb27600000000007e64c9accec998991a93a46666667669061f39fffff11feffeff6fe3fffffe3cf893bb3bbbbbbb09b3bb37273260000016db471c7ffffffffffe6000000b6d1c71ffffffffffff00000016d1c07fffffc7f11fff264619e7919c93333fc7399c3309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_48_49 : Covers36 34 48 49 :=
  span_of (c := 0x2cd800000000337777777649949bb33060000016db407fffff94cfffffff20000b02db680e22fffffffffe77c9f3c80000016db42d77fffffffffff3e4ecc00000b6db6d1c7fffffffffdd99b999f98009) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_49_51 : Covers36 34 49 51 :=
  span_of (c := 0x5d80000000033776777761200005b6db6d001fffffa6c66666692a5c9f233b200000b6db6da1c7ffffffffecec99f31c3e709bbbbbbb000000000166ec9dddd980000b6db6db4e1c7ffffff899830000016db69c3fffffc7fffff669ccf3cf3c8cce48e48667fc009) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_51_53 : Covers36 34 51 53 :=
  span_of (c := 0xbbbbbbb1d9b2b926333927c8005daeeeeeeeeedb6eeeeeeed63ffffffc7f2e54d26392666666639cfacd90e0000001c9966724ccc00005b6db6d0004fc7f927264983000b5dd82db6db616fffffffffff9a69e79e7919999999cc333009) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_53_54 : Covers36 34 53 54 :=
  span_of (c := 0x2c00028000666ed77600000000071ddf20000b6db6db6da038fffffe9300002db6db6da038fffffff330e7993cf3cf26333000016dab6db41c7ffffff899f26ee733389) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_54_55 : Covers36 34 54 55 :=
  span_of (c := 0x2ecddd99e673364cc00016db6db6db4071fffffc9e4cc39005dddddaeeeeedb6db777777777637f8ffff200bbbbbbbbbbbb6db6dddddddddd8fffffffa79a79e79180000ab6db6da0bb1fffffdd999f26619867f88fe3ffffff6ff7ffff11fc7fe609) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_55_57 : Covers36 34 55 57 :=
  span_of (c := 0x17760c9999980016db6db6db6d0078ffff31c93b21cf34f3cf367949330000b6db6db6db4078fffffec998c866733137600000000187766660005b6db6db6db4071fffe60000b6db6db6da038ffffe266661c89a69e79e79199980005b6db6db6da1c7fffffc661f0cf909) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_57_58 : Covers36 34 57 58 :=
  span_of (c := 0x5800050000266c0000000004c800000000332002db6db6db6da000320016db6db6db6d001e90016db6db6db6ad03b8fe4cd8000b6db6db6db680e3fffc640005b6db56db680e3f88ff48000b6db6df6db41dc7ffffa402c0b6db6db6db41dc447f1f4805d82db6db6db6d001ffffe9292902eeeeeeeeeeedddddbbbbbb5dddddddfffffcd34d34932580005b6db6db6da1eec7ffffa40002db6db6db6da3b8fffff4c90005b6db6db6db6d1c7ffffa40016db6db6db6da0f1fc7fe4cba90ffffe3fff7df7db6d1e3fffc7f93ffffffffffffedfffffffffff89) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_58_59 : Covers36 34 58 59 :=
  span_of (c := 0x166ef9bb0016db6db6db6d00039e40016db6db6db6da0e0fffae4f2b3cf20bb5dddddddddb6db6db7776bbbbb1ffffcf20bbbbbbbbbbbbb6db6db6eeeeeeeeec7ffff3cb4c805ddddddddddb6db6db77777777777fffecb9e790000b6db6db6db68bf763fffc0002db6db6db6da3963ffff90002db6db6db6d0e71ffffc89b2002adb6db6db6db5dc7fffb9e78ffc7fffdf6fbedf7fbffe3ffe3cc189) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_59_61 : Covers36 34 59 61 :=
  span_of (c := 0xbb200001400199936b23e40b02db6db6db6db680ffff264f2e6cd34f3cf21777777776bbbbbbb6dbb7777777776bbffd2e5c9980016db6db6db6db40e3ff333926666609b3ce6732631980016db6db6db6da38ffffe481605b6db6db6db68e3ffff3373cc9a69e7952e5cf3c8c000b6db6db6d5b4e2c7ffcccc0055b6db6db6db6de71fff33a4cc09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_61_64 : Covers36 34 61 64 :=
  span_of (c := 0x3b20b6db6db6db6db6db6d70332692ccd2649b9e44df3cf2bbbbbbbbbbbbbbbbb6db6dddddddddddddddd2a45dddaeeeeedb6db6db6db7776bbbbbbe4ec67c805b6db6db6db6db6da1c4e4999e99bb016db6db6db6db6da00c392667693cf3cf217cd274d3cf230016db6db6db6db6d71763cecec99bf1277666319a4d9acf27cf3cf2b72a4f97324ccccff09) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_64_69 : Covers36 34 64 69 :=
  span_of (c := 0x33293ba79e4d4f3cf3c873c9f34d3cd8cccc49c90e4f27cf34a4f3cf3487326eeeeeeeeeeeeedb6db6dbbbbbbbbbbbe6ed76bbb6db6db6db6db6dbb5dd9f3cf3c80b6db6db6db6db6db6d039266624ec82db6db6db6db6db6db4126c8c67cb9934b9e79e79e7952353cf233392624ec998c6e5cd325cf34f3cf3ca972e7931d2749989b0b6db6db6db6db6db6dbc0930cccf935dddaeeeeeedb6db6db6db6eddddddddd27cdf21cc93e7913c9a49d9333309) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem span34_69_71 : Covers36 34 69 71 :=
  span_of (c := 0x2c5b6db6db6db6db6db6da0c5b6db6db6db6db6db6da0cdca9e795d3cb9e79a79bbbbbbbbbb6db6db6db6eeeeeeeef9e54a9527c82db6db6db6db6db6db6d0e489) (by decide +kernel)

private theorem seed34 : checkOwnerSeed 36 34 = true :=
  finishSeed order36 (span_append (span_append (span_append (span_append (span_append span34_0_3 span34_3_6) (span_append span34_6_8 (span_append span34_8_10 span34_10_11))) (span_append (span_append span34_11_12 (span_append span34_12_13 span34_13_15)) (span_append span34_15_16 (span_append span34_16_18 span34_18_19)))) (span_append (span_append (span_append span34_19_21 (span_append span34_21_24 span34_24_25)) (span_append span34_25_26 (span_append span34_26_27 span34_27_28))) (span_append (span_append span34_28_29 (span_append span34_29_30 span34_30_31)) (span_append span34_31_32 (span_append span34_32_33 span34_33_34))))) (span_append (span_append (span_append (span_append span34_34_36 (span_append span34_36_37 span34_37_38)) (span_append span34_38_39 (span_append span34_39_40 span34_40_41))) (span_append (span_append span34_41_42 (span_append span34_42_43 span34_43_44)) (span_append span34_44_45 (span_append span34_45_46 span34_46_48)))) (span_append (span_append (span_append span34_48_49 (span_append span34_49_51 span34_51_53)) (span_append span34_53_54 (span_append span34_54_55 span34_55_57))) (span_append (span_append span34_57_58 (span_append span34_58_59 span34_59_61)) (span_append span34_61_64 (span_append span34_64_69 span34_69_71))))))

end A325480Modular.AnchorCertificate

open A325480Modular.AnchorCertificate

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H2 := by
  intro i hi lo
  interval_cases i
  exacts [seed25, seed26, seed27, seed28, seed29, seed30, seed31, seed32, seed33, seed34]
