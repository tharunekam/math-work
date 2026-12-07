import W51TripleEscape
import W51ForcedPrefixes

/-! Each successive residue of the autonomous three-tick map consumes
exactly three low bits of the initial integer. All words over the eight
residues have a unique representative in the corresponding finite range. -/
namespace W51.TripleItinerary
open W51.TripleEscape (good sample freeThree Hit first_witness)
open W51.ForcedPacked (rows cells physical)
open W51.ForcedPrefixes (plane plane_evolves prefix_local)
open W51.SevenHistory (pack packed_value packed_bound)

private def white (_ : Nat) := false

private theorem observation_iff (n q h : Nat) :
    (∀ t,t<h → cells white n t 0=cells white q t 0) ↔ n%2^h=q%2^h := by
  classical
  constructor
  · intro observed
    have initial (j : Nat) (bound : j<h) : n.testBit j=q.testBit j := by
      by_contra different
      obtain ⟨i,le,first⟩ := W51.ForcedHalf.first_of_mismatch n.testBit q.testBit j different
      have e := (W51.ForcedHalf.first_observation (physical white n) (physical white q)
        i 0 first).2
      exact e (by simpa only [Nat.zero_add] using observed i (by omega))
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases before : j<h
    · simp only [Nat.testBit_mod_two_pow,decide_eq_true before,Bool.true_and,initial j before]
    · simp only [Nat.testBit_mod_two_pow,decide_eq_false before,Bool.false_and]
  · intro same t before
    apply prefix_local (physical white n) (physical white q) h _ t 0 (by omega)
    intro j low
    have bit := congrArg (fun v : Nat => v.testBit j) same
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true low,Bool.true_and] using bit

private theorem add_time (n t u : Nat) : rows white n (t+u)=rows white (rows white n t) u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    change W51.ForcedPacked.tick false (rows white n (t+u)) =
      W51.ForcedPacked.tick false (rows white (rows white n t) u)
    rw [ih]

private theorem three_time (n j : Nat) : rows white n (3*j)=sample n j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 3*(j+1)=3*j+3 by omega,add_time,ih] <;> rfl

private theorem sampled (n j u : Nat) :
    cells white n (3*j+u) 0=cells white (sample n j) u 0 := by
  unfold cells
  rw [add_time,three_time]

/-- Agreement of the first k sampled base-eight residues is equivalent
to agreement of the first 3k binary digits of the original integer. -/
theorem same_digits (n q k : Nat) :
    (∀ j,j<k → sample n j%8=sample q j%8) ↔ n%2^(3*k)=q%2^(3*k) := by
  rw [← observation_iff]
  constructor
  · intro digits t early
    let j := t/3
    let u := t%3
    have eq : t=3*j+u := by dsimp [j,u]; omega
    have localTrace := (observation_iff (sample n j) (sample q j) 3).mpr (digits j (by dsimp [j]; omega))
    rw [eq,sampled,sampled]
    exact localTrace u (by dsimp [u]; omega)
  · intro obs j early
    apply (observation_iff (sample n j) (sample q j) 3).mp
    intro u short
    rw [← sampled,← sampled]
    exact obs _ (by omega)

private def timeline {k : Nat} (digits : Fin k → Fin 8) (t : Nat) : Bool :=
  if h : t/3<k then cells white (digits ⟨t/3,h⟩).val (t%3) 0 else false

/-- A concrete finite representative of a prescribed base-eight itinerary. -/
def seedFor {k : Nat} (digits : Fin k → Fin 8) : Nat :=
  pack (plane white (timeline digits) 0) (3*k) 0

theorem seed_bound {k : Nat} (digits : Fin k → Fin 8) : seedFor digits<2^(3*k) :=
  packed_bound _ _ _

theorem seed_digit {k : Nat} (digits : Fin k → Fin 8) (j : Fin k) :
    sample (seedFor digits) j.val%8=(digits j).val := by
  let b := timeline digits
  let X := plane white b
  have initial (i : Nat) (bound : i<3*k) : cells white (seedFor digits) 0 i=X 0 i := by
    change (pack (X 0) (3*k) 0).testBit i=X 0 i
    simpa only [Nat.zero_add] using packed_value (X 0) (3*k) 0 i bound
  have head (t : Nat) (bound : t<3*k) : cells white (seedFor digits) t 0=b t :=
    prefix_local (physical white (seedFor digits)) (plane_evolves white b) (3*k)
      initial t 0 (by omega)
  have result := (observation_iff (sample (seedFor digits) j.val) (digits j).val 3).mp
  have e : sample (seedFor digits) j.val%8=(digits j).val%8 := by
    apply result
    intro u short
    rw [←sampled]
    have divide : (3*j.val+u)/3=j.val := by omega
    have reduce : (3*j.val+u)%3=u := by omega
    have earlier : (3*j.val+u)/3<k := by rw [divide]; exact j.isLt
    have eq := head (3*j.val+u) (by have le := j.isLt; omega)
    simpa only [b,timeline,dif_pos earlier,divide,reduce] using eq
  simpa only [Nat.mod_eq_of_lt (digits j).isLt] using e

/-- No second finite integer below the same cutoff has those residues. -/
theorem unique_seed {k n : Nat} (digits : Fin k → Fin 8) (small : n<2^(3*k))
    (matchDigits : ∀ j : Fin k,sample n j.val%8=(digits j).val) : n=seedFor digits := by
  have same := (same_digits n (seedFor digits) k).mp (fun j hj =>
    (matchDigits ⟨j,hj⟩).trans (seed_digit digits ⟨j,hj⟩).symm)
  simpa only [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (seed_bound digits)] using same

/-- The possibilities at every finite depth are independent. In particular a
finite residue search alone cannot prove that a finite seed escapes at all
depths: at each fixed depth all words, including the two surviving digits,
occur in a genuinely finite starting row. -/
theorem realizes {k : Nat} (digits : Fin k → Fin 8) :
    ∃ n : Nat,(n<2^(3*k) ∧ ∀ j : Fin k,sample n j.val%8=(digits j).val) ∧
      ∀ a : Nat,(a<2^(3*k) ∧ ∀ j : Fin k,sample a j.val%8=(digits j).val) → a=n := by
  refine ⟨seedFor digits,⟨seed_bound digits,seed_digit digits⟩,?_⟩
  intro n h
  exact unique_seed digits h.1 h.2

/-- For every block index, both arithmetic first-exit offsets actually occur.
The witness is a finite row bounded explicitly in terms of that index. -/
theorem both_offsets (k : Nat) (late : Bool) :
    ∃ n,n<2^(3*(k+1)) ∧
      Hit (4*n) (3*k+(if late then 4 else 3)) ∧
      ∀ t,t<3*k+(if late then 4 else 3) → ¬Hit (4*n) t := by
  let digits (j : Fin (k+1)) : Fin 8 :=
    if j.val<k then 1 else if late then 0 else 2
  let n := seedFor digits
  have before (i : Nat) (small : i<k) : good (sample n i)=true := by
    have eq := seed_digit digits ⟨i,by omega⟩
    have one : sample n i%8=1 := by simpa only [digits,if_pos small] using eq
    exact decide_eq_true (Or.inl one)
  have boundary := seed_digit digits ⟨k,by omega⟩
  have exitDigit : sample n k%8=(if late then 0 else 2) := by
    simpa only [digits,if_neg (Nat.lt_irrefl k)] using boundary
  have fail : good (sample n k)=false := by cases late <;> simp_all [good]
  have delay : W51.TripleEscape.delay (sample n k)=(if late then 4 else 3) := by
    cases late <;> simp_all [W51.TripleEscape.delay]
  have witness := first_witness n k before fail
  change Hit (4*n) (3*k+W51.TripleEscape.delay (sample n k)) ∧
    ∀ t,t<3*k+W51.TripleEscape.delay (sample n k) → ¬Hit (4*n) t at witness
  rw [delay] at witness
  exact ⟨n,seed_bound digits,witness⟩

/-- At a surviving block, the head triple is [b,b,!b], with b the
indicator of residue one. This supplies the scalar specification for the
transposed finite computation. -/
theorem good_head (n j u : Nat) (valid : good (sample n j)=true) (small : u<3) :
    cells (fun _ => false) n (3*j+u) 0 =
      (if u=2 then !(decide (sample n j%8=1)) else decide (sample n j%8=1)) := by
  have split : sample n j%8=1 ∨ sample n j%8=4 := of_decide_eq_true valid
  have places : u=0 ∨ u=1 ∨ u=2 := by omega
  change cells white n (3*j+u) 0=_
  rw [sampled]
  rcases split with h|h
  · have same := (observation_iff (sample n j) 1 3).mpr (by exact h)
    rw [same u small,h]
    rcases places with rfl|rfl|rfl <;> decide
  · have same := (observation_iff (sample n j) 4 3).mpr (by exact h)
    rw [same u small,h]
    rcases places with rfl|rfl|rfl <;> decide

#print axioms good_head
#print axioms same_digits
#print axioms seed_bound
#print axioms seed_digit
#print axioms unique_seed
#print axioms realizes
#print axioms both_offsets
end W51.TripleItinerary
