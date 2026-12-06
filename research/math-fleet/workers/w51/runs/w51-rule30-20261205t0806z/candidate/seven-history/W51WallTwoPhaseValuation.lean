import W51InitialValuation

/-! Exact first two-phase comparison for the zero-wall integer orbit.
The nonstationary boundary 1,0,1,0,... is realized by an infinite
two-phase western half whose cells at positive indices are stationary
alternating. The first disagreement of a positive finite row n with
this boundary is the 2-adic valuation of 3n-1. Together with the known
stationary comparison this gives an exact arithmetic test of the first
possible even-time failure. -/
namespace W51.WallTwoPhaseValuation

open W51.ForcedHalf W51.ForcedPacked W51.InitialValuation W51.ForcedPrefixes

def reference (t : Nat) : Nat → Bool
  | 0 => !alternating t
  | j+1 => !alternating j

theorem physical : Evolves (fun _ => false) reference := by
  constructor
  · intro t
    change !(!alternating t)=xor true (!alternating t || false)
    cases alternating t <;> rfl
  · intro t j
    cases j with
    | zero =>
      change true=xor false (true || !alternating t)
      rfl
    | succ j =>
      change !(!alternating j)=xor (!(!(!alternating j))) (!(!alternating j) || !alternating j)
      cases alternating j <;> rfl

private theorem next_ref (j : Nat) : reference 0 (j+1)=stripe true j := by
  change !alternating j=xor true (alternating j)
  cases alternating j <;> rfl

theorem initial_prefix (n d : Nat) (positive : 0<n) :
    (∀ j, j<d → n.testBit j=reference 0 j) ↔ 2^d ∣ 3*n-1 := by
  cases d with
  | zero => exact ⟨fun _ => Nat.one_dvd _,fun _ _ bad => by omega⟩
  | succ d =>
    have bits : (∀ j, j<d+1 → n.testBit j=reference 0 j) ↔
        n.testBit 0=true ∧ (∀ j, j<d → (n/2).testBit j=stripe true j) := by
      constructor
      · intro prefix
        refine ⟨prefix 0 (by omega),?_⟩
        intro j hi
        have old := prefix (j+1) (by omega)
        rwa [Nat.testBit_succ,next_ref] at old
      · rintro ⟨low,rest⟩ j hi
        cases j with
        | zero => exact low
        | succ j =>
          rw [Nat.testBit_succ,next_ref]
          exact rest j (by omega)
    rw [bits,prefix_divides]
    change n.testBit 0=true ∧ 2^d ∣ 3*(n/2)+1 ↔ 2^(d+1) ∣ 3*n-1
    have split := Nat.mod_add_div n 2
    have rem := Nat.mod_lt n (by decide : 0<2)
    by_cases odd : n%2=1
    · have bit := Nat.mod_two_eq_one_iff_testBit_zero.mp odd
      rw [bit,Nat.pow_succ',show 3*n-1=2*(3*(n/2)+1) by omega,
        Nat.mul_dvd_mul_iff_left (by decide : 0<2)]
      exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩
    · have even : n%2=0 := by omega
      have bit := Nat.mod_two_eq_zero_iff_testBit_zero.mp even
      constructor
      · rintro ⟨on,_⟩
        exact Bool.noConfusion (bit.symm.trans on)
      · intro div
        have two : (2:Nat) ∣ 2^(d+1) := ⟨2^d,by rw [Nat.pow_succ']⟩
        have bad := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans two div)
        omega

theorem alternating_iff (n d : Nat) (positive : 0<n) :
    (∀ t, t<d → cells (fun _ => false) n t 0= !alternating t) ↔ 2^d ∣ 3*n-1 := by
  let X := cells (fun _ => false) n
  have ex := W51.ForcedPacked.physical (fun _ => false) n
  rw [←initial_prefix n d positive]
  constructor
  · intro trace j hj
    classical
    apply Classical.byContradiction
    intro different
    obtain ⟨r,small,first⟩ := first_of_mismatch (X 0) (reference 0) j different
    have ne := (first_observation ex physical r 0 first).2
    apply ne
    simpa only [Nat.zero_add] using trace r (by omega)
  · intro initial t ht
    exact prefix_local ex physical d initial t 0 (by omega)

def expected (n t : Nat) := if n.testBit 1 then !alternating t else true
def marker (n : Nat) := if n.testBit 1 then 3*n-1 else 3*n+1

theorem trace_iff (n d : Nat) (positive : 0<n) :
    (∀ t, t<d → cells (fun _ => false) n t 0=expected n t) ↔ 2^d ∣ marker n := by
  cases h : n.testBit 1 with
  | false =>
    simpa only [expected,marker,h,↓reduceIte,offset] using monochrome_iff true n d
  | true =>
    simpa only [expected,marker,h,↓reduceIte] using alternating_iff n d positive

theorem first_change (n d : Nat) (positive : 0<n) (enters : 2^d ∣ marker n)
    (maximal : ¬2^(d+1) ∣ marker n) :
    (∀ t, t<d → cells (fun _ => false) n t 0=expected n t) ∧
      cells (fun _ => false) n d 0≠expected n d := by
  have agrees := (trace_iff n d positive).mpr enters
  refine ⟨agrees,?_⟩
  intro atEnd
  apply maximal
  apply (trace_iff n (d+1) positive).mp
  intro t ht
  by_cases early : t<d
  · exact agrees t early
  · rwa [show t=d by omega]

private theorem at_even (n t : Nat) (even : t%2=0) : expected n t=true := by
  have off (k : Nat) : alternating (2*k)=false := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ]
      change !(!alternating (2*k))=false
      simp only [ih,Bool.not_false,Bool.not_true]
  have split := Nat.mod_add_div t 2
  have eq : t=2*(t/2) := by omega
  unfold expected
  rw [show alternating t=false by rw [eq]; exact off _]
  cases n.testBit 1 <;> rfl

theorem first_even_test (n d : Nat) (positive : 0<n) (enters : 2^d ∣ marker n)
    (maximal : ¬2^(d+1) ∣ marker n) :
    (∃ t, t≤d ∧ t%2=0 ∧ cells (fun _ => false) n t 0=false) ↔ d%2=0 := by
  obtain ⟨early,stop⟩ := first_change n d positive enters maximal
  constructor
  · rintro ⟨t,le,even,white⟩
    by_cases lt : t<d
    · have one := (early t lt).trans (at_even n t even)
      exact Bool.noConfusion (white.symm.trans one)
    · simpa only [show d=t by omega] using even
  · intro even
    refine ⟨d,Nat.le_refl _,even,?_⟩
    rw [at_even n d even] at stop
    cases h : cells (fun _ => false) n d 0 with
    | false => rfl
    | true => exact False.elim (stop h)

#print axioms physical
#print axioms initial_prefix
#print axioms alternating_iff
#print axioms trace_iff
#print axioms first_change
#print axioms first_even_test
end W51.WallTwoPhaseValuation
