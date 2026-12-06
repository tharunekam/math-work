import W51WhiteWallInteger
import W51ForcedPrefixes

/-! The initial monochromatic boundary run has an exact 2-adic
length. Under a white wall the first even iterate of F occurs at
v₂(3n+1). Under a black wall the first black boundary reading occurs
at v₂(3n+2), giving the direct arithmetic form of the constant R2.H1
subcase. Divisibility characterizes the valuation without a convention
for v₂(0); both arguments here are positive. -/
namespace W51.InitialValuation
open W51.ForcedHalf

def stripe (b : Bool) (j : Nat) := xor b (alternating j)

private theorem stripe_low (b : Bool) : stripe b 0=b := by cases b <;> rfl

private theorem stripe_next (b : Bool) (j : Nat) : stripe b (j+1)=stripe (!b) j := by
  unfold stripe
  rw [alternating]
  cases b <;> cases alternating j <;> rfl

private theorem stationary (b : Bool) : Evolves (fun _ => !b) (fun _ => stripe b) := by
  constructor
  · intro _
    cases b <;> rfl
  · intro _ j
    change stripe b (j+1)=xor (stripe b ((j+1)+1)) (stripe b (j+1) || stripe b j)
    rw [stripe_next b (j+1),stripe_next (!b) j,stripe_next b j]
    unfold stripe
    cases b <;> cases alternating j <;> rfl

def offset (b : Bool) : Nat := if b then 1 else 2

private theorem one_digit (b : Bool) (n d : Nat) :
    2^(d+1) ∣ 3*n+offset b ↔ n.testBit 0=b ∧ 2^d ∣ 3*(n/2)+offset (!b) := by
  have split := Nat.mod_add_div n 2
  have rem := Nat.mod_lt n (by decide : 0<2)
  have factor : (2:Nat) ∣ 2^(d+1) := ⟨2^d,by rw [Nat.pow_succ']⟩
  by_cases even : n%2=0
  · have bit : n.testBit 0=false := Nat.mod_two_eq_zero_iff_testBit_zero.mp even
    cases b with
    | false =>
      change 2^(d+1) ∣ 3*n+2 ↔ n.testBit 0=false ∧ 2^d ∣ 3*(n/2)+1
      rw [bit,Nat.pow_succ',show 3*n+2=2*(3*(n/2)+1) by omega,
        Nat.mul_dvd_mul_iff_left (by decide : 0<2)]
      exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    | true =>
      constructor
      · intro h
        have bad := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans factor h)
        change (3*n+1)%2=0 at bad
        omega
      · intro h
        rw [bit] at h
        exact Bool.noConfusion h.1
  · have odd : n%2=1 := by omega
    have bit : n.testBit 0=true := Nat.mod_two_eq_one_iff_testBit_zero.mp odd
    cases b with
    | false =>
      constructor
      · intro h
        have bad := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans factor h)
        change (3*n+2)%2=0 at bad
        omega
      · intro h
        rw [bit] at h
        exact Bool.noConfusion h.1
    | true =>
      change 2^(d+1) ∣ 3*n+1 ↔ n.testBit 0=true ∧ 2^d ∣ 3*(n/2)+2
      rw [bit,Nat.pow_succ',show 3*n+1=2*(3*(n/2)+2) by omega,
        Nat.mul_dvd_mul_iff_left (by decide : 0<2)]
      exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩

theorem prefix_divides (b : Bool) (n d : Nat) :
    (∀ j, j<d → n.testBit j=stripe b j) ↔ 2^d ∣ 3*n+offset b := by
  induction d generalizing b n with
  | zero => exact ⟨fun _ => Nat.one_dvd _,fun _ _ h => by omega⟩
  | succ d ih =>
    rw [one_digit,←ih (!b) (n/2)]
    constructor
    · intro all
      refine ⟨(all 0 (by omega)).trans (stripe_low _),?_⟩
      intro j hj
      have e := all (j+1) (by omega)
      rwa [Nat.testBit_succ,stripe_next] at e
    · rintro ⟨low,rest⟩ j size
      cases j with
      | zero => exact low.trans (stripe_low _).symm
      | succ j =>
        rw [Nat.testBit_succ,stripe_next]
        exact rest j (by omega)

/-- The exact prefix length is specified by the ascending powers of two
that divide 3n+1 or 3n+2, depending on the stationary comparison ray. -/
theorem monochrome_iff (b : Bool) (n d : Nat) :
    (∀ t, t<d → W51.ForcedPacked.cells (fun _ => !b) n t 0=b) ↔ 2^d ∣ 3*n+offset b := by
  let X := W51.ForcedPacked.cells (fun _ => !b) n
  let Y (_ : Nat) := stripe b
  have ex := W51.ForcedPacked.physical (fun _ => !b) n
  have ey := stationary b
  rw [←prefix_divides]
  constructor
  · intro before j hj
    classical
    apply Classical.byContradiction
    intro ne
    obtain ⟨k,le,first⟩ := first_of_mismatch (X 0) (Y 0) j ne
    have diff := (first_observation ex ey k 0 first).2
    apply diff
    change X (0+k) 0=stripe b 0
    rw [Nat.zero_add,stripe_low]
    exact before k (by omega)
  · intro initial t ht
    have inside : 0+t<d := by omega
    have observed := W51.ForcedPrefixes.prefix_local ex ey d initial t 0 inside
    exact observed.trans (stripe_low b)

theorem first_change (b : Bool) (n d : Nat) (divides : 2^d ∣ 3*n+offset b)
    (last : ¬2^(d+1) ∣ 3*n+offset b) :
    (∀ t, t<d → W51.ForcedPacked.cells (fun _ => !b) n t 0=b) ∧
      W51.ForcedPacked.cells (fun _ => !b) n d 0≠b := by
  have initialSegment := (monochrome_iff b n d).mpr divides
  refine ⟨initialSegment,?_⟩
  intro same
  apply last
  apply (monochrome_iff b n (d+1)).mp
  intro t ht
  by_cases small : t<d
  · exact initialSegment t small
  · have eq : t=d := by omega
    rw [eq]
    exact same

#print axioms prefix_divides
#print axioms monochrome_iff
#print axioms first_change
end W51.InitialValuation
