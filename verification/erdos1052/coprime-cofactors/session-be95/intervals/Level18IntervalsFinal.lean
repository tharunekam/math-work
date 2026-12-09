module
prelude
public import Init.ByCases
public import IntervalRows00
public import IntervalRows01
public import IntervalRows02
public import IntervalRows03
public import IntervalRows04
public import IntervalRows05
public import IntervalRows06
public import IntervalRows07
public import IntervalRows08
public import IntervalRows09
public import IntervalRows10
public import IntervalRows11
public import IntervalRows12
public import IntervalRows13
public import IntervalRows14
public import IntervalRows15
public import IntervalRows16
public import IntervalRows17
public import IntervalRows18
public import IntervalRows19
public import IntervalRows20
public import IntervalRows21
public import IntervalRows22
public import IntervalRows23
public import IntervalRows24
public import IntervalRows25
public import IntervalRows26
public import IntervalRows27
public import IntervalRows28
public import IntervalRows29

@[expose] public section
namespace Level18Intervals
private theorem verified (i : Nat) (hi : i < 359) : test i = true := by
  by_cases h0 : i < 12
  · exact valid0 i (by omega) h0
  by_cases h12 : i < 24
  · exact valid12 i (by omega) h12
  by_cases h24 : i < 36
  · exact valid24 i (by omega) h24
  by_cases h36 : i < 48
  · exact valid36 i (by omega) h36
  by_cases h48 : i < 60
  · exact valid48 i (by omega) h48
  by_cases h60 : i < 72
  · exact valid60 i (by omega) h60
  by_cases h72 : i < 84
  · exact valid72 i (by omega) h72
  by_cases h84 : i < 96
  · exact valid84 i (by omega) h84
  by_cases h96 : i < 108
  · exact valid96 i (by omega) h96
  by_cases h108 : i < 120
  · exact valid108 i (by omega) h108
  by_cases h120 : i < 132
  · exact valid120 i (by omega) h120
  by_cases h132 : i < 144
  · exact valid132 i (by omega) h132
  by_cases h144 : i < 156
  · exact valid144 i (by omega) h144
  by_cases h156 : i < 168
  · exact valid156 i (by omega) h156
  by_cases h168 : i < 180
  · exact valid168 i (by omega) h168
  by_cases h180 : i < 192
  · exact valid180 i (by omega) h180
  by_cases h192 : i < 204
  · exact valid192 i (by omega) h192
  by_cases h204 : i < 216
  · exact valid204 i (by omega) h204
  by_cases h216 : i < 228
  · exact valid216 i (by omega) h216
  by_cases h228 : i < 240
  · exact valid228 i (by omega) h228
  by_cases h240 : i < 252
  · exact valid240 i (by omega) h240
  by_cases h252 : i < 264
  · exact valid252 i (by omega) h252
  by_cases h264 : i < 276
  · exact valid264 i (by omega) h264
  by_cases h276 : i < 288
  · exact valid276 i (by omega) h276
  by_cases h288 : i < 300
  · exact valid288 i (by omega) h288
  by_cases h300 : i < 312
  · exact valid300 i (by omega) h300
  by_cases h312 : i < 324
  · exact valid312 i (by omega) h312
  by_cases h324 : i < 336
  · exact valid324 i (by omega) h324
  by_cases h336 : i < 348
  · exact valid336 i (by omega) h336
  by_cases h348 : i < 359
  · exact valid348 i (by omega) h348
  omega

/-- Every position in every translated block meets one of the 263 excluded residues. -/
theorem interval_hits (j i : Nat) (hi : i < 359) :
    ∃ d ∈ forbidden,
      (262144*(start+2*i+period*j)) % (2*(262144*d)) = 262144*d := by
  obtain ⟨mem,residue,multiple⟩ := of_decide_eq_true
    (verified i hi)
  refine ⟨witness i,mem,?_⟩
  obtain ⟨a,ha⟩ := multiple
  rw [Nat.mul_add,← Nat.mul_assoc,ha,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  exact residue

/-- Every exponent satisfying the catalogue exclusions omits all 359 positions in each
of these periodically recurring blocks of odd cofactors. -/
theorem excluded (e : Nat)
    (catalogue : ∀ d ∈ forbidden, e % (2*(262144*d)) ≠ 262144*d)
    (j i : Nat) (hi : i < 359) : e ≠ 262144*(start+2*i+period*j) := by
  obtain ⟨d,mem,hit⟩ := interval_hits j i hi
  intro he
  apply catalogue d mem
  rw [he]
  exact hit

theorem unbounded (B : Nat) : B < start+period*(B+1) := by
  have pos : 0<period := by decide
  have h := Nat.mul_le_mul_right (B+1) pos
  simp only [Nat.one_mul] at h
  omega

theorem every_cofactor_odd (i j : Nat) : (start+2*i+period*j)%2=1 := by
  have hs : start%2=1 := by decide
  have hp : 2∣period := by decide
  obtain ⟨a,ha⟩ := hp
  rw [ha,Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,hs]
end Level18Intervals
