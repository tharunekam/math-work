import SevenGridRound
import SevenGridChords
import SevenProgressionTwoPhase

open scoped goldenRatio
namespace A154258.SevenGrid
open A154258.SevenProgression

def code : Option ℤ → ℕ
  | none => 0
  | some z => (z+39).toNat

private theorem code_info (a : Option ℤ) (bounds : ∀ z, a=some z → -38≤z ∧ z≤260) :
    code a<300 ∧ value (code a)=relativePower a := by
  cases a with
  | none => exact ⟨by decide,value_zero⟩
  | some z =>
    have ⟨lo,hi⟩ := bounds z rfl
    have coe : ((z+39).toNat:ℤ)=z+39 := Int.toNat_of_nonneg (by omega)
    change (z+39).toNat<300 ∧ value (z+39).toNat=φ^z
    refine ⟨by omega,?_⟩
    rw [value_signed (by omega) (by omega),coe,show z+39-39=z by omega]

/-- No actual Fibonacci progression can evade a correct two-parity finite certificate. -/
theorem large_seven_from_two_phases (s t : Fin 7 → ℕ) (n : ℕ) (x d : ℝ)
    (large : 35≤n) (lo : φ^n≤d) (hi : d<φ^(n+1))
    (ap : ∀ i : Fin 7, (Nat.fib (s i):ℝ)+(Nat.fib (t i):ℝ)^2=x+(i.val:ℝ)*d)
    (phases : ∀ ph : Fin 2, ∀ y z u v w : ℕ,
      GridPoint ph.val y → GridPoint ph.val z → GridPoint ph.val u → GridPoint ph.val v →
      GridPoint ph.val w → y+299992≤z → z≤y+486008 → Within y z 1 u → Within y z 2 v →
      Within y z 3 w → False) : False := by
  obtain ⟨step,_,_,base,A,B,_,aBounds,bBounds,nearRows⟩ :=
    seven_two_phase_dictionary s t n x d large lo hi ap
  have aInfo (i : Fin 7) := code_info (A i) (fun z h => ⟨(aBounds i z h).1,(aBounds i z h).2.1⟩)
  have bInfo (i : Fin 7) := code_info (B i) (fun z h => ⟨(bBounds i z h).1,(bBounds i z h).2.1⟩)
  let row := fun i : Fin 7 => grid (code (A i)) (code (B i))
  have point (i : Fin 7) : GridPoint (n%2) (row i) := by
    refine ⟨⟨_,(aInfo i).1⟩,⟨_,(bInfo i).1⟩,?_,rfl⟩
    change allowed (n%2) (code (A i)) (code (B i))=true
    cases h : B i with
    | none => rfl
    | some z =>
      obtain ⟨lb,_,_,m,eq⟩ := bBounds i z h
      have cast : ((z+39).toNat:ℤ)=z+39 := Int.toNat_of_nonneg (by omega)
      have parity : ((z+39).toNat+n%2+3)%2=0 := by omega
      simp [allowed,code,parity]
  let delta := 5*d/φ^n
  have rounded (i : Fin 7) : |10000*base+(i.val:ℝ)*(10000*delta)-(row i:ℝ)|<3 := by
    have g := grid_error ⟨code (A i),(aInfo i).1⟩ ⟨code (B i),(bInfo i).1⟩
    change |10000*(Real.sqrt 5*value (code (A i))+value (code (B i)))-(row i:ℝ)|<2 at g
    rw [(aInfo i).2,(bInfo i).2] at g
    have h := nearRows i
    change |base+(i.val:ℝ)*delta-(Real.sqrt 5*relativePower (A i)+relativePower (B i))|<1/1000000 at h
    obtain ⟨gl,gu⟩ := abs_lt.mp g
    obtain ⟨hl,hu⟩ := abs_lt.mp h
    apply abs_lt.mpr
    constructor <;> nlinarith only [gl,gu,hl,hu]
  have st : 5≤delta ∧ delta<81/10 := step
  obtain ⟨low,high,one,two,three⟩ := necessary_chord row (10000*base) (10000*delta)
    (by linarith only [st.1]) (by linarith only [st.2]) rounded
  exact phases ⟨n%2,by omega⟩ _ _ _ _ _ (point 0) (point 6) (point 1) (point 2) (point 3)
    low high one two three

#print axioms large_seven_from_two_phases
end A154258.SevenGrid
