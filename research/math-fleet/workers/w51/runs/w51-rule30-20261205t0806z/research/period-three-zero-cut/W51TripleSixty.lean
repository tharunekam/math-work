import W51TripleBlock00
import W51TripleBlock01
import W51TripleBlock02
import W51TripleBlock03
import W51TripleBlock04
import W51TripleBlock05
import W51TripleBlock06
import W51TripleBlock07
import W51TripleBlock08
import W51TripleBlock09
import W51TripleBlock10
import W51TripleBlock11
import W51TripleBlock12
import W51TripleBlock13
import W51TripleBlock14
import W51TripleBlock15
import W51TripleBlock16
import W51TripleBlock17
import W51TripleBlock18
import W51TripleBlock19
import W51TripleBlock20
import W51TripleBlock21
import W51TripleBlock22
import W51TripleBlock23
import W51TripleBlock24
import W51TripleBlock25
import W51TripleBlock26
import W51TripleBlock27
import W51TripleBlock28
import W51TripleBlock29
import W51TripleBlock30
import W51TripleBlock31
import W51TripleBlock32
import W51TripleBlock33
import W51TripleBlock34
import W51TripleBlock35
import W51TripleBlock36
import W51TripleBlock37
import W51TripleBlock38
import W51TripleBlock39
import W51TripleBlock40
import W51TripleBlock41
import W51TripleBlock42
import W51TripleBlock43
import W51TripleBlock44
import W51TripleBlock45
import W51TripleBlock46
import W51TripleBlock47
import W51TripleBlock48
import W51TripleBlock49
import W51TripleBlock50
import W51TripleBlock51
import W51TripleBlock52
import W51TripleBlock53
import W51TripleBlock54
import W51TripleBlock55
import W51TripleBlock56
import W51TripleBlock57
import W51TripleBlock58
import W51TripleBlock59
import W51TripleBlock60
import W51TripleBlock61
import W51TripleBlock62
import W51TripleBlock63
import W51TripleSixtyWitness

namespace W51.TripleCertificates
open W51.TriplePlanes W51.TripleEscape

theorem sixty : blocksOK 10 20 28 0 1024=true :=
  (blocks_join 10 20 28 0 512 512 (blocks_join 10 20 28 0 256 256 (blocks_join 10 20 28 0 128 128 (blocks_join 10 20 28 0 64 64 (blocks_join 10 20 28 0 32 32 (blocks_join 10 20 28 0 16 16 block00 block01) (blocks_join 10 20 28 32 16 16 block02 block03)) (blocks_join 10 20 28 64 32 32 (blocks_join 10 20 28 64 16 16 block04 block05) (blocks_join 10 20 28 96 16 16 block06 block07))) (blocks_join 10 20 28 128 64 64 (blocks_join 10 20 28 128 32 32 (blocks_join 10 20 28 128 16 16 block08 block09) (blocks_join 10 20 28 160 16 16 block10 block11)) (blocks_join 10 20 28 192 32 32 (blocks_join 10 20 28 192 16 16 block12 block13) (blocks_join 10 20 28 224 16 16 block14 block15)))) (blocks_join 10 20 28 256 128 128 (blocks_join 10 20 28 256 64 64 (blocks_join 10 20 28 256 32 32 (blocks_join 10 20 28 256 16 16 block16 block17) (blocks_join 10 20 28 288 16 16 block18 block19)) (blocks_join 10 20 28 320 32 32 (blocks_join 10 20 28 320 16 16 block20 block21) (blocks_join 10 20 28 352 16 16 block22 block23))) (blocks_join 10 20 28 384 64 64 (blocks_join 10 20 28 384 32 32 (blocks_join 10 20 28 384 16 16 block24 block25) (blocks_join 10 20 28 416 16 16 block26 block27)) (blocks_join 10 20 28 448 32 32 (blocks_join 10 20 28 448 16 16 block28 block29) (blocks_join 10 20 28 480 16 16 block30 block31))))) (blocks_join 10 20 28 512 256 256 (blocks_join 10 20 28 512 128 128 (blocks_join 10 20 28 512 64 64 (blocks_join 10 20 28 512 32 32 (blocks_join 10 20 28 512 16 16 block32 block33) (blocks_join 10 20 28 544 16 16 block34 block35)) (blocks_join 10 20 28 576 32 32 (blocks_join 10 20 28 576 16 16 block36 block37) (blocks_join 10 20 28 608 16 16 block38 block39))) (blocks_join 10 20 28 640 64 64 (blocks_join 10 20 28 640 32 32 (blocks_join 10 20 28 640 16 16 block40 block41) (blocks_join 10 20 28 672 16 16 block42 block43)) (blocks_join 10 20 28 704 32 32 (blocks_join 10 20 28 704 16 16 block44 block45) (blocks_join 10 20 28 736 16 16 block46 block47)))) (blocks_join 10 20 28 768 128 128 (blocks_join 10 20 28 768 64 64 (blocks_join 10 20 28 768 32 32 (blocks_join 10 20 28 768 16 16 block48 block49) (blocks_join 10 20 28 800 16 16 block50 block51)) (blocks_join 10 20 28 832 32 32 (blocks_join 10 20 28 832 16 16 block52 block53) (blocks_join 10 20 28 864 16 16 block54 block55))) (blocks_join 10 20 28 896 64 64 (blocks_join 10 20 28 896 32 32 (blocks_join 10 20 28 896 16 16 block56 block57) (blocks_join 10 20 28 928 16 16 block58 block59)) (blocks_join 10 20 28 960 32 32 (blocks_join 10 20 28 960 16 16 block60 block61) (blocks_join 10 20 28 992 16 16 block62 block63))))))

theorem late_complete : W51.TripleLate.range 0 1024=true :=
  (W51.TripleLate.range_join 0 512 512 (W51.TripleLate.range_join 0 256 256 (W51.TripleLate.range_join 0 128 128 (W51.TripleLate.range_join 0 64 64 (W51.TripleLate.range_join 0 32 32 (W51.TripleLate.range_join 0 16 16 late00 late01) (W51.TripleLate.range_join 32 16 16 late02 late03)) (W51.TripleLate.range_join 64 32 32 (W51.TripleLate.range_join 64 16 16 late04 late05) (W51.TripleLate.range_join 96 16 16 late06 late07))) (W51.TripleLate.range_join 128 64 64 (W51.TripleLate.range_join 128 32 32 (W51.TripleLate.range_join 128 16 16 late08 late09) (W51.TripleLate.range_join 160 16 16 late10 late11)) (W51.TripleLate.range_join 192 32 32 (W51.TripleLate.range_join 192 16 16 late12 late13) (W51.TripleLate.range_join 224 16 16 late14 late15)))) (W51.TripleLate.range_join 256 128 128 (W51.TripleLate.range_join 256 64 64 (W51.TripleLate.range_join 256 32 32 (W51.TripleLate.range_join 256 16 16 late16 late17) (W51.TripleLate.range_join 288 16 16 late18 late19)) (W51.TripleLate.range_join 320 32 32 (W51.TripleLate.range_join 320 16 16 late20 late21) (W51.TripleLate.range_join 352 16 16 late22 late23))) (W51.TripleLate.range_join 384 64 64 (W51.TripleLate.range_join 384 32 32 (W51.TripleLate.range_join 384 16 16 late24 late25) (W51.TripleLate.range_join 416 16 16 late26 late27)) (W51.TripleLate.range_join 448 32 32 (W51.TripleLate.range_join 448 16 16 late28 late29) (W51.TripleLate.range_join 480 16 16 late30 late31))))) (W51.TripleLate.range_join 512 256 256 (W51.TripleLate.range_join 512 128 128 (W51.TripleLate.range_join 512 64 64 (W51.TripleLate.range_join 512 32 32 (W51.TripleLate.range_join 512 16 16 late32 late33) (W51.TripleLate.range_join 544 16 16 late34 late35)) (W51.TripleLate.range_join 576 32 32 (W51.TripleLate.range_join 576 16 16 late36 late37) (W51.TripleLate.range_join 608 16 16 late38 late39))) (W51.TripleLate.range_join 640 64 64 (W51.TripleLate.range_join 640 32 32 (W51.TripleLate.range_join 640 16 16 late40 late41) (W51.TripleLate.range_join 672 16 16 late42 late43)) (W51.TripleLate.range_join 704 32 32 (W51.TripleLate.range_join 704 16 16 late44 late45) (W51.TripleLate.range_join 736 16 16 late46 late47)))) (W51.TripleLate.range_join 768 128 128 (W51.TripleLate.range_join 768 64 64 (W51.TripleLate.range_join 768 32 32 (W51.TripleLate.range_join 768 16 16 late48 late49) (W51.TripleLate.range_join 800 16 16 late50 late51)) (W51.TripleLate.range_join 832 32 32 (W51.TripleLate.range_join 832 16 16 late52 late53) (W51.TripleLate.range_join 864 16 16 late54 late55))) (W51.TripleLate.range_join 896 64 64 (W51.TripleLate.range_join 896 32 32 (W51.TripleLate.range_join 896 16 16 late56 late57) (W51.TripleLate.range_join 928 16 16 late58 late59)) (W51.TripleLate.range_join 960 32 32 (W51.TripleLate.range_join 960 16 16 late60 late61) (W51.TripleLate.range_join 992 16 16 late62 late63))))))

theorem every_padded_sixty (n : Nat) (small : n<2^60) :
    ∃ t,t≤85 ∧ Hit (4*n) t :=
  deadline_of_blocks 10 20 28 1024 (by decide) (by decide) sixty n small

theorem all_below_sixty_two (s : Nat) (small : s<2^62) :
    ∃ t,t≤85 ∧ Hit s t := by
  classical
  by_cases padded : s%4=0
  · have limit : s/4<2^60 := by omega
    obtain ⟨t,bound,event⟩ := every_padded_sixty (s/4) limit
    exact ⟨t,bound,by rwa [show 4*(s/4)=s by omega] at event⟩
  · by_cases early : Hit s 0
    · exact ⟨0,by decide,early⟩
    · have second : Hit s 1 := by
        by_contra none
        exact padded ((block s 0).mp ⟨early,none⟩)
      exact ⟨1,by decide,second⟩

theorem bound_is_sharp : (∀ s : Nat,s<2^62 → ∃ t,t≤85 ∧ Hit s t) ∧
    ∃ s : Nat,s<2^62 ∧ ∀ t,t<85 → ¬Hit s t :=
  ⟨all_below_sixty_two,2854209934150513904,by decide,W51.TripleSixtyWitness.latest_example.2⟩

private theorem earlier_seed (s : Nat) (small : s<2^62)
    (previous : s<2^60 ∨ ∃ x,W51.ForcedPacked.tick false x=s) :
    ∃ t,t≤82 ∧ Hit s t := by
  classical
  by_cases padded : s%4=0
  · let n := s/4
    have same : 4*n=s := by dsimp [n]; omega
    have size : n<2^60 := by dsimp [n]; omega
    have eligible : n<2^58 ∨ ∃ x,W51.ForcedPacked.tick false x=4*n := by
      rcases previous with direct|ancestor
      · exact Or.inl (by dsimp [n]; omega)
      · exact Or.inr (by rwa [same])
    obtain ⟨t,le,hit⟩ := W51.TripleLate.earlier late_complete n size eligible
    exact ⟨t,le,by rwa [same] at hit⟩
  · by_cases early : Hit s 0
    · exact ⟨0,by decide,early⟩
    · have second : Hit s 1 := by
        by_contra none
        exact padded ((block s 0).mp ⟨early,none⟩)
      exact ⟨1,by decide,second⟩

private theorem repeats (w : Nat → Bool) (p : ∀ t,w (t+3)=w t) (a j : Nat) :
    w (a+3*j)=w a := by
  induction j with
  | zero => rfl
  | succ j ih => rw [show a+3*(j+1)=a+3*j+3 by omega,p,ih]

private theorem physical_width (X : Nat → Nat → Bool) (w : Nat → Bool)
    (ev : W51.ForcedHalf.Evolves w X) (flat : ∀ j,60≤j → X 0 j=false)
    (a : Nat) : ∀ j,60+a≤j → X a j=false := by
  induction a with
  | zero => exact flat
  | succ a ih =>
    intro j bound
    cases j with
    | zero => omega
    | succ j => rw [ev.2,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)] <;> rfl

/-- The same finite calculation covers all period-three adjacent-black
drivers in Hee-San's H1 at western width sixty, regardless of phase. -/
theorem canonical_sixty (w : Nat → Bool) (X : Nat → Nat → Bool)
    (period : ∀ t,w (t+3)=w t) (black : ∃ t,w t=true ∧ w (t+1)=true)
    (flat : ∀ j,60≤j → X 0 j=false) (ev : W51.ForcedHalf.Evolves w X) :
    ∃ t,t≤84 ∧ w t=true ∧ X t 0=w (t+1) := by
  obtain ⟨A,on,next⟩ := black
  let a := A%3
  have age : a<3 := Nat.mod_lt _ (by decide)
  have same (j : Nat) : w (A+j)=w (a+j) := by
    rw [show A+j=(a+j)+3*(A/3) by dsimp [a]; omega,repeats w period]
  have b0 : w a=true := (same 0).symm.trans on
  have b1 : w (a+1)=true := (same 1).symm.trans next
  let Y (t j : Nat) := X (a+t) j
  let d (t : Nat) := w (a+t)
  have dynamics : W51.ForcedHalf.Evolves d Y := by
    constructor
    · intro t
      simpa only [Y,d,←Nat.add_assoc] using ev.1 (a+t)
    · intro t j
      simpa only [Y,←Nat.add_assoc] using ev.2 (a+t) j
  have tail (j : Nat) (bound : 62≤j) : Y 0 j=false :=
    physical_width X w ev flat a j (by omega)
  have residue (t : Nat) : d t=w (a+t%3) := by
    change w (a+t)=w (a+t%3)
    rw [show a+t=(a+t%3)+3*(t/3) by omega,repeats w period]
  have extend (t : Nat) (bound : t≤82) (black : d t=true) (hit : Y t 0=d (t+1)) :
      ∃ t,t≤84 ∧ w t=true ∧ X t 0=w (t+1) :=
    ⟨a+t,by omega,black,by simpa only [d,Y,Nat.add_assoc] using hit⟩
  cases b2 : w (a+2) with
  | false =>
    have clock : d=drive := by
      funext t
      change d t=decide (t%3≠2)
      rw [residue]
      have loc : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
      rcases loc with h|h|h <;> rw [h]
      · exact b0
      · exact b1
      · exact b2
    let n := W51.SevenHistory.pack (Y 0) 62 0
    have small : n<2^62 := W51.SevenHistory.packed_bound _ _ _
    have initial (j : Nat) : Y 0 j=n.testBit j := by
      by_cases before : j<62
      · simpa only [n,Nat.zero_add] using (W51.SevenHistory.packed_value (Y 0) 62 0 j before).symm
      · rw [tail j (by omega)]
        exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
          (Nat.pow_le_pow_of_le (by decide) (by omega)))).symm
    have agree := W51.ForcedWordReduction.from_initial drive Y n (clock ▸ dynamics) initial
    have previous : n<2^60 ∨ ∃ x,W51.ForcedPacked.tick false x=n := by
      by_cases startNow : a=0
      · left
        apply Nat.lt_pow_two_of_testBit
        intro i high
        rw [←initial]
        change X (a+0) i=false
        rw [startNow]
        exact flat i high
      · right
        let h := a-1
        have point : h+1=a := by dsimp [h]; omega
        have before : w h=false := by
          have e := period h
          rw [show h+3=a+2 by omega,b2] at e
          exact e.symm
        let z := W51.SevenHistory.pack (X h) 62 0
        have zbound : z<2^62 := W51.SevenHistory.packed_bound _ _ _
        have data (j : Nat) : z.testBit j=X h j := by
          by_cases low : j<62
          · simpa only [z,Nat.zero_add] using W51.SevenHistory.packed_value (X h) 62 0 j low
          · rw [physical_width X w ev flat h j (by omega)]
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le zbound
              (Nat.pow_le_pow_of_le (by decide) (by omega)))
        refine ⟨z,?_⟩
        apply Nat.eq_of_testBit_eq
        intro j
        rw [←initial]
        change (W51.ForcedPacked.tick false z).testBit j=X (a+0) j
        rw [show a+0=h+1 by omega]
        cases j with
        | zero =>
          have right := (W51.ForcedPacked.physical (fun _ => false) z).1 0
          change (W51.ForcedPacked.tick false z).testBit 0=xor (z.testBit 1) (z.testBit 0 || false) at right
          rw [right,ev.1,data,data,before]
        | succ j =>
          have inner := (W51.ForcedPacked.physical (fun _ => false) z).2 0 j
          change (W51.ForcedPacked.tick false z).testBit (j+1)=
            xor (z.testBit (j+2)) (z.testBit (j+1) || z.testBit j) at inner
          rw [inner,ev.2,data,data,data]
    obtain ⟨t,le,on,hit⟩ := earlier_seed n small previous
    apply extend t le
    · simpa only [clock] using on
    · exact (agree t 0).trans (by simpa only [clock] using hit)
  | true =>
    have clock : d=(fun _ => true) := by
      funext t
      rw [residue]
      have loc : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
      rcases loc with h|h|h <;> rw [h]
      · exact b0
      · exact b1
      · exact b2
    obtain ⟨t,bound,hit⟩ := W51.ForcedHalf.constant_black_breaks Y (clock ▸ dynamics) 62 tail
    apply extend t (bound.trans (by decide))
    · rw [clock]
    · rw [clock]; exact hit

theorem canonical_sixty_sharp : ∃ (w : Nat → Bool) (X : Nat → Nat → Bool),
    (∀ t,w (t+3)=w t) ∧ (∃ t,w t=true ∧ w (t+1)=true) ∧
    (∀ j,60≤j → X 0 j=false) ∧ W51.ForcedHalf.Evolves w X ∧
    (w 84=true ∧ X 84 0=w 85) ∧ ∀ t,t<84 → ¬(w t=true ∧ X t 0=w (t+1)) := by
  let s := 751632336745723983
  let w := W51.TripleSixtyWitness.clock101
  refine ⟨w,W51.ForcedPacked.cells w s,?_,⟨2,rfl,rfl⟩,?_,W51.ForcedPacked.physical w s,
    W51.TripleSixtyWitness.rotated_example.1,?_⟩
  · intro t
    simp only [w,W51.TripleSixtyWitness.clock101,Nat.add_mod_right]
  · intro j high
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : s<2^60)
      (Nat.pow_le_pow_of_le (by decide) high))
  · intro t early
    exact W51.TripleSixtyWitness.rotated_example.2 ⟨t,early⟩

#print axioms canonical_sixty_sharp
#print axioms late_complete
#print axioms canonical_sixty
#print axioms sixty
#print axioms every_padded_sixty
#print axioms all_below_sixty_two
#print axioms bound_is_sharp
end W51.TripleCertificates
