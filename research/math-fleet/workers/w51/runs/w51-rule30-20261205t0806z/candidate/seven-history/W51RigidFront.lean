import W51RigidBank0
import W51RigidBank1
import W51RigidBank2
import W51RigidBank3
import W51RigidBank4
import W51RigidBank5
import W51RigidBank6
import W51RigidBank7

/-! Complete finite obstruction for the 48 twenty-bit states in the
critical equality component of the 17/2 moving-pair score. -/
namespace W51.RigidFront
open W51.SevenHistory W51.Triangle W51.RigidTranslation

def critical : List Nat := [44,3116,3667,28243,62259,69203,95027,148275,150572,166956,192083,200275,279347,281644,357171,412716,443187,448556,455475,462419,494636,522284,527404,527955,537004,586547,650835,672563,674860,724563,752044,756780,770867,783155,789548,803635,822316,855635,881459,937004,953388,978515,979763,986707,1012531,1018924,1019475,1046572]

theorem certified (prefix : Nat) (member : prefix ∈ critical) :
    check 32 20 (initial prefix)=true := by
  simp [critical] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · simpa only [h] using W51.RigidBank1.seed44
  · simpa only [h] using W51.RigidBank2.seed3116
  · simpa only [h] using W51.RigidBank4.seed3667
  · simpa only [h] using W51.RigidBank1.seed28243
  · simpa only [h] using W51.RigidBank7.seed62259
  · simpa only [h] using W51.RigidBank4.seed69203
  · simpa only [h] using W51.RigidBank0.seed95027
  · simpa only [h] using W51.RigidBank2.seed148275
  · simpa only [h] using W51.RigidBank3.seed150572
  · simpa only [h] using W51.RigidBank4.seed166956
  · simpa only [h] using W51.RigidBank5.seed192083
  · simpa only [h] using W51.RigidBank7.seed200275
  · simpa only [h] using W51.RigidBank3.seed279347
  · simpa only [h] using W51.RigidBank7.seed281644
  · simpa only [h] using W51.RigidBank4.seed357171
  · simpa only [h] using W51.RigidBank3.seed412716
  · simpa only [h] using W51.RigidBank0.seed443187
  · simpa only [h] using W51.RigidBank4.seed448556
  · simpa only [h] using W51.RigidBank6.seed455475
  · simpa only [h] using W51.RigidBank6.seed462419
  · simpa only [h] using W51.RigidBank3.seed494636
  · simpa only [h] using W51.RigidBank7.seed522284
  · simpa only [h] using W51.RigidBank5.seed527404
  · simpa only [h] using W51.RigidBank7.seed527955
  · simpa only [h] using W51.RigidBank2.seed537004
  · simpa only [h] using W51.RigidBank2.seed586547
  · simpa only [h] using W51.RigidBank1.seed650835
  · simpa only [h] using W51.RigidBank6.seed672563
  · simpa only [h] using W51.RigidBank2.seed674860
  · simpa only [h] using W51.RigidBank6.seed724563
  · simpa only [h] using W51.RigidBank5.seed752044
  · simpa only [h] using W51.RigidBank0.seed756780
  · simpa only [h] using W51.RigidBank5.seed770867
  · simpa only [h] using W51.RigidBank5.seed783155
  · simpa only [h] using W51.RigidBank4.seed789548
  · simpa only [h] using W51.RigidBank5.seed803635
  · simpa only [h] using W51.RigidBank3.seed822316
  · simpa only [h] using W51.RigidBank5.seed855635
  · simpa only [h] using W51.RigidBank1.seed881459
  · simpa only [h] using W51.RigidBank0.seed937004
  · simpa only [h] using W51.RigidBank3.seed953388
  · simpa only [h] using W51.RigidBank6.seed978515
  · simpa only [h] using W51.RigidBank2.seed979763
  · simpa only [h] using W51.RigidBank7.seed986707
  · simpa only [h] using W51.RigidBank1.seed1012531
  · simpa only [h] using W51.RigidBank6.seed1018924
  · simpa only [h] using W51.RigidBank4.seed1019475
  · simpa only [h] using W51.RigidBank1.seed1046572

theorem obstruction (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (x : Int)
    (member : sample s A x 20 ∈ critical) :
    ∃ j : Nat, j<24 ∧ s (A+17) (x+((17+j : Nat) : Int))≠s A (x+((13+j : Nat) : Int)) :=
  physical s update A x 32 (certified _ member)

/-- The 57-bit example agrees for exactly 23 consecutive positions,
with either value of the last bit needed for the 24th comparison. -/
theorem sharp_example : ∀ b : Bool,
    let w := 143996307246151724+2^57*b.toNat
    w%2^20=1046572 ∧ ((cone w 17 ^^^ (w >>> 13))%2^24)=2^23 := by decide +kernel

#print axioms certified
#print axioms obstruction
#print axioms sharp_example
end W51.RigidFront
