import GeometricSubstitution

namespace Erdos142Interval90.GeometricSubstitution
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CatalogueCNF

def yesQuarter (m i : Nat) : Bool := decide (i%4=0) && m.testBit (i/4)
def noQuarter (m i : Nat) : Bool := decide (i%4=0) && !(m.testBit (i/4))

theorem quarter_signs {s : Nat → Bool} {m : Nat}
    (h : mask (fun j => s (4*j)) 0 23 = m) :
    (∀ i < 90, yesQuarter m i = true → s i = true) ∧
    (∀ i < 90, noQuarter m i = true → s i = false) := by
  have rel (i : Nat) (hi : i < 90) (r : i%4=0) : m.testBit (i/4) = s i := by
    have q := mask_testBit (fun j => s (4*j)) 0 23 (i/4) (by omega)
    rw [h,Nat.zero_add] at q
    have pos : 4*(i/4)=i := by omega
    simpa only [pos] using q
  constructor
  · intro i hi v
    simp only [yesQuarter,Bool.and_eq_true,decide_eq_true_eq] at v
    exact (rel i hi v.1).symm.trans v.2
  · intro i hi v
    simp only [noQuarter,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at v
    exact (rel i hi v.1).symm.trans v.2

theorem quarter_upper {m : Nat} {data : List Entry}
    (ok : data.all (approved (yesQuarter m) (noQuarter m) 90) = true)
    (cover : ∀ {s : Nat → Bool}, Free s 90 → 41 ≤ count s 0 90 →
      ∃ w ∈ data.map Entry.mask, Contains s 90 w)
    {s : Nat → Bool} (free : Free s 90) (hm : mask (fun i => s (4*i)) 0 23 = m) :
    count s 0 90 ≤ 40 := by
  obtain ⟨p,a⟩ := quarter_signs hm
  have v := bound ok cover free p a
  omega

#print axioms quarter_signs
#print axioms quarter_upper
end Erdos142Interval90.GeometricSubstitution
