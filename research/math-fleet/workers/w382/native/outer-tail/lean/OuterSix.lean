import OuterTail14

namespace FourTermInterval.OuterTwenty
open FourTermInterval.Extrema

def joined (a w i : Nat) : Bool := if i < 22 then a.testBit i else w.testBit (i-22)

def finiteFree (a w : Nat) : Bool := decide (∀ i : Fin 45, ∀ d : Fin 15,
  0 < d.val → i.val+3*d.val < 45 → joined a w i.val = true →
  joined a w (i.val+d.val) = true → joined a w (i.val+2*d.val) = true →
  joined a w (i.val+3*d.val) = true → False)

theorem free_iff {a w : Nat} : finiteFree a w = true ↔ Free (joined a w) 45 := by
  simp only [finiteFree,decide_eq_true_eq]
  constructor
  · intro h i d pos endPt h0 h1 h2 h3
    exact h ⟨i,by omega⟩ ⟨d,by omega⟩ pos endPt h0 h1 h2 h3
  · intro h i d pos room
    exact h i.val d.val pos room

def viable (a : Nat) : Bool := fourteen.any (finiteFree a)

theorem completion_of_sparse (a : Nat) {s : Nat → Bool}
    (small : count a.testBit 0 22 ≤ 6) (free : Free s 45) (big : 20 ≤ count s 0 45)
    (allowed : ∀ i, i < 22 → s i = true → a.testBit i = true) :
    count a.testBit 0 22 = 6 ∧ ∃ w ∈ fourteen, ∀ i, i < 45 → joined a w i = s i := by
  let t := fun j => s (22+j)
  have tf : Free t 23 := free_translate free (by decide : 22+23 ≤ 45)
  have split := split_count s 0 22 23
  change count s 0 45 = count s 0 22 + count s 22 23 at split
  have shift : count t 0 23 = count s 22 23 := by simpa [t] using count_translate s 22 0 23
  have sub (i : Nat) (_ : 0 ≤ i) (hi : i < 0+22) (hit : s i = true) : a.testBit i = true :=
    allowed i (by omega) hit
  have nearBound := count_sub (s := s) (t := a.testBit) 0 22 sub
  have mem := fourteen_covers tf (by omega)
  let w := mask t 0 23
  have tailBits (j : Nat) (hj : j < 23) : t j = w.testBit j := by
    simpa only [w,Nat.zero_add] using (mask_testBit t 0 23 j hj).symm
  have sameTail := count_equal (s := t) (t := w.testBit) 0 23 (fun i _ hi => tailBits i (by omega))
  have size : count w.testBit 0 23 = 14 := fourteen_weight mem
  have nearEq := same_masks (s := s) (t := a.testBit) 0 22 sub (by omega)
  have nearBits (j : Nat) (hj : j < 22) : s j = a.testBit j := by
    have bit := congrArg (fun n : Nat => n.testBit j) nearEq
    simpa only [mask_testBit _ 0 22 j hj,Nat.zero_add] using bit
  have agrees (i : Nat) (hi : i < 45) : joined a w i = s i := by
    by_cases head : i < 22
    · simpa [joined,head] using (nearBits i head).symm
    · have bit := (tailBits (i-22) (by omega)).symm
      simpa [joined,head,t,show 22+(i-22)=i by omega] using bit
  exact ⟨by omega,w,mem,agrees⟩

theorem at_most_six_iff (a : Nat) (small : count a.testBit 0 22 ≤ 6) :
    (∃ s : Nat → Bool, Free s 45 ∧ 20 ≤ count s 0 45 ∧
      ∀ i, i < 22 → s i = true → a.testBit i = true) ↔
    count a.testBit 0 22 = 6 ∧ viable a = true := by
  constructor
  · rintro ⟨s,free,big,allowed⟩
    obtain ⟨six,w,mem,agrees⟩ := completion_of_sparse a small free big allowed
    refine ⟨six, List.any_eq_true.mpr ⟨w,mem,free_iff.mpr ?_⟩⟩
    intro i d pos room h0 h1 h2 h3
    apply free i d pos room
    · simpa only [agrees i (by omega)] using h0
    · simpa only [agrees (i+d) (by omega)] using h1
    · simpa only [agrees (i+2*d) (by omega)] using h2
    · simpa only [agrees (i+3*d) room] using h3
  · rintro ⟨near,b⟩
    obtain ⟨w,mem,test⟩ := List.any_eq_true.mp b
    have size := fourteen_weight mem
    have head := count_equal (s := joined a w) (t := a.testBit) 0 22
      (fun i _ hi => by simp [joined,show i < 22 by omega])
    have tail := count_equal (s := fun j => joined a w (22+j)) (t := w.testBit) 0 23
      (fun j _ _ => by simp [joined,show ¬22+j<22 by omega])
    have sh := count_translate (joined a w) 22 0 23
    change count (fun j => joined a w (22+j)) 0 23 = count (joined a w) 22 23 at sh
    have total := split_count (joined a w) 0 22 23
    change count (joined a w) 0 45 = count (joined a w) 0 22 + count (joined a w) 22 23 at total
    exact ⟨joined a w,free_iff.mp test,by omega,fun i hi hit => by simpa [joined,hi] using hit⟩

#print axioms completion_of_sparse
#print axioms free_iff
#print axioms at_most_six_iff
end FourTermInterval.OuterTwenty
