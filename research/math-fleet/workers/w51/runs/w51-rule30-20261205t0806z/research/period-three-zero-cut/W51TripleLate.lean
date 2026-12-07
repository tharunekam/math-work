import W51TriplePlanes
import W51TriplePreimages

namespace W51.TripleLate
open W51.TripleEscape (good sample Hit first_witness)
open W51.TriplePlanes (witnessCode code_value survivors present least_exit)
open W51.TriplePreimages (exceptional all_impossible)

def catalogue : List (Nat × Nat) := [
  (69546, 713032962994673268), (69547, 713032962994673825), (69548, 713033038771035452),
  (69549, 713033038833724393), (69550, 713033033240721588), (69551, 713033033240724449),
  (110244, 774144590217344828), (110245, 774144590216900073), (110246, 774144590217202356),
  (110247, 774144590217220577), (426060, 691515397740436796), (426061, 691515397738310633),
  (426062, 691510332268230836), (426063, 691510332268168161), (464956, 713552483537628476),
  (464957, 713552483537656809), (537864, 497341173776539772), (537865, 497341173795783721),
  (537866, 507846258472228468), (537867, 507846258472229025), (537868, 507846255462063420),
  (537869, 507846255463082985), (537870, 507846255462856884), (537871, 507846255462794209),
  (715400, 788650757913075836), (715401, 788650757915542569), (715402, 788660809610794612),
  (715403, 788660809610795169), (715404, 726064863523380540), (715405, 726064863373405161),
  (715406, 726064863377373364), (715407, 726064863377310689), (974476, 1030736143629688124),
  (974477, 1030736143479712745), (974478, 1030736143483680948), (974479, 1030736143483618273)]

private def registered (v : Nat × Nat) : Bool := decide (
  v.2<2^60 ∧ v.2∈exceptional ∧ witnessCode v.2 20=v.1 ∧
  ∀ j : Fin 20,good (sample v.2 j.val)=true)

theorem registered_all : catalogue.all registered=true := by decide +kernel

private theorem registration {rows : List (Nat × Nat)} {v : Nat × Nat} (member : v∈rows)
    (checked : rows.all registered=true) : registered v=true := by
  induction rows with
  | nil => simp at member
  | cons x xs ih =>
    change (registered x && xs.all registered)=true at checked
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp checked
    rcases List.mem_cons.mp member with eq|inside
    · simpa only [eq] using first
    · exact ih inside rest

def laneMask (b : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | x::xs => if x.1/1024=b then (2^(x.1%1024)) ||| laneMask b xs else laneMask b xs

private theorem member_of_bit (b i : Nat) (rows : List (Nat × Nat))
    (on : (laneMask b rows).testBit i=true) : ∃ v,v∈rows ∧ v.1/1024=b ∧ v.1%1024=i := by
  classical
  induction rows with
  | nil =>
    change (0 : Nat).testBit i=true at on
    rw [Nat.zero_testBit] at on
    contradiction
  | cons x xs ih =>
    by_cases block : x.1/1024=b
    · rw [laneMask,if_pos block,Nat.testBit_or] at on
      by_cases lane : x.1%1024=i
      · exact ⟨x,List.mem_cons.mpr (Or.inl rfl),block,lane⟩
      · have absent : (2^(x.1%1024)).testBit i=false := by simp [Nat.testBit_two_pow,lane,Ne.symm lane]
        rw [absent,Bool.false_or] at on
        obtain ⟨v,mem,a,z⟩ := ih on
        exact ⟨v,List.mem_cons.mpr (Or.inr mem),a,z⟩
    · rw [laneMask,if_neg block] at on
      obtain ⟨v,mem,a,z⟩ := ih on
      exact ⟨v,List.mem_cons.mpr (Or.inr mem),a,z⟩

def range : Nat → Nat → Bool
  | _,0 => true
  | a,t+1 => decide (survivors 10 a 20 27=laneMask a catalogue) && range (a+1) t

theorem range_sound (a t b : Nat) (bounds : a≤b ∧ b<a+t) (pass : range a t=true) :
    survivors 10 b 20 27=laneMask b catalogue := by
  induction t generalizing a with
  | zero => omega
  | succ t ih =>
    change (decide (survivors 10 a 20 27=laneMask a catalogue) && range (a+1) t)=true at pass
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp pass
    by_cases eq : b=a
    · rw [eq]; exact of_decide_eq_true first
    · exact ih (a+1) (by constructor <;> omega) rest

theorem range_join (a l r : Nat) (left : range a l=true) (right : range (a+l) r=true) :
    range a (l+r)=true := by
  induction l generalizing a with
  | zero => exact right
  | succ l ih =>
    change (decide (survivors 10 a 20 27=laneMask a catalogue) && range (a+1) l)=true at left
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp left
    rw [show l+1+r=(l+r)+1 by omega]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨first,ih (a+1) rest ?_⟩
    simpa only [show (a+1)+l=a+(l+1) by omega] using right

private theorem same_code (n a : Nat) (small : n<2^60) (other : a<2^60)
    (ns : ∀ j : Fin 20,good (sample n j.val)=true) (as_ : ∀ j : Fin 20,good (sample a j.val)=true)
    (code : witnessCode n 20=witnessCode a 20) : n=a := by
  have all (j : Nat) (early : j<20) : sample n j%8=sample a j%8 := by
    have eq := congrArg (fun c : Nat => c.testBit j) code
    rw [code_value _ _ j early,code_value _ _ j early] at eq
    have h : sample n j%8=1 ∨ sample n j%8=4 := of_decide_eq_true (ns ⟨j,early⟩)
    have k : sample a j%8=1 ∨ sample a j%8=4 := of_decide_eq_true (as_ ⟨j,early⟩)
    rcases h with hn|hn <;> rcases k with ha|ha <;> rw [hn,ha] at eq ⊢ <;> first | rfl | contradiction
  have e := (W51.TripleItinerary.same_digits n a 20).mp all
  change n%2^60=a%2^60 at e
  simpa only [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt other] using e

theorem listed (complete : range 0 1024=true) (n : Nat) (small : n<2^60)
    (stays : ∀ j,j<27 → good (sample n j)=true) : n∈exceptional := by
  let c := witnessCode n 20
  let b := c/1024
  let i := c%1024
  have codeBound : c<2^20 := W51.SevenHistory.packed_bound _ _ _
  have block : b<1024 := by dsimp [b]; omega
  have lane : i<1024 := Nat.mod_lt _ (by decide)
  have code : 2^10*b+i=c := Nat.div_add_mod _ _
  have presentBit := present 10 b 20 27 n i (by decide) lane small code stays
  rw [range_sound 0 1024 b (by constructor <;> omega) complete] at presentBit
  obtain ⟨v,member,hi,low⟩ := member_of_bit b i catalogue presentBit
  have row := registration member registered_all
  have data : v.2<2^60 ∧ v.2∈exceptional ∧ witnessCode v.2 20=v.1 ∧
      ∀ j : Fin 20,good (sample v.2 j.val)=true := of_decide_eq_true row
  have label : v.1=c := by
    have div := Nat.div_add_mod v.1 1024
    rw [hi,low] at div
    exact div.symm.trans code
  have same := same_code n v.2 small data.1 (fun j => stays j.val (by have lt := j.isLt; omega))
    data.2.2.2 (label.symm.trans data.2.2.1.symm)
  rw [same]
  exact data.2.1

/-- Every row that could have run for at least 27 complete autonomous
triples is too wide for the direct narrow case and has no finite white
predecessor. Either condition gives an aligned witness by age 82. -/
theorem earlier (complete : range 0 1024=true) (n : Nat) (small : n<2^60)
    (eligible : n<2^58 ∨ ∃ x,W51.ForcedPacked.tick false x=4*n) :
    ∃ t,t≤82 ∧ Hit (4*n) t := by
  classical
  have until : ∃ j,j<27 ∧ good (sample n j)=false := by
    by_contra no
    have stays (j : Nat) (bound : j<27) : good (sample n j)=true := by
      cases e : good (sample n j) with
      | false => exact False.elim (no ⟨j,bound,e⟩)
      | true => rfl
    obtain ⟨large,blocked⟩ := all_impossible n (listed complete n small stays)
    rcases eligible with width|⟨x,eq⟩
    · omega
    · exact blocked x eq
  obtain ⟨j,upper,bad⟩ := until
  obtain ⟨k,bound,before,off⟩ := least_exit n j bad
  have event := (first_witness n k before off).1
  refine ⟨_,?_,event⟩
  change 3*k+W51.TripleEscape.delay (sample n k)≤82
  unfold W51.TripleEscape.delay
  split <;> omega

#print axioms registered_all
#print axioms range_sound
#print axioms range_join
#print axioms listed
#print axioms earlier
end W51.TripleLate
