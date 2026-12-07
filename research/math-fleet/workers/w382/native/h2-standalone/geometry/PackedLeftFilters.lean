import RankedTails
import TwoBlockCensus
import PhysicalDecision

namespace Erdos142Interval90.PackedLeft
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.RankedTails Erdos142Interval90.TwoBlockCensus Erdos142Interval90.PhysicalDecision

def hasFront (front q : Nat) : Bool := if q < 22 then front.testBit q else true
def columnAt (p : Pool) (q : Nat) : Nat := if q < 22 then 2^p.length-1 else p.col (q-22)

private theorem present {p : Pool} {id : Nat} (inside : id < p.length)
    {s : Nat → Bool} {front : Nat} (held : Known s front) (tail : p.word id = mask s 22 23)
    (q : Nat) (short : q < 45) (frontHit : hasFront front q = true)
    (tailHit : (columnAt p q).testBit id = true) : s q = true := by
  by_cases low : q < 22
  · exact (held q (by simpa only [hasFront,if_pos low] using frontHit)).2
  · have col : (p.col (q-22)).testBit id = true := by simpa only [columnAt,if_neg low] using tailHit
    rw [p.correct id inside,tail,mask_testBit s 22 23 (q-22) (by omega)] at col
    simpa only [show 22+(q-22)=q by omega] using col

structure Filter (p : Pool) where
  trigger : Nat → Bool
  rejected : Nat
  clear : ∀ {s : Nat → Bool} {id front : Nat}, id < p.length → Free s 90 → Known s front →
    p.word id = mask s 22 23 → trigger front = true → rejected.testBit id = false

def compile (p : Pool) (r : Row) : Filter p where
  trigger := fun front => hasFront front r.start && hasFront front (r.start+r.step) &&
    hasFront front (r.start+2*r.step) && hasFront front (r.start+3*r.step)
  rejected := columnAt p r.start &&& columnAt p (r.start+r.step) &&&
    columnAt p (r.start+2*r.step) &&& columnAt p (r.start+3*r.step)
  clear := by
    intro s id front inside free held tail trigger
    simp only [Bool.and_eq_true] at trigger
    apply Bool.eq_false_iff.mpr
    intro hit
    simp only [Nat.testBit_and,Bool.and_eq_true] at hit
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := trigger
    obtain ⟨⟨⟨e,f⟩,g⟩,h⟩ := hit
    have last := r.room
    exact free r.start r.step r.positive (by omega)
      (present inside held tail _ (by omega) a e)
      (present inside held tail _ (by omega) b f)
      (present inside held tail _ (by omega) c g)
      (present inside held tail _ last d h)

def filterRows {p : Pool} (front : Nat) : List (Filter p) → Nat → Nat
  | [], live => live
  | r :: rs, live => filterRows front rs (if r.trigger front then live ^^^ (live &&& r.rejected) else live)

theorem kept {p : Pool} {s : Nat → Bool} {id front : Nat} (inside : id < p.length)
    (free : Free s 90) (held : Known s front) (tail : p.word id = mask s 22 23)
    (rows : List (Filter p)) (live : Nat) (member : live.testBit id = true) :
    (filterRows front rows live).testBit id = true := by
  induction rows generalizing live with
  | nil => exact member
  | cons r rs ih =>
    apply ih
    cases active : r.trigger front
    · simpa [active] using member
    · simp [active,Nat.testBit_xor,Nat.testBit_and,member,r.clear inside free held tail active]

def scan (accept : Nat → Bool) : Nat → Nat → Bool
  | 0, live => decide (live = 0)
  | fuel+1, live => live == 0 ||
      (let i := Nat.log2 live
       accept i && scan accept fuel (live ^^^ 2^i))

theorem scan_member {accept : Nat → Bool} (fuel live i : Nat) (member : live.testBit i = true)
    (ok : scan accept fuel live = true) : accept i = true := by
  induction fuel generalizing live with
  | zero =>
    have empty : live = 0 := of_decide_eq_true ok
    subst live
    simp at member
  | succ k ih =>
    simp only [scan,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at ok
    rcases ok with empty | ⟨yes,next⟩
    · subst live
      simp at member
    · by_cases same : Nat.log2 live = i
      · simpa only [same] using yes
      · apply ih _ _ next
        rw [Nat.testBit_xor,Nat.testBit_two_pow_of_ne same,member]
        decide

end Erdos142Interval90.PackedLeft
