import ClosureData

namespace OeisA271648.Closure

open OeisA271648.Scanner
open OeisA271648.Transfer

abbrev Cid := Fin 124
abbrev State := Fin 370

def optionCode : Option (Fin 4) → Nat
  | none => 0
  | some k => k.val+1

def code : Letter → Nat
  | none => 0
  | some (r,c) => 1 + 5 * optionCode r + optionCode c

def color (k : Cid) : Mark := (markData[k.val]?).getD start
def markOdd (k : Cid) : Bool := markOddBits.testBit k.val
def nextOdd (i : State) : Bool := nextOddBits.testBit i.val

def colors (i : State) : Finset Cid :=
  (((subsets[i.val]?).getD []).map (fun k => (⟨k % 124, Nat.mod_lt _ (by decide)⟩ : Cid))).toFinset

def lookupColor (c : Cid) (e : Letter) (er ec : Bool) : Option Cid :=
  let shift := 7*(4*code e + 2*er.toNat + ec.toNat)
  let k := (((colorRows[c.val]?).getD 0) >>> shift) % 128
  if k=0 then none else some ⟨(k-1) % 124, Nat.mod_lt _ (by decide)⟩

def transition (i : State) (e : Letter) : Option State :=
  let k := (((dfaRows[i.val]?).getD 0) >>> (9*code e)) % 512
  if k=0 then none else some ⟨(k-1) % 370, Nat.mod_lt _ (by decide)⟩

def imageColor (q : Option Cid) : Finset Cid :=
  match q with
  | none => ∅
  | some c => {c}

def outputColors (i : State) (e : Letter) : Finset Cid :=
  (colors i).biUnion fun c => (Finset.univ : Finset Bool).biUnion fun er =>
    (Finset.univ : Finset Bool).biUnion fun ec => imageColor (lookupColor c e er ec)

def represented (s : Option State) : Finset Cid :=
  match s with
  | none => ∅
  | some i => colors i

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Each of the four surplus choices agrees with the concrete mathematical
transition, including failure on an unavailable endpoint or missed rank. -/
theorem check_color : ∀ (c : Cid) (e : Letter) (er ec : Bool),
    advance (color c) (markOdd c) e er ec = (lookupColor c e er ec).map color := by
  decide +kernel

theorem check_parity : ∀ (i : State) (c : Cid), c ∈ colors i → markOdd c = nextOdd i := by
  decide +kernel

theorem check_closure : ∀ (i : State) (e : Letter),
    outputColors i e = represented (transition i e) := by decide +kernel

theorem check_clock : ∀ (i : State) (e : Letter),
    ((transition i e).map nextOdd).getD (!nextOdd i) = !nextOdd i := by decide +kernel

theorem check_final : ∀ i : State,
    (∃ c ∈ colors i, color c = finalMark ∧ nextOdd i = false) ↔ accepting i = 1 := by
  decide +kernel

theorem parity_flips {i d : State} {e : Letter} (h : transition i e = some d) :
    nextOdd d = !nextOdd i := by simpa [h] using check_clock i e

private theorem mem_imageColor {q : Option Cid} {d : Cid} :
    d ∈ imageColor q ↔ q = some d := by
  cases q <;> simp [imageColor, eq_comm]

private theorem mem_outputColors {i : State} {e : Letter} {d : Cid} :
    d ∈ outputColors i e ↔ ∃ c ∈ colors i, ∃ er ec : Bool, lookupColor c e er ec = some d := by
  simp only [outputColors, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_imageColor]

def accepts (i : State) : List Letter → Prop
  | [] => accepting i = 1
  | e :: es => ∃ d, transition i e = some d ∧ accepts d es

/-- Exact determinization of the surplus-witness automaton. -/
theorem correct (word : List Letter) (i : State) :
    (∃ c ∈ colors i, acceptsFrom (color c) (nextOdd i) word) ↔ accepts i word := by
  induction word generalizing i with
  | nil => exact check_final i
  | cons e w ih =>
    constructor
    · rintro ⟨c, hc, er, ec, m, hm, hw⟩
      have ht := check_color c e er ec
      rw [check_parity i c hc] at ht
      cases hq : lookupColor c e er ec with
      | none => simp [hm, hq] at ht
      | some j =>
        have hj : m = color j := Option.some.inj (hm.symm.trans (by simpa [hq] using ht))
        have hc' := mem_outputColors.mpr ⟨c, hc, er, ec, hq⟩
        rw [check_closure] at hc'
        cases hd : transition i e with
        | none => simp [hd, represented] at hc'
        | some d =>
          refine ⟨d, hd, (ih d).mp ⟨j, ?_, ?_⟩⟩
          · simpa [hd, represented] using hc'
          · rw [← hj, parity_flips hd]
            exact hw
    · rintro ⟨d, hd, hw⟩
      obtain ⟨j, hj, hw'⟩ := (ih d).mpr hw
      have ho : j ∈ outputColors i e := by
        rw [check_closure, hd]
        exact hj
      obtain ⟨c, hc, er, ec, hq⟩ := mem_outputColors.mp ho
      refine ⟨c, hc, er, ec, color j, ?_, ?_⟩
      · simpa [check_parity i c hc, hq] using check_color c e er ec
      · simpa [parity_flips hd] using hw'

theorem recognizes_iff (w : List Letter) : Recognized w ↔ accepts 0 w := by
  have hzero : colors 0 = {0} := by decide +kernel
  have hstart : color 0 = start := by decide +kernel
  have hpar : nextOdd 0 = true := by decide +kernel
  simpa [Recognized, hzero, hstart, hpar] using correct w 0

end OeisA271648.Closure
